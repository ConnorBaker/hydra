module

public import HydraAuthority.ProposalRetirement.Ledger
public import HydraAdmission.LiveAdmission
public import HydraAuthority.PreparedPlacement
import Std.Data.HashMap.Basic

/-! Opt-in retirement handling for live admission. The caller journal retains
its original preparation. An authenticated exact tombstone removes that call
from the pending view and excludes its operation from fresh offers. -/

namespace Hydra.Controller.RetiringAdmission

open Hydra.Completion (Key ReservedStore)
open Hydra.ProposalRetirement (CallOf LedgerOf)
open Hydra.Controller.GrantProposalJournal (Journal)
open Hydra.PreparedPlacement (Policy)
open Hydra.Scheduler (Snapshot)

private abbrev ProposalObservation := Hydra.ProposalRetirement.Observation

/-- The observations used when deciding whether an exact preparation still
blocks alternatives. Lost observations retain the preparation. -/
public inductive EventOf (Op Claimant Descriptor : Type) where
  /-- The authority's exact retained history before consulting current policy. -/
  | observed (call : CallOf Op Claimant Descriptor)
      (result : Except IO.Error (Option Hydra.ProposalRetirement.Observation))
  /-- The pending policy was unavailable for this exact preparation. -/
  | policyFailed (call : CallOf Op Claimant Descriptor) (cause : IO.Error)
  /-- A permanent withdrawal was submitted, possibly with an uncertain result. -/
  | withdrawal (call : CallOf Op Claimant Descriptor)
      (result : Except IO.Error Hydra.ProposalRetirement.Retirement)

/-- Concrete retirement event specialized to `UInt64` operations/claimants and `String` descriptors. -/
public abbrev Event := EventOf UInt64 UInt64 String

/-- One retirement-aware sweep, including the ordinary admission observations. -/
public structure SweepOf (Op Claimant Descriptor : Type) where
  /-- Typed history and withdrawal observations before fresh planning. -/
  retirement : Array (EventOf Op Claimant Descriptor)
  /-- The existing receipt recovery and submission observations. -/
  admission : Array (AdmissionLoop.Observation Op Claimant Descriptor)

/-- Concrete retirement sweep specialized to `UInt64` operations/claimants and `String` descriptors. -/
public abbrev Sweep := SweepOf UInt64 UInt64 String

private inductive Status where
  | retry
  | wait
  | retired
  | comparison (receipt : Hydra.Completion.GrantRecovery.Result)

private def status : ProposalObservation → Status
  | .retired => .retired
  | .comparison receipt => .comparison receipt
  | .conflict => .wait

private abbrev Address (Op : Type) := UInt64 × UInt64 × Op

private def address {Op : Type} (key : Key) (operation : Op) : Address Op :=
  (key.request, key.generation, operation)

private structure Projection (Op Claimant Descriptor : Type) [BEq Op] [Hashable Op] where
  pending : Std.HashMap (Address Op) (CallOf Op Claimant Descriptor × Status) := {}
  events : Array (EventOf Op Claimant Descriptor) := #[]

private def Projection.exact {Op Claimant Descriptor : Type} [BEq Op] [Hashable Op]
    [DecidableEq Op] [DecidableEq Claimant] [DecidableEq Descriptor]
    (projection : Projection Op Claimant Descriptor) (call : CallOf Op Claimant Descriptor) :
    Option Status := do
  let (prepared, outcome) ← projection.pending[address call.key call.operation]?
  if prepared = call then some outcome else none

private def Projection.retired {Op Claimant Descriptor : Type} [BEq Op] [Hashable Op]
    (projection : Projection Op Claimant Descriptor) (key : Key) (operation : Op) : Bool :=
  match projection.pending[address key operation]? with
  | some (_, .retired) => true
  | _ => false

private def inspect {Op Claimant Descriptor : Type} [BEq Op] [Hashable Op]
    (ledger : LedgerOf Op Claimant Descriptor)
    (policy : CallOf Op Claimant Descriptor → IO Policy)
    (calls : Array (CallOf Op Claimant Descriptor)) :
    IO (Projection Op Claimant Descriptor) := do
  let mut view : Projection Op Claimant Descriptor := {}
  for call in calls do
    if ← IO.checkCanceled then break
    let seen ← (ledger.observe call).toBaseIO
    view := { view with events := view.events.push (.observed call seen) }
    let outcome ← match seen with
      | .error _ => pure .wait
      | .ok (some result) => pure (status result)
      | .ok none =>
        match ← (policy call).toBaseIO with
        | .error cause =>
          view := { view with events := view.events.push (.policyFailed call cause) }
          pure .wait
        | .ok .retry => pure .retry
        | .ok .wait => pure .wait
        | .ok .withdraw =>
          let result ← (ledger.retire call true).toBaseIO
          view := { view with events := view.events.push (.withdrawal call result) }
          match result with
          | .ok (.observed decision) => pure (status decision)
          | _ => pure .wait
    view := { view with pending := view.pending.insert (address call.key call.operation) (call, outcome) }
  return view

private def grantView {Op Claimant Descriptor : Type} [BEq Op] [Hashable Op]
    [DecidableEq Op] [DecidableEq Claimant] [DecidableEq Descriptor]
    (ledger : LedgerOf Op Claimant Descriptor)
    (current : IO.Ref (Option (Projection Op Claimant Descriptor))) :
    ReservedStore Op Claimant Descriptor :=
  { ledger.pool with
    grant := fun key operation request => do
      match ← ledger.submit ⟨key, operation, request⟩ with
      | .grant result => return result
      | .retired => throw (IO.userError "the exact grant operation is retired")
      | .conflict => throw (IO.userError "the grant differs from the retired operation")
    lookupGrantReceipt := fun key operation request => do
      let call : CallOf Op Claimant Descriptor := ⟨key, operation, request⟩
      if let some (.comparison receipt) := (← current.get).bind (·.exact call) then
        return some receipt
      match ← ledger.observe call with
      | none => return none
      | some (.comparison result) => return some result
      | some .retired => throw (IO.userError "the exact grant operation is retired")
      | some .conflict => throw (IO.userError "the grant differs from the retired operation") }

/-- Polymorphic retirement-aware live admission parameterized over operation,
claimant, and descriptor types. -/
public def runOf {Op Claimant Descriptor : Type}
    [BEq Op] [Hashable Op] [DecidableEq Op] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal Op Claimant Descriptor) (ledger : LedgerOf Op Claimant Descriptor)
    (resource : String) (limit : Nat)
    (inventory : IO (LiveAdmission.Inventory Op Claimant Descriptor))
    (planner : Snapshot → IO (Except String Snapshot.Plan))
    (pendingPolicy : CallOf Op Claimant Descriptor → IO Policy)
    (authorize : AdmissionLoop.Authorize Op Claimant Descriptor)
    (waitNext : IO AdmissionLoop.Next) (observe : SweepOf Op Claimant Descriptor → IO Unit)
    (observePlanning : Option (Planning.Observer Op Claimant Descriptor String) := none)
    (refine : Option (Planning.OfferedRefinement Op Claimant Descriptor) := none)
    (routes : IO (LiveAdmission.Routes Op Claimant Descriptor) := pure fun _ => true) :
    IO AdmissionLoop.Exit := do
  let current ← IO.mkRef (none : Option (Projection Op Claimant Descriptor))
  let projected := { journal with pending := do
    let pending ← journal.pending
    let view ← match ← current.get with
      | some view => pure view
      | none => do
        let view ← inspect ledger pendingPolicy pending
        current.set (some view)
        pure view
    return pending.filter fun call =>
      match view.exact call with
      | some .retired => false
      | _ => true }
  LiveAdmission.run projected (grantView ledger current) resource limit (do
    let frame ← inventory
    let view := (← current.get).getD {}
    return { frame with work := frame.work.map fun work =>
      { work with placements := work.placements.filter fun offer => !view.retired work.key offer.operation } })
    planner
    (fun call action => do
      let view := (← current.get).getD {}
      match view.pending[address call.key call.operation]? with
      | none => authorize call action
      | some (prepared, .retry) => if prepared = call then authorize call action else pure none
      | some _ => pure none)
    (do
      let next ← waitNext
      current.set none
      return next)
    (fun admission => do
      let view := (← current.get).getD {}
      observe ⟨view.events, admission⟩) observePlanning refine routes

/-- Reuse live admission with a pending view refined by the authority's
tombstones. Ask the policy about a withdrawal only after a successful
unrecorded read. The caller establishes permission for the irreversible
withdrawal through the authority's commit. Ordinary submission uses the
existing current authorization callback. A later sweep rereads tombstones
from the unchanged caller journal. -/
public def run (journal : Journal UInt64 UInt64 String) (ledger : Hydra.ProposalRetirement.Ledger)
    (resource : String) (limit : Nat)
    (inventory : IO (LiveAdmission.Inventory UInt64 UInt64 String))
    (planner : Snapshot → IO (Except String Snapshot.Plan))
    (pendingPolicy : Hydra.ProposalRetirement.Call → IO Policy)
    (authorize : AdmissionLoop.Authorize UInt64 UInt64 String)
    (waitNext : IO AdmissionLoop.Next) (observe : Sweep → IO Unit)
    (observePlanning : Option (Planning.Observer UInt64 UInt64 String String) := none)
    (refine : Option (Planning.OfferedRefinement UInt64 UInt64 String) := none)
    (routes : IO (LiveAdmission.Routes UInt64 UInt64 String) := pure fun _ => true) :
    IO AdmissionLoop.Exit :=
  runOf journal ledger resource limit inventory planner pendingPolicy authorize
    waitNext observe observePlanning refine routes

end Hydra.Controller.RetiringAdmission
