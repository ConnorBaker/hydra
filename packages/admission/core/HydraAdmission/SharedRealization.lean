module

public import HydraWorkerRecoverySQLite.Recovery
import HydraCompletionSQLite.Reserved

/-! Guard gateway-issued synchronous realization calls with one durable
unit-slot pool. A grant can be replayed. Only a fresh claim of its exact
held dispatch authorizes calling the configured executor. An unavailable
result leaves the claim and hold for explicit recovery. -/

namespace Hydra.Controller.SharedRealization

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Agent.Recovery (Journal)

/-- The slot and launch authorities for a single shared gateway scope. -/
public structure Pool (Decision : Type := Outcome) (Read : Type := Observation) where
  private mk ::
  private store : ReservedStore UInt64 UInt64 String Decision Read
  private launches : Journal UInt64 UInt64 String

/-- A fresh authorization to issue the exact realization call. -/
public structure Lease (Decision : Type := Outcome) (Read : Type := Observation) where
  private mk ::
  private pool : Pool Decision Read
  key : Key
  dispatch : Dispatch UInt64 UInt64 String

/-- One acquisition attempt against current capacity and the exact grant. -/
public inductive Acquisition (Decision : Type := Outcome) (Read : Type := Observation) where
  | acquired (lease : Lease Decision Read)
  | full
  | alreadyAccounted

private def firstRequest (descriptor : String) : GrantRecovery.Request UInt64 String :=
  ⟨0, none, descriptor⟩

private def firstDispatch (descriptor : String) (assignment : Authorized.Assignment) :
    Dispatch UInt64 UInt64 String :=
  ⟨0, 0, assignment, descriptor⟩

/-- A first grant has one stable operation and claimant within this pool.
Recovering or sharing its receipt never authorizes a second executor. -/
public def Pool.acquire (pool : Pool Decision Read) (key : Key) (descriptor : String) :
    IO (Acquisition Decision Read) := do
  pool.store.reserve key
  match ← pool.store.grant key 0 (firstRequest descriptor) with
  | .reservationRefused => return .full
  | .grant (.recorded .rejected) => return .alreadyAccounted
  | .grant .conflict | .grant .claimantMismatch =>
    throw (IO.userError "realization grant is bound to a different dispatched request")
  | .grant (.recorded (.granted assignment)) =>
    let dispatch := firstDispatch descriptor assignment
    match ← pool.launches.claim key dispatch with
    | .acquired => return .acquired ⟨pool, key, dispatch⟩
    | .alreadyClaimed | .refused => return .alreadyAccounted

private def Pool.complete (pool : Pool Decision Read) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) (decision : Decision) : IO Bool := do
  let observed ← pool.store.resolve key dispatch.claimant dispatch.assignment decision
  unless observed == .committed || observed == .alreadyCommitted do return false
  discard <| pool.store.release key dispatch.assignment
  return true

/-- Record a decision and release the exact slot after positive observation
that the gateway-issued call is over, or evidence it never started.
A resolve or release with an unavailable reply can leave the hold charged. -/
public def Lease.complete (lease : Lease Decision Read) (decision : Decision) : IO Bool :=
  lease.pool.complete lease.key lease.dispatch decision

/-- Reconcile a decision after the reply or local lease was lost. Recover the
exact original grant and retained launch claim. The caller supplies evidence
that this specific issued operation has completed. Missing evidence leaves
the decision and hold unchanged. This operation grants no launch authority. -/
public def Pool.recoverCompleted (pool : Pool Decision Read) (key : Key) (descriptor : String)
    (inspect : Dispatch UInt64 UInt64 String → IO (Option Decision)) : IO Bool := do
  match ← pool.store.lookupGrantReceipt key 0 (firstRequest descriptor) with
  | none | some (.recorded .rejected) => return false
  | some .conflict | some .claimantMismatch =>
    throw (IO.userError "realization grant is bound to a different dispatched request")
  | some (.recorded (.granted assignment)) =>
    let dispatch := firstDispatch descriptor assignment
    match ← pool.launches.read key dispatch with
    | .claimed | .retiredClaimed =>
      let some decision ← inspect dispatch | return false
      pool.complete key dispatch decision
    | .unknown | .unrecorded | .retiredUnused => return false

/-- Observe the request independently of any process-local result. -/
public def Pool.read (pool : Pool Decision Read) (key : Key) : IO Read :=
  pool.store.read key

/-- Recover the immutable winning dispatch for the exact described work.
Once the authority is terminal, the winning assignment and original grant
receipt stay fixed even if the physical slot is released. -/
public def Pool.terminalDispatch (pool : Pool Decision Read) (key : Key) (descriptor : String) :
    IO (Option (Dispatch UInt64 UInt64 String)) := do
  let .terminal winning _ ← pool.store.authority key | return none
  let some (.recorded (.granted granted)) ← pool.store.lookupGrantReceipt key 0 (firstRequest descriptor)
    | return none
  return if winning == granted then some (firstDispatch descriptor granted) else none

/-- Reopen the same local SQLite ledger, quota, and exact launch journal.
Every executor for this configured gateway scope must use this pool. -/
public def openSQLite (sqlite database : System.FilePath) (name : String) (slots : UInt64) : IO Pool := do
  let store ← ReservedSQLite.openStore sqlite database name slots
  return ⟨store, ← Hydra.Agent.Recovery.openSQLite sqlite database⟩

/-- Open the evidenced reservation authority and its own durable launch
journal. The exact guarded decision names the artifact evidence accepted by
the caller. Physical settlement still requires a known end to that call. -/
public def openEvidenceSQLite (sqlite database : System.FilePath) (name : String) (slots : UInt64) :
    IO (Pool (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)) := do
  let store ← ReservedSQLite.openEvidenceStore sqlite database name slots
  return ⟨store, ← Hydra.Agent.Recovery.openEvidenceSQLite sqlite database⟩

end Hydra.Controller.SharedRealization
