module

public import HydraQueue.DurableQueue.RegistrationPage
public import HydraQueue.DurableQueue.Capacity.Observation
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue

open Hydra.Scheduler (Snapshot)
open Hydra.Completion
open Lean (toJson)

/-- Complete a validated planning turn at the observed cursor. Remote
planning supplies the end of its considered prefix. A lost comparison
leaves the other writer's position intact. -/
@[expose] public def advancePage (page : RegistrationPage) (snapshot : Snapshot) (remote : Bool)
    (reportedEnd : Option String) : IO Unit := do
  let ready := snapshot.requests.map (·.id)
  let count ← if !remote || ready.isEmpty then pure ready.size else do
    let some i := reportedEnd.bind (fun last => ready.findIdx? (· == last))
      | throw (IO.userError "remote planner did not report the considered registration prefix")
    pure (i + 1)
  let unconsidered := Std.HashSet.ofList (ready.extract count).toList
  let mut after := (0 : UInt64)
  for row in page.work do
    if unconsidered.contains (Planning.requestId row.key) then break
    after := row.key.request
  let marker := page.position.advance after
  discard <| page.cursor.advance (toJson marker).compress

namespace RegistrationAdmission

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Journal" => GrantProposalJournal.Journal UInt64 UInt64 String
local notation "Observations" => Array (AdmissionLoop.Observation UInt64 UInt64 String)

/-- The fresh-work page is independent of pending proposal recovery.
The checker must cover either source of calls, including after restart. -/
public structure Port where
  /-- Read one turn for this ledger and roster. -/
  page : IO RegistrationPage
  /-- Verify the original enrollment and current authorization. -/
  check : Call → IO Bool

/-- Withhold preparation unless the exact original first grant is allowed. -/
public def authorizeUsing (check : Call → IO Bool) : AdmissionLoop.Authorize UInt64 UInt64 String :=
  fun call submit => do
    if call.request.expected.isSome then return none
    unless ← check call do return none
    some <$> submit

public def Port.authorize (port : Port) : AdmissionLoop.Authorize UInt64 UInt64 String :=
  authorizeUsing port.check

/-- Live admission reserves after preparing. Recheck between that reserve
and the actual grant. A failed check leaves the preparation pending.
The authority must still protect the checked facts through commit. -/
public def guardGrant (check : Call → IO Bool) (store : ReservedStore UInt64 UInt64 String Decision Read) :
    ReservedStore UInt64 UInt64 String Decision Read :=
  { store with grant := fun key operation request => do
      unless ← check ⟨key, operation, request⟩ do
        throw (IO.userError "registration authorization changed after reservation")
      store.grant key operation request }

public def Port.guardedUsing (port : Port) (store : ReservedStore UInt64 UInt64 String Decision Read) :
    ReservedStore UInt64 UInt64 String Decision Read :=
  guardGrant port.check store

/-- Preserve the ordinary grant interface for status-only stores. -/
public def Port.guarded (port : Port) (store : ReservedStore) : ReservedStore :=
  port.guardedUsing store

/-- Stable admission policy for one managed claimant with local origin and
target under /nix/store. The operator names the logical metadata authority.
Its connection, worker address and planner may vary independently. -/
public structure ManagedPolicy where
  worker : String
  claimant : UInt64
  profile : String
  systems : Array String
  metadataOrigin : String
  deriving Lean.ToJson, Lean.FromJson, DecidableEq

/-- The allowlist is a set. Only its sorted, duplicate-free representation
belongs in a registration key. -/
public def canonicalSystems (systems : Array String) : Array String :=
  (systems.qsort (· < ·)).toList.eraseDups.toArray

public def ManagedPolicy.valid (p : ManagedPolicy) : Bool :=
  !p.worker.trimAscii.isEmpty && !p.profile.trimAscii.isEmpty && !p.metadataOrigin.trimAscii.isEmpty &&
    !p.systems.isEmpty && p.systems.all (!·.trimAscii.isEmpty) && p.systems == canonicalSystems p.systems

/-- Offer capture may share a reader for one planning batch. Authorization
and the post-reserve grant check must each make a fresh observation. -/
public structure Eligibility where
  offers : IO (Call → IO Bool)
  allows : Call → IO Bool
  /-- Absent for an unbound, per-process check. -/
  policy : Option ManagedPolicy

/-- Restrict new grants and retries without changing the port used by
visitors to existing assignments. -/
public def Port.admission (port : Port) (eligibility : Eligibility) : Port :=
  {port with check := fun call => do
    unless ← port.check call do return false
    eligibility.allows call}

/-- One local named pass. The loop recovers prior receipts before asking
for new work. It validates the planner reply before invoking the page
completion callback. Policy replanning reuses the same consideration. -/
public def runUsing (port : Port) (journal : Journal)
    (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (capacity : IO (LiveAdmission.CapacityView String))
    (routes : IO (LiveAdmission.Routes UInt64 UInt64 String))
    (id : String) (planner : Snapshot → IO (Except String Snapshot.Plan))
    (observe : Observations → IO Unit) (eligibility : Option Eligibility := none) :
    IO AdmissionLoop.Exit := do
  let port := (eligibility.map port.admission).getD port
  let current ← IO.mkRef (none : Option RegistrationPage)
  let inventory := do
    let page ← port.page
    current.set (some page)
    return (⟨id, page.work⟩ : LiveAdmission.Inventory UInt64 UInt64 String)
  let finish : Planning.OfferedRefinement UInt64 UInt64 String := fun offers _ => do
    if let some page ← current.get then
      advancePage page offers.snapshot false none
      current.set none
    return .disabled
  LiveAdmission.runUsing journal (port.guardedUsing authority) capacity
    inventory planner port.authorize (pure .stop) observe (refine := some finish)
      (eligible := eligibility.map (·.offers)) (routes := routes)

/-- An ordinary local pass has no additional route filter. -/
public def runOnce (port : Port) (journal : Journal) (store : ResourceReservation.Store)
    (id : String) (planner : Snapshot → IO (Except String Snapshot.Plan))
    (observe : Observations → IO Unit) : IO AdmissionLoop.Exit :=
  runUsing port journal store.authority (Capacity.observeNamed store) (pure fun _ => true) id planner observe

/-- Successful authority calls carry a successful recheck at the exact
world state preceding the underlying grant. -/
public theorem guardGrant_checked {check : Call → IO Bool} {store : ReservedStore UInt64 UInt64 String Decision Read} {call : Call}
    {s t result}
    (ok : (guardGrant check store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u, check call s = .ok true u ∧
      store.grant call.key call.operation call.request u = .ok result t := by
  unfold guardGrant at ok
  obtain ⟨checked, u, h, rest⟩ := EST.bind_ok.mp ok
  cases checked
  · contradiction
  exact ⟨u, h, rest⟩

public theorem Port.grantedUsing {port : Port} {store : ReservedStore UInt64 UInt64 String Decision Read} {call : Call}
    {s t result}
    (ok : (port.guardedUsing store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u, port.check call s = .ok true u ∧
      store.grant call.key call.operation call.request u = .ok result t :=
  guardGrant_checked (call := call) ok

/-- Successful grants retain the original point check followed by the
fresh eligibility check of that same proposal. -/
public theorem Port.grantedEligible {port : Port} {eligibility : Eligibility}
    {store : ReservedStore UInt64 UInt64 String Decision Read} {call : Call} {s t result}
    (ok : ((port.admission eligibility).guardedUsing store).grant
      call.key call.operation call.request s = .ok result t) :
    ∃ u v, port.check call s = .ok true u ∧ eligibility.allows call u = .ok true v ∧
      store.grant call.key call.operation call.request v = .ok result t := by
  obtain ⟨v, checked, sent⟩ := Port.grantedUsing (call := call) ok
  simp only [admission] at checked
  obtain ⟨valid, u, point, allowed⟩ := EST.bind_ok.mp checked
  cases valid
  · cases allowed
  exact ⟨u, v, point, allowed, sent⟩

/-- Specialize the grant recheck to ordinary completion. -/
public theorem Port.granted {port : Port} {store : ReservedStore} {call : Call}
    {s t result}
    (ok : (port.guarded store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u, port.check call s = .ok true u ∧
      store.grant call.key call.operation call.request u = .ok result t :=
  Port.grantedUsing (call := call) ok

/-- Preparation receives its exact result only after the first grant
check. A successful check still permits a later denial. -/
public theorem Port.authorized {port : Port} {call : Call} {submit result a b}
    (ok : port.authorize call submit a = .ok (some result) b) :
    call.request.expected = none ∧
    ∃ u, port.check call a = .ok true u ∧ submit u = ⟨result, b⟩ := by
  unfold authorize authorizeUsing at ok
  split at ok
  · cases ok
  rename_i first
  obtain ⟨approved, u, valid, done⟩ := EST.bind_ok.mp ok
  cases approved
  · cases done
  simp only [↓reduceIte] at done
  refine ⟨by simpa using first, u, valid, ?_⟩
  cases done
  rfl

end RegistrationAdmission

end Hydra.Controller.DurableQueue
