module

public import HydraQueue.DurableQueue.RegistrationPage
public import HydraQueue.DurableQueue.Capacity.Observation
import HydraFoundation.Distinct

public section

namespace Hydra.Controller.DurableQueue

open Hydra.Scheduler (Snapshot)

open Hydra.Completion

open Lean (toJson)

/-- Complete a validated planning turn at the observed cursor. Remote
planning supplies the end of its considered prefix. A lost comparison
leaves the other writer's position intact. -/
@[expose] def advancePage (page : RegistrationPage) (snapshot : Snapshot) (remote : Bool)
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
structure Port where
  /-- Read one turn for this ledger and roster. -/
  page : IO RegistrationPage
  /-- Verify the original enrollment and current authorization. -/
  check : Call → IO Bool

/-- Polymorphic authorization helper parameterized over operation, claimant,
and descriptor types. Withholds preparation unless the exact original first
grant is allowed. -/
def authorizeUsingOf {Op Claimant Descriptor : Type}
    (check : Hydra.GrantProposal.Call Op Claimant Descriptor → IO Bool) :
    AdmissionLoop.Authorize Op Claimant Descriptor :=
  fun call submit => do
    if call.request.expected.isSome then return none
    unless ← check call do return none
    some <$> submit

/-- Withhold preparation unless the exact original first grant is allowed. -/
def authorizeUsing (check : Call → IO Bool) : AdmissionLoop.Authorize UInt64 UInt64 String :=
  fun call submit => do
    if call.request.expected.isSome then return none
    unless ← check call do return none
    some <$> submit

def Port.authorize (port : Port) : AdmissionLoop.Authorize UInt64 UInt64 String :=
  authorizeUsing port.check

/-- Diagnostic message emitted by `guardGrant` when authorization changes
between preparation and grant. -/
def optimisticContentionMessage : String :=
  "registration authorization changed after reservation"

/-- Typed classification of optimistic contention errors observed during admission. -/
inductive ContentionReason where
  /-- Registration authorization changed between reservation and grant. -/
  | authorizationChanged
  deriving DecidableEq, Repr

/-- Classify an `IO.Error` raised during grant admission as optimistic contention. -/
def classifyContention (err : IO.Error) : Option ContentionReason :=
  if (err.toString.splitOn optimisticContentionMessage).length > 1 then
    some .authorizationChanged
  else none

/-- Polymorphic grant guard parameterized over operation, claimant, descriptor,
decision, and read types. Rechecks authorization between reservation and grant. -/
def guardGrantOf {Op Claimant Descriptor Decision Read : Type}
    (check : Hydra.GrantProposal.Call Op Claimant Descriptor → IO Bool)
    (store : ReservedStore Op Claimant Descriptor Decision Read) :
    ReservedStore Op Claimant Descriptor Decision Read :=
  { store with grant := fun key operation request => do
      unless ← check ⟨key, operation, request⟩ do
        throw (IO.userError optimisticContentionMessage)
      store.grant key operation request }

/-- Live admission reserves after preparing. Recheck between that reserve
and the actual grant. A failed check leaves the preparation pending.
The authority must still protect the checked facts through commit. -/
def guardGrant (check : Call → IO Bool) (store : ReservedStore UInt64 UInt64 String Decision Read) :
    ReservedStore UInt64 UInt64 String Decision Read :=
  { store with grant := fun key operation request => do
      unless ← check ⟨key, operation, request⟩ do
        throw (IO.userError optimisticContentionMessage)
      store.grant key operation request }

/-- Classify the post-reservation optimistic contention error emitted by
`guardGrant` when another controller claimed or changed the request between
preparation and grant. -/
def isOptimisticContention (err : IO.Error) : Bool :=
  (classifyContention err).isSome

def Port.guardedUsing (port : Port) (store : ReservedStore UInt64 UInt64 String Decision Read) :
    ReservedStore UInt64 UInt64 String Decision Read :=
  guardGrant port.check store

/-- Preserve the ordinary grant interface for status-only stores. -/
def Port.guarded (port : Port) (store : ReservedStore) : ReservedStore :=
  port.guardedUsing store

/-- Stable admission policy for one managed claimant with local origin and
target under /nix/store. The operator names the logical metadata authority.
Its connection, worker address and planner may vary independently. -/
structure ManagedPolicy where
  worker : String
  claimant : UInt64
  profile : String
  systems : Array String
  metadataOrigin : String
  deriving Lean.ToJson, Lean.FromJson, DecidableEq

/-- The allowlist is a set. Only its sorted, duplicate-free representation
belongs in a registration key. -/
def canonicalSystems (systems : Array String) : Array String :=
  (systems.qsort (· < ·)).distinct

def ManagedPolicy.valid (p : ManagedPolicy) : Bool :=
  !p.worker.trimAscii.isEmpty && !p.profile.trimAscii.isEmpty && !p.metadataOrigin.trimAscii.isEmpty &&
    !p.systems.isEmpty && p.systems.all (!·.trimAscii.isEmpty) && p.systems == canonicalSystems p.systems

/-- Offer capture may share a reader for one planning batch. Authorization
and the post-reserve grant check must each make a fresh observation. -/
structure Eligibility where
  offers : IO (Call → IO Bool)
  allows : Call → IO Bool
  /-- Absent for an unbound, per-process check. -/
  policy : Option ManagedPolicy

/-- Restrict new grants and retries without changing the port used by
visitors to existing assignments. -/
def Port.admission (port : Port) (eligibility : Eligibility) : Port :=
  {port with check := fun call => do
    unless ← port.check call do return false
    eligibility.allows call}

/-- One local named pass. The loop recovers prior receipts before asking
for new work. It validates the planner reply before invoking the page
completion callback. Policy replanning reuses the same consideration. -/
def runUsing (port : Port) (journal : Journal)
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
def runOnce (port : Port) (journal : Journal) (store : ResourceReservation.Store)
    (id : String) (planner : Snapshot → IO (Except String Snapshot.Plan))
    (observe : Observations → IO Unit) : IO AdmissionLoop.Exit :=
  runUsing port journal store.authority (Capacity.observeNamed store) (pure fun _ => true) id planner observe

end RegistrationAdmission

end Hydra.Controller.DurableQueue
