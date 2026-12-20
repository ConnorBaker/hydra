module

public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
public import HydraRegistryLaws.Protocol.EvaluationRecovery
import all HydraEvaluationSession.Protocol.EvaluationStart
public import HydraAdmission.RemoteEvaluationWork.Quiescence
public import HydraEvaluation.IetsInventoryProfile
public import HydraQueueSQLite.NamedEvaluationConsumer
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.StartObservation
import all HydraQueueSQLite.NamedEvaluationConsumer
import all HydraQueue.NamedEvaluationConsumer
import all HydraCompletionSQLite.ResourceReserved
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraAdmission.RemoteEvaluationWork
import HydraFoundationProof.WP
import HydraSemantics.KeysetScan
public import Mathlib.Order.Filter.AtTopBot.Basic

namespace Hydra.Controller.NamedEvaluationConsumer

open Hydra.Completion ResourceReservedSQLite RemoteEvaluationWork Hydra.Evaluator
open Filter Hydra.Semantics.KeysetScan
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem ofExcept_ok {ε α : Type} [ToString ε] (a : α) (s : Token) :
    IO.ofExcept (Except.ok (ε := ε) a) s = .ok a s := by
  apply Triple.ok_of
  vcgen <;> grind

end

variable {e : Type} {id : JournalAuthority.Id} {remote : Protected e id}
  {store : ResourceReservation.Store} {row : RecordedGrant} {work : Descriptor}
  {q : Seal → IO Bool} {enabled : Bool} {s u t : Token}

/-- An observed protocol call includes the actual Begin result, even for a
typed transport failure. A thrown IO exception supplies no such result. -/
@[expose] public def Observed (store : ResourceReservation.Store) (remote : Protected e id)
    (row : RecordedGrant) (q : Seal → IO Bool) (enabled : Bool) (s : Token) : Prop :=
  ∃ u t, ∃ (reply : Except e Profiles.Admission),
    NamedCapacity.settleSuperseded IetsInventoryProfile.executionDecoder store (.bound remote) row.call row.assignment q enabled s =
      .ok (.ok .open) u ∧
    NamedCapacity.begin store (.bound remote) row.call u = .ok (reply.mapError Error.start) t

/-- The return value of the consumer alone cannot distinguish no dispatch
from a successful Start. -/
public theorem no_dispatch
    (opened : NamedCapacity.settleSuperseded IetsInventoryProfile.executionDecoder store (.bound remote) row.call row.assignment q enabled s =
      .ok (.ok .open) u)
    (stale : NamedCapacity.begin store (.bound remote) row.call u = .ok (.error .notDispatched) t) :
    advance IetsInventoryProfile.executionDecoder store (.bound remote) row.call row.assignment q enabled s = .ok () t ∧
      ¬Observed store remote row q enabled s := by
  constructor
  · unfold advance advanceWithPolicy
    refine bind_ok.mpr ⟨_, _, opened, ?_⟩
    exact bind_ok.mpr ⟨_, _, stale, pure_apply _ t⟩
  · rintro ⟨_, _, reply, first, second⟩
    cases first.symm.trans opened
    cases reply <;> cases second.symm.trans stale

/-- A closed attempt awaiting physical evidence does not retry Start. -/
public theorem awaiting {evidence : Seal}
    (waiting : NamedCapacity.settleSuperseded IetsInventoryProfile.executionDecoder store (.bound remote) row.call row.assignment q enabled s =
      .ok (.ok (.awaitingQuiescence evidence)) t) :
    advance IetsInventoryProfile.executionDecoder store (.bound remote) row.call row.assignment q enabled s = .ok () t ∧
      ¬Observed store remote row q enabled s := by
  constructor
  · unfold advance advanceWithPolicy
    exact bind_ok.mpr ⟨_, _, waiting, pure_apply _ t⟩
  · rintro ⟨_, _, _, first, _⟩
    cases first.symm.trans waiting

/-- An unavailable receipt, a failed journal check, or an IO error before
Begin leaves no observed call. -/
public theorem unavailable
    (failed : ∀ u, NamedCapacity.settleSuperseded IetsInventoryProfile.executionDecoder store (.bound remote) row.call row.assignment q enabled s ≠
      .ok (.ok .open) u) : ¬Observed store remote row q enabled s := by
  rintro ⟨v, _, _, first, _⟩
  exact failed v first

private theorem current_begin {v w : Token}
    (decoded : NamedCapacity.interpret row.call.request.descriptor = .ok work)
    (authority : work.authority = id.val)
    (claimant : row.call.request.claimant = remote.claimant)
    (receipt : store.authority.lookupGrantReceipt row.call.key row.call.operation row.call.request u =
      .ok (some (.recorded (.granted row.assignment))) v)
    (current : store.authority.dispatch row.call.key v =
      .ok (some ⟨row.call.operation, row.call.request.claimant, row.assignment, row.call.request.descriptor⟩) w)
    (responds : ∀ cause t, remote.start ⟨work.attempt, work.profile⟩ work.profileBinding.toUTF8
      work.operation w ≠ .error cause t) :
    ∃ (reply : Except e Profiles.Admission), ∃ t, NamedCapacity.begin store (.bound remote) row.call u =
      .ok (reply.mapError Error.start) t := by
  obtain ⟨answer, t, sent⟩ : ∃ answer t, remote.start ⟨work.attempt, work.profile⟩
      work.profileBinding.toUTF8 work.operation w = .ok answer t := by
    cases result : remote.start ⟨work.attempt, work.profile⟩ work.profileBinding.toUTF8 work.operation w with
    | ok answer t => exact ⟨answer, t, rfl⟩
    | error cause t => exact False.elim (responds cause t result)
  refine ⟨answer.map JournalAuthority.Receipt.value, t, ?_⟩
  unfold NamedCapacity.begin beginUsing
  rw [ExceptT.run_bind]
  refine bind_ok.mpr ⟨.ok ⟨work, .bound remote authority, row.assignment⟩, v, ?_, ?_⟩
  · unfold checkedUsing
    simp only [decoded]
    refine Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨work, u, pure_apply _ u, ?_⟩
    simp only [Endpoint.check, Endpoint.claimant, authority, ↓reduceDIte, claimant,
      beq_self_eq_true, ↓reduceIte]
    refine Hydra.WP.ExceptT.bind_ok_iff.mpr
      ⟨some (GrantRecovery.Result.recorded (GrantRecovery.Receipt.granted row.assignment)), v,
        Hydra.WP.ExceptT.lift_ok_iff.mpr receipt, pure_apply _ v⟩
  · dsimp only [ExceptT.bindCont]
    rw [ExceptT.run_bind]
    refine bind_ok.mpr ⟨.ok (some ⟨row.call.operation, row.call.request.claimant, row.assignment,
      row.call.request.descriptor⟩), w, Hydra.WP.ExceptT.lift_ok_iff.mpr (by simpa [claimant] using current), ?_⟩
    dsimp only [ExceptT.bindCont]
    simp only [Endpoint.claimant, claimant, beq_self_eq_true, Checked.start]
    exact bind_ok.mpr ⟨_, t, bind_ok.mpr ⟨_, _, sent, pure_apply _ t⟩, pure_apply _ t⟩

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String

/-- One configured protected evaluator, fixed for the repeated attempts.
The adapter must justify the map and the identity of the journal. -/
public structure Target (e : Type) (id : JournalAuthority.Id) where
  /-- The complete charged request and assignment. -/
  grant : RecordedGrant
  /-- The original descriptor inside its named resource envelope. -/
  work : Descriptor
  /-- Selected configuration entry. -/
  route : Route
  /-- Bound evaluator client. -/
  remote : Protected e id
  /-- Original descriptor interpretation. -/
  decoded : NamedCapacity.interpret grant.call.request.descriptor = .ok work
  /-- Same journal. -/
  authority : work.authority = id.val
  /-- Same claimant. -/
  claimant : grant.call.request.claimant = remote.claimant

/-- Endpoint selected by the SQLite consumer, including prelaunch recovery. -/
public def selectEndpoint (exe : System.FilePath) (route : Route) (endpoint : Endpoint e)
    (work : Descriptor) := recoveryEndpoint exe route endpoint work

/-- The dedicated IO action submitted for a held evaluation. -/
public def task (exe : System.FilePath) (store : ResourceReservation.Store)
    (table : Std.HashMap String (Route × Endpoint e))
    (row : RecordedGrant) := advanceHeld IetsInventoryProfile.executionDecoder exe store table row

variable {x : Target e id} {exe : System.FilePath} {table : Std.HashMap String (Route × Endpoint e)}
  {history receipts dispatch : Ledger}

/-- The local recovery selection must actually return the remote client.
The serving actor runs this row through the open settlement, reads the
receipt on the same history and observes the still current dispatch.
No ordering between separate actors' IO tokens is presumed. -/
@[expose] public def Target.Opportunity (x : Target e id) (exe : System.FilePath)
    (store : ResourceReservation.Store) (table : Std.HashMap String (Route × Endpoint e))
    (history receipt dispatch : Ledger) (s : Token) : Prop :=
  let g := x.grant
  let c := g.call
  table[x.work.authority]? = some (x.route, .bound x.remote) ∧
  ∃ a u v w,
    selectEndpoint exe x.route (.bound x.remote) x.work s = .ok (.bound x.remote) a ∧
    NamedCapacity.settleSuperseded IetsInventoryProfile.executionDecoder store (.bound x.remote) c g.assignment
      (·.quiescent (x.route.trustDirectSuccess.getD false)) (x.route.enablePrelaunch.getD false) a =
      .ok (.ok .open) u ∧
    Relation.ReflTransGen GrantRecovery.State.Step history receipt ∧
    Relation.ReflTransGen GrantRecovery.State.Step receipt dispatch ∧
    store.authority.lookupGrantReceipt c.key c.operation c.request u =
      .ok (receipt.lookupGrantReceipt c.key c.operation c.request) v ∧
    store.authority.dispatch c.key v = .ok (dispatch.pendingDispatch c.key) w ∧
    dispatch.pendingDispatch c.key =
      some ⟨c.operation, c.request.claimant, g.assignment, c.request.descriptor⟩ ∧
    ∀ cause t, x.remote.start ⟨x.work.attempt, x.work.profile⟩ x.work.profileBinding.toUTF8
      x.work.operation w ≠ .error cause t

/-- Result of the consumer after a typed response. A typed Start failure
reaches the caller as a task failure, even though the call was made. -/
@[expose] public def finish (reply : Except e Profiles.Admission) : IO Unit :=
  match reply with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "could not obtain the original evaluator Start observation")

/-- Observations of this very row task, including both the inner advance
and the outer held-row action, with their actual world tokens. -/
@[expose] public def Target.Issued (x : Target e id) (exe : System.FilePath)
    (store : ResourceReservation.Store) (table : Std.HashMap String (Route × Endpoint e)) (s : Token) : Prop :=
  let g := x.grant
  let q := fun z : Seal => z.quiescent (x.route.trustDirectSuccess.getD false)
  let enabled := x.route.enablePrelaunch.getD false
  table[x.work.authority]? = some (x.route, .bound x.remote) ∧
  ∃ a u t answer,
    selectEndpoint exe x.route (.bound x.remote) x.work s = .ok (.bound x.remote) a ∧
    NamedCapacity.settleSuperseded IetsInventoryProfile.executionDecoder store (.bound x.remote) g.call g.assignment q enabled a =
      .ok (.ok .open) u ∧
    NamedCapacity.Sent store x.remote g.call x.work g.assignment answer u t ∧
    let reply := answer.map JournalAuthority.Receipt.value
    NamedCapacity.begin store (.bound x.remote) g.call u = .ok (reply.mapError Error.start) t ∧
    Observed store x.remote g q enabled a ∧
    advance IetsInventoryProfile.executionDecoder store (.bound x.remote) g.call g.assignment q enabled a = finish reply t ∧
    task exe store table g s = finish reply t

/-- The winning receipt fixes the second lookup as well. The fresh
dispatch check is independent of the historical receipt. -/
public theorem Target.Opportunity.issued (ready : x.Opportunity exe store table history receipts dispatch s)
    (stored : history.records (x.grant.call.key, x.grant.call.operation) =
      some ⟨x.grant.call.request, .granted x.grant.assignment⟩) :
    x.Issued exe store table s := by
  obtain ⟨lookup, a, u, v, w, selected, opened, later, _, found,
    read, current, responds⟩ := ready
  rw [GrantRecovery.State.lookupGrantReceipt_recorded _ _ _ _ _
    (GrantRecovery.State.records_survive_steps later stored)] at found
  rw [current] at read
  obtain ⟨reply, t, began⟩ := current_begin x.decoded x.authority x.claimant found read responds
  obtain ⟨n, answer, sent, mapped⟩ := NamedCapacity.begin_sent (result := reply) x.decoded began
  have ⟨_, _, _, _, recovered, _⟩ := sent
  cases found.symm.trans recovered
  subst reply
  have advanced : advance IetsInventoryProfile.executionDecoder store (.bound x.remote) x.grant.call x.grant.assignment
      (·.quiescent (x.route.trustDirectSuccess.getD false)) (x.route.enablePrelaunch.getD false) a =
      finish (answer.map JournalAuthority.Receipt.value) t := by
    unfold advance advanceWithPolicy
    erw [EIO.bind_of_ok _ opened]
    dsimp only
    erw [EIO.bind_of_ok _ began]
    cases answer with
    | error _ => rfl
    | ok _ => simp only [Except.map, Except.mapError, finish]
  refine ⟨lookup, a, u, t, answer, selected, opened, sent, began,
    ⟨u, t, answer.map JournalAuthority.Receipt.value, opened, began⟩, advanced, ?_⟩
  unfold task advanceHeld
  unfold selectEndpoint at selected
  simp only [x.decoded]
  erw [EIO.bind_of_ok _ (ofExcept_ok x.work s)]
  simp only [lookup]
  erw [EIO.bind_of_ok _ selected]
  exact advanced

open Hydra.Protocol

/-- Project the arguments of the actual adapter call to one local session
submission. The response relation is immaterial until a reply is consumed. -/
public theorem Target.Issued.submit (issued : x.Issued exe store table s)
    (heard : EvaluationStart.Request EvaluationRecovery.Profile ByteArray → EvaluationStart.Reply → Prop) :
    let request := EvaluationRecovery.request x.work
    ∃ binding operation w answer t,
      request.profile.authority = id.val ∧ request.expectedBinding = some binding ∧
      request.operation = some operation ∧
      x.remote.start ⟨request.attempt, request.profile.name⟩ binding operation w = .ok answer t ∧
      (EvaluationStart.caller request heard).Tr .ready (.submit request) .awaiting := by
  obtain ⟨_, _, _, t, answer, _, _, ⟨auth, _, _, w, _, _, sent⟩, _⟩ := issued
  exact ⟨_, _, w, answer, t, auth, rfl, rfl, sent, .request, rfl⟩

/-- A journal-only endpoint throws on every Start. It cannot supply the
typed observation, even if both clients have the same authority label. -/
public theorem Target.no_start
    (localOnly : ∀ w answer t, x.remote.start ⟨x.work.attempt, x.work.profile⟩
      x.work.profileBinding.toUTF8 x.work.operation w ≠ .ok answer t) :
    ¬x.Issued exe store table s := by
  rintro ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, sent⟩, _⟩
  exact localOnly _ _ _ sent

/-- Neither a missing route nor a substituted recovery reader supplies
the selected remote submission. -/
public theorem Target.no_remote
    (missing : table[x.work.authority]? = none ∨
      ∀ a, selectEndpoint exe x.route (.bound x.remote) x.work s ≠ .ok (.bound x.remote) a) :
    ¬x.Issued exe store table s := by
  rintro ⟨lookup, a, _, _, _, selected, _⟩
  rcases missing with absent | localOnly
  · cases absent.symm.trans lookup
  · exact localOnly a selected

/-- An IO exception during Begin cannot be used as a typed Start reply.
There can still have been physical effects. -/
public theorem begin_exception {cause : IO.Error}
    (opened : NamedCapacity.settleSuperseded IetsInventoryProfile.executionDecoder store (.bound remote) row.call row.assignment q enabled s =
      .ok (.ok .open) u)
    (failed : NamedCapacity.begin store (.bound remote) row.call u = .error cause t) :
    ¬Observed store remote row q enabled s := by
  rintro ⟨_, _, _, first, second⟩
  cases first.symm.trans opened
  cases second.symm.trans failed

/-- Winning evaluation scans at one pinned ledger. Each page has a
snapshot index on a common history. Concurrent row tasks can observe
different, later indices without sharing a world token. -/
public structure Sweep (K : Type) where
  /-- SQLite executable. -/
  exe : System.FilePath
  /-- Evaluator roster, ledger path and batch. -/
  config : Config
  /-- Last evaluation request number. -/
  hi : UInt64
  /-- Identity of this reservation ledger. -/
  pin : LedgerLineage
  /-- Startup batch check. -/
  batch : 0 < config.evaluationBatch.getD 8 ∧ config.evaluationBatch.getD 8 ≤ 32
  /-- Tuple order. -/
  key : String → K
  /-- Initial position. -/
  bottom : K
  /-- Saved cursor. -/
  marker : Nat → String
  /-- Exclusive position of the saved cursor. -/
  anchor : Nat → String
  /-- Inclusive round bound. -/
  cut : Nat → UInt64
  /-- Ordered suffix snapshot. -/
  suffix : Nat → List K
  /-- Ordered restart snapshot. -/
  fresh : Nat → List K
  /-- Request numbers visible to the maximum read. -/
  requests : Nat → Set Nat
  /-- Returned rows. -/
  rows : Nat → Array RecordedGrant
  /-- Returned marker. -/
  next : Nat → Option String
  /-- One common protected authority trace. -/
  ledger : Nat → Ledger
  /-- Position of each page on that trace. -/
  snapshot : Nat → Nat

variable {K : Type} [LinearOrder K] {p : Sweep K} {start : Nat} {possible : Finset K}

/-- Count calls before a guaranteed revisit from the saved cursor. -/
@[expose] public def Sweep.delay (s : Sweep K) (target : RecordedGrant) (start : Nat)
    (possible : Finset K) :=
  (possible.filter (s.key (s.anchor start) < ·)).card +
    (possible.filter (· < s.key target.anchor)).card

/-- Exact successful reads and faithful marker transfer through the first
hit or the finite budget, whichever comes first. An empty suffix and its
fresh read still count as one call. -/
@[expose] public def Sweep.Wins (s : Sweep K) (target : RecordedGrant) (start : Nat)
    (possible : Finset K) : Prop :=
  let size := s.config.evaluationBatch.getD 8
  let db := s.config.ledger
  let hit := s.key target.anchor
  let request := target.call.key.request.toNat
  let out := fun i => (s.rows i).toList.map (fun r => s.key r.anchor)
  s.bottom < hit ∧ target.call.key.request ≤ s.hi ∧ hit ∈ possible ∧
  (∀ g : RecordedGrant, s.key g.anchor = hit →
    g.call.key = target.call.key ∧ g.call.operation = target.call.operation) ∧
  ∀ n ≤ s.delay target start possible, (∀ j < n, hit ∉ out (start+j)) →
    let i := start+n
    (∀ k ∈ s.suffix i ++ s.fresh i, k ∈ possible) ∧
    (s.suffix i).Pairwise (· < ·) ∧ (s.fresh i).Pairwise (· < ·) ∧
    markerFields (s.marker i) = some (s.anchor i, s.cut i) ∧
    (∀ g : RecordedGrant, ∀ through, s.next i = some (markerText g.anchor through) →
      s.anchor (i+1) = g.anchor ∧ s.cut (i+1) = through) ∧
    ∃ u t, heldRound s.exe db s.hi (some (s.marker i)) size 0 (some s.pin) u =
      .ok (s.rows i, s.next i) t ∧
    (∀ rs v, heldPage s.exe db (s.cut i) (some (s.anchor i)) size 0 (some s.pin) u =
      .ok rs v →
      rs.toList.map (fun r => s.key r.anchor) = page (fun k => k) (s.key (s.anchor i)) size (s.suffix i) ∧
      (request ≤ (s.cut i).toNat → s.key (s.anchor i) < hit → hit ∈ s.suffix i)) ∧
    (∀ v q w, heldPage s.exe db (s.cut i) (some (s.anchor i)) size 0 (some s.pin) u =
      .ok #[] v → heldUpper s.exe db (some s.pin) s.hi v = .ok q w →
      ∃ r, q = some r ∧ request ∈ s.requests i ∧ IsGreatest (s.requests i) r.toNat ∧
        (heldPage s.exe db r none size 0 (some s.pin) w = .ok (s.rows i) t →
          out i = page (fun k => k) s.bottom size (s.fresh i) ∧ hit ∈ s.fresh i))

/-- The original receipt and all supplied pages are authentic. -/
@[expose] public def Sweep.Authentic (p : Sweep K) (row : RecordedGrant) : Prop :=
  (p.ledger 0).records (row.call.key, row.call.operation) =
      some ⟨row.call.request, .granted row.assignment⟩ ∧
  Monotone p.snapshot ∧
  (∀ ⦃i j⦄, i ≤ j → Relation.ReflTransGen GrantRecovery.State.Step (p.ledger i) (p.ledger j)) ∧
  ∀ i, ∀ g ∈ p.rows i, (p.ledger (p.snapshot i)).records (g.call.key, g.call.operation) =
      some ⟨g.call.request, .granted g.assignment⟩

/-- The actual bounded evaluation read, with lower request bound zero. -/
@[expose] public def Sweep.Read (p : Sweep K) (i : Nat) : Prop :=
  ∃ u t, heldRound p.exe p.config.ledger p.hi (some (p.marker i))
    (p.config.evaluationBatch.getD 8) 0 (some p.pin) u = .ok (p.rows i, p.next i) t

/-- Recover the complete original request and assignment, including the
expectation that the order key and the current dispatch both omit. -/
public theorem Sweep.Wins.exact (seen : p.Wins row start possible) (auth : p.Authentic row) :
    ∃ d ≤ p.delay row start possible, p.Read (start+d) ∧ row ∈ p.rows (start+d) ∧
      ∀ j < d, row ∉ p.rows (start+j) := by
  classical
  obtain ⟨low, _, inRange, distinguish, calls⟩ := seen
  obtain ⟨first, bound, g, listed, sameKey, sameOp⟩ :=
    held_progress (exe := p.exe) (db := p.config.ledger) (hi := p.hi) (pin := some p.pin)
      p.key p.bottom row possible (fun _ => p.config.evaluationBatch.getD 8)
      (fun i => p.marker (start+i)) (fun i => p.anchor (start+i))
      (fun i => p.cut (start+i)) (fun i => p.suffix (start+i))
      (fun i => p.fresh (start+i)) (fun i => p.requests (start+i)) (fun i => p.rows (start+i))
      (fun i => p.next (start+i)) low UInt64.zero_le inRange distinguish
      (fun i h prior => ⟨p.batch.1, calls i h prior⟩)
  let positions := fun i => (p.rows (start+i)).toList.map fun r => p.key r.anchor
  have found : p.key row.anchor ∈ positions first :=
    List.mem_map.mpr ⟨g, Array.mem_toList_iff.mpr listed, by
      simp [RecordedGrant.anchor, sameKey, sameOp]⟩
  have hit : ∃ i, p.key row.anchor ∈ positions i := ⟨first, found⟩
  let d := Nat.find hit
  have within : d ≤ p.delay row start possible := (Nat.find_min' hit found).trans bound
  obtain ⟨_, _, _, _, _, u, t, reading, _⟩ :=
    calls d within (fun _ before => Nat.find_min hit before)
  obtain ⟨actual, member, eq⟩ := List.mem_map.mp (Nat.find_spec hit)
  have mem := Array.mem_toList_iff.mp member
  obtain ⟨key, operation⟩ := distinguish actual eq
  obtain ⟨stored, _, later, snapshots⟩ := auth
  have record := snapshots _ actual mem
  rw [key, operation, GrantRecovery.State.records_survive_steps (later (Nat.zero_le _)) stored] at record
  have same : actual = row := by
    cases actual with | mk call assignment =>
      cases call
      cases row with | mk goal value =>
        cases goal
        simp at key operation record
        simp [key, operation, record.1, record.2]
  refine ⟨d, within, ⟨u, t, reading⟩, same ▸ mem, ?_⟩
  intro j before member
  exact Nat.find_min hit before (List.mem_map.mpr ⟨row, Array.mem_toList_iff.mpr member, rfl⟩)

/-- Opening the consumer's configured evaluator routes. -/
public def configure (config : Config) (endpointFor : Route → Except String (Endpoint e)) :=
  routes config.evaluators endpointFor

/-- Actors sharing a ledger and roster can have different concrete
store clients but use one protected endpoint for the watched grant.
A scheduled invocation is indexed by page and full row. -/
public structure Actor (e : Type) where
  /-- Reservation authority client. -/
  store : ResourceReservation.Store
  /-- Client adapter factory. -/
  endpointFor : Route → Except String (Endpoint e)
  /-- Map returned during initialization. -/
  table : Std.HashMap String (Route × Endpoint e)
  /-- The indicated call executes at this world token. -/
  runs : Nat → RecordedGrant → Token → Prop

/-- One actor must serve the exact row at this visit. All authority reads
are on the same history, possibly interleaved with other actors' reads. -/
@[expose] public def Sweep.Service (p : Sweep K) (x : Target e id)
    (actors : Set (Actor e)) (i : Nat) : Prop :=
  ∃ actor ∈ actors, ∃ s, actor.runs i x.grant s ∧
    actor.store.authority.lineage = some p.pin ∧
    (∃ u v, configure p.config actor.endpointFor u = .ok actor.table v) ∧
    ∃ j ≥ p.snapshot i, ∃ k ≥ j, x.Opportunity p.exe actor.store actor.table
      (p.ledger (p.snapshot i)) (p.ledger j) (p.ledger k) s

variable {actors : Set (Actor e)}

/-- Recurrence counts independent caller submissions. Require arbitrarily
late winning windows with joint service at the first hit. Different actors
may serve them. No assumption about an answer to an earlier call lets an
actor omit the check for a current dispatch on a later visit. -/
public theorem Sweep.recurring
    (auth : p.Authentic x.grant)
    (fair : ∃ᶠ i in atTop, ∃ cut, p.Wins x.grant i cut ∧
      ∀ d ≤ p.delay x.grant i cut, (∀ j < d, x.grant ∉ p.rows (i+j)) →
        x.grant ∈ p.rows (i+d) → p.Service x actors (i+d))
    (heard : EvaluationStart.Request EvaluationRecovery.Profile ByteArray → EvaluationStart.Reply → Prop) :
    ∃ᶠ i in atTop, p.Read i ∧ x.grant ∈ p.rows i ∧
      ∃ actor ∈ actors, ∃ s, actor.runs i x.grant s ∧
        actor.store.authority.lineage = some p.pin ∧
        (∃ u v, configure p.config actor.endpointFor u = .ok actor.table v) ∧
        (∃ k ≥ p.snapshot i, (p.ledger k).pendingDispatch x.grant.call.key = some
          ⟨x.grant.call.operation, x.grant.call.request.claimant, x.grant.assignment,
            x.grant.call.request.descriptor⟩) ∧
        x.Issued p.exe actor.store actor.table s ∧
        let request := EvaluationRecovery.request x.work
        (EvaluationStart.caller request heard).Tr .ready (.submit request) .awaiting := by
  apply frequently_atTop.mpr
  intro n
  obtain ⟨i, after, cut, window, service⟩ := frequently_atTop.mp fair n
  obtain ⟨d, within, read, mem, firstHit⟩ := window.exact auth
  obtain ⟨actor, member, s, runs, pin, configured, j, first, k, last, ready⟩ := service d within firstHit mem
  have stored := GrantRecovery.State.records_survive_steps
    (auth.2.2.1 (Nat.zero_le (p.snapshot (i+d)))) auth.1
  have issued := ready.issued stored
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, current, _⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, submit⟩ := issued.submit heard
  exact ⟨i+d, by omega, read, mem, actor, member, s, runs, pin, configured,
    ⟨k, first.trans last, current⟩, issued, submit⟩

end Hydra.Controller.NamedEvaluationConsumer
