module

public import HydraWorkerLaws.SupervisedExecution
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraFoundationProof.WP
import all HydraWorkerLaws.SupervisedExecution
import all HydraAuthorityLaws.Execution.RoutedQuiescence
import all HydraAuthority.WorkerRecovery
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.Capacity
import all HydraAuthorityLaws.Execution.ExecutionAuthority

/-! A remote worker can be reachable under several names. Account for each
independently exercisable run, including a Start with an unanswered result,
and order each issue and start separately in the common authority history across
all routes. A fence on admission to new routes is separate from draining existing ones. -/

namespace Hydra.Agent.RemoteExecution
open SupervisedExecution WorkerRecovery WorkerExecution WorkerRecovery.RoutedQuiescence Hydra.WP Std.WP
variable {Operation Claimant Descriptor Output : Type}
local notation "Run" => Binding Operation Claimant Descriptor

/-- The capacity key, within one reservation history. Lookup and recovery
must still use the full binding, including worker, descriptor and occurrence. -/
@[expose] public def attempt (b : Run) : Hydra.ExecutionAuthority.Attempt :=
  (b.handle.key, b.handle.dispatch.assignment)

/-- A reconnected caller can have a new public name. A matching live sample
can authorize adoption. A retained start claim alone cannot supply one. -/
@[expose] public def Adopts {Name Work : Type*} (resolve : Name → Option Run) (name : Name)
    (b : Run) (sample : Observation Run Work) (epoch : Nat) (work : Work) : Prop :=
  resolve name = some b ∧ sample.Adoptable b epoch work

/-- Recover the original binding and a physical observation of the work
under that binding. No uniqueness of the public name is required. -/
public theorem adopts_iff {Name Work : Type*} (resolve : Name → Option Run) (name : Name)
    (b : Run) (sample : Observation Run Work) (epoch : Nat) (work : Work)
    {actual : Inventory Work} (exactRead : sample.Interprets actual) :
    Adopts resolve name b sample epoch work ↔
      resolve name = some b ∧ sample.attempt = b ∧ sample.epoch = epoch ∧
      work ∈ sample.scope ∧ work ∈ actual.live :=
  and_congr_right' (sample.adoptable_iff exactRead b epoch work)

/-- A Start that consumed a pending permission still holds capacity when
the reply is lost. A retry through another name for the same binding reads
the original phase history. No sequence of intervening events gives it a
second fresh Start. Separate launch authorities must justify this sharing. -/
public theorem lost_start [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]
    {Name : Type*} (before after : Name → Run) (old new : Name)
    (same : before old = after new) (phase : Run → Phase)
    (pending : phase (before old) = .pending) (events : Run → List (Event Unit)) :
    let state := (phase (before old)).observeStart false
    let next := Function.update phase (before old) state.2
    state.1 = none ∧ (next (after new)).holds ∧
      ((events (after new)).foldl Phase.advance (next (after new))).start.1 ≠ .started ∧
      attempt (before old) = attempt (after new) := by
  simp only [← same, pending, Function.update_self]
  exact ⟨rfl, Phase.noConfusion, Phase.no_second_start .pending _ rfl, trivial⟩

/-- Each independent run, including any exercisable launch, needs its own
allocation. Adapters must size it for all delegated work. Multiple
names for the same physical run do not contribute extra charges. -/
public theorem charged {Physical Resource Context Principal Worker Work : Type*}
    (p : Hydra.ExecutionAuthority.Policy Context Principal Worker Work Resource)
    {s t : Hydra.ExecutionAuthority.State Context}
    (steps : Relation.ReflTransGen (Hydra.ExecutionAuthority.Step p) s t)
    (initial : Hydra.ExecutionAuthority.Safe p s)
    (bind : Physical → Run) (actual : Inventory Physical) (runs : Finset Physical)
    (included : (↑runs : Set Physical) ⊆ actual.outstanding)
    (distinct : Set.InjOn (attempt ∘ bind) actual.outstanding)
    (covers : ∀ r ∈ actual.outstanding, (t.phase (attempt (bind r))).outstanding) :
    Set.MapsTo (attempt ∘ bind) actual.outstanding (↑t.reservation.held) ∧
    Capacity.withinCapacity (p.limit t.reservation.context)
      (fun r => p.charge (attempt (bind r))) runs := by
  have holds := (Hydra.ExecutionAuthority.safe_history p steps initial).2
  refine ⟨fun r hr => (holds _).mpr (Phase.outstanding_holds (covers r hr)), fun resource => ?_⟩
  have fit := Hydra.ExecutionAuthority.outstanding_capacity p steps initial (runs.image (attempt ∘ bind))
    (fun a ha => let ⟨r, hr, h⟩ := Finset.mem_image.mp ha; h ▸ covers r (included hr)) resource
  unfold Capacity.load at fit ⊢; rwa [Finset.sum_image (distinct.mono included)] at fit

/-- Physical views of one bound run. A route can control a user task, an
in-flight permission, a descendant or a delegated executor. Scopes can
overlap, and the roster can change while the run is live. -/
public structure History (Route Work : Type*) where
  /-- Complete physical inventory, indexed by cuts for this binding. -/
  actual : Nat → Inventory Work
  /-- Which authorities still need accounting, including earlier routes. -/
  routes : Nat → Set Route
  /-- The physical scope of an authority during its lifetime. -/
  scope : Route → Set Work
  /-- Every live item or exercisable right falls under a recorded route. -/
  tracked : ∀ t, ∀ w ∈ (actual t).outstanding, ∃ r ∈ routes t, w ∈ scope r

variable {Route Work : Type*}

/-- Freeze admission to new authorities for this run, not all activity.
An existing route can still have an unanswered Start or delegated work. -/
@[expose] public def History.Frozen (h : History Route Work) (cut : Nat) : Prop :=
  ∀ t ≥ cut, h.routes (t+1) ⊆ h.routes t ∪ h.routes cut

/-- The retained roster at a closed admission boundary covers every later
outstanding occurrence, even if some of its original routes disappear. -/
public theorem History.covers (h : History Route Work) {cut : Nat} (freeze : h.Frozen cut)
    {t : Nat} (later : cut ≤ t) : (h.actual t).outstanding ⊆ ⋃ r : h.routes cut, h.scope r.val := by
  have included : h.routes t ⊆ h.routes cut := by
    induction t, later using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ i hi ih => exact (freeze i hi).trans (Set.union_subset ih Set.Subset.rfl)
  intro w hw; obtain ⟨r, member, controls⟩ := h.tracked t w hw; exact Set.mem_iUnion.mpr ⟨⟨r, included member⟩, controls⟩

variable [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- Actual calls behind a positive managed drain, with the intermediate
world at the handoff from the same executor's close to its join query. -/
@[expose] public def Calls (executor : Executor Operation Claimant Descriptor Output)
    (b : Run) (s t : World) (closed : Fence Operation Claimant Descriptor)
    (joined : Join Operation Claimant Descriptor) : Prop :=
  b.identity = ⟨executor.scope, executor.occurrence b.handle⟩ ∧
  ∃ u, executor.close b s = .ok (some closed) u ∧
    executor.observeJoin b closed.reference u = .ok (some joined) t

/-- Recover the full association before reducing it to an opaque retained
reference. An existing reference alone is not evidence of these calls. -/
public theorem calls_of_quiesce {executor : Executor Operation Claimant Descriptor Output}
    {b : Run} {s t : World} {q : Recovery.Quiescence}
    (ok : executor.managed.quiesce b.identity b.handle s = .ok (some q) t) :
    ∃ closed joined, Calls executor b s t closed joined ∧ check b closed joined = some q := by
  obtain ⟨same, closed, u, joined, close, join, accepted⟩ := Executor.observed ok
  exact ⟨closed, joined, ⟨same, u, close, join⟩, accepted⟩

/-- Interpretation of a fence and join pair. The roster closes by the
receipt cut. Each listed authority is observed empty under a local fence.
That fence must still cover the same scope if a name is reintroduced. -/
@[expose] public def History.Drain (h : History Route Work) (byCut : Nat) : Prop :=
  ∃ cut ≤ byCut, h.Frozen cut ∧ ∀ r ∈ h.routes cut, ∃ seen ≤ byCut,
    NoNewOutstanding h.actual (h.scope r) seen ∧ h.scope r ∩ (h.actual seen).outstanding = ∅

/-- A retained drain continues to cover later settlement even when the
route observations came from different cuts. -/
public theorem History.quiet {h : History Route Work} {byCut : Nat}
    (evidence : h.Drain byCut) (effect : Nat) (later : byCut ≤ effect) : (h.actual effect).outstanding = ∅ := by
  obtain ⟨cut, early, fixed, samples⟩ := evidence; have s (r : h.routes cut) := samples r.val r.property
  exact quiet_of_closed_routes h.actual (fun r : h.routes cut => h.scope r.val) (fun r => (s r).choose)
    effect (fun r => (s r).choose_spec.1.trans later) (fun r => (s r).choose_spec.2.1)
    (fun r => (s r).choose_spec.2.2) (h.covers fixed (early.trans later))

/-- The real callback returns a usable reference only for its own binding.
The executor must justify the route and inventory facts for authenticated
fence and join observations, including delegated and in-flight work. -/
public theorem managed_quiet {executor : Executor Operation Claimant Descriptor Output}
    {b : Run} {s t : World} {q : Recovery.Quiescence}
    (ok : executor.managed.quiesce b.identity b.handle s = .ok (some q) t) (history : Run → History Route Work) (byCut : Nat)
    (meaning : ∀ closed joined, Calls executor b s t closed joined →
      closed.binding = joined.binding → joined.fence = closed.reference → (history closed.binding).Drain byCut) :
    q.identity = b.identity ∧ ∀ effect ≥ byCut, ((history b).actual effect).outstanding = ∅ := by
  obtain ⟨closed, joined, calls, accepted⟩ := calls_of_quiesce ok
  obtain ⟨fence, join, ref, rfl⟩ := check_exact accepted
  have drain := meaning closed joined calls (fence.trans join.symm) ref
  rw [fence] at drain; exact ⟨rfl, History.quiet drain⟩

open Hydra.Agent.ExecutionAuthority (Worker ManagedExecution)
open Hydra.Agent.Recovery (Journal ManagedJournal)
open Hydra.Agent.Control (DispatchHandle)

/-- A cold reattachment of a consumed grant returned a settlement reply.
The provider must trace the recovered reference to an earlier accepted
supervisor call and journal write, and interpret the matched fence and join
over all delegated routes. The ledger effect must occur at or after the
drain cut for physical quiet there. -/
public theorem reattached_quiet {Decision Read : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {ledger : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read}
    {executor : Executor UInt64 UInt64 String Output}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {launches : Journal UInt64 UInt64 String} {journal : ManagedJournal UInt64 UInt64 String}
    {h : DispatchHandle} {s t b x y : World} {released : Bool}
    (route : worker.RetirementRoute launches journal boundary)
    (releases : worker.ReleasesTo ledger)
    (cold : worker.BindMiss h s b) (bound : worker.bind h s = .ok .bound t)
    (settled : worker.settle h x = .ok (.settled released) y)
    (kept : ∀ p q u, worker.Attachment h s t true p →
      Worker.Restore h launches journal boundary b p → worker.SettleRead h x u q → p = q)
    (used : ∀ u, launches.read h.key h.dispatch b ≠ .ok .retiredUnused u)
    (linked : World → World → String → World → World → World → Prop)
    (prior : ∀ kind u v ref, launches.read h.key h.dispatch b = .ok kind u →
      (kind = .claimed ∨ kind = .retiredClaimed) → journal.read h.key h.dispatch u =
      .ok (some ⟨boundary.identity h, some ref⟩) v → ∃ a c d,
        linked u v ref a c d ∧ executor.managed.quiesce (boundary.identity h) h a =
          .ok (some ⟨boundary.identity h, ref⟩) c ∧
        journal.recordQuiet h.key h.dispatch ⟨boundary.identity h, ref⟩ c = .ok true d)
    (history : Binding UInt64 UInt64 String → History Route Work) (cut : Nat)
    (meaning : ∀ u v ref a c d, linked u v ref a c d →
      ∀ closed joined, Calls executor ⟨boundary.identity h, h⟩ a c closed joined →
      closed.binding = joined.binding → joined.fence = closed.reference →
      (history closed.binding).Drain cut) :
    (∃ kind u v ref a c d,
      launches.read h.key h.dispatch b = .ok kind u ∧
      (kind = .claimed ∨ kind = .retiredClaimed) ∧ linked u v ref a c d ∧
      journal.read h.key h.dispatch u = .ok (some ⟨boundary.identity h, some ref⟩) v ∧
      executor.managed.quiesce (boundary.identity h) h a =
        .ok (some ⟨boundary.identity h, ref⟩) c ∧
      journal.recordQuiet h.key h.dispatch ⟨boundary.identity h, ref⟩ c = .ok true d) ∧
    (∃ i j k, worker.SettleRead h x i .quiescent ∧ worker.SettlementGate h i j ∧
      ledger.release h.key h.dispatch.assignment j = .ok released k) ∧
    ∀ effect ≥ cut, ((history ⟨boundary.identity h, h⟩).actual effect).outstanding = ∅ := by
  obtain ⟨_, ⟨kind, u, status, choice⟩, callback⟩ := route.reattached releases cold bound settled kept
  have ⟨claimed, ref, v, found⟩ : (kind = .claimed ∨ kind = .retiredClaimed) ∧ ∃ ref v,
      journal.read h.key h.dispatch u = .ok (some ⟨boundary.identity h, some ref⟩) v := by
    cases kind with
    | retiredUnused => exact (used u status).elim
    | unknown => contradiction
    | unrecorded => cases choice
    | claimed | retiredClaimed =>
      obtain ⟨⟨identity, _ | ref⟩, v, found, same, phase⟩ := choice
      · cases phase
      · cases (same : identity = _); exact ⟨by simp, ref, v, found⟩
  obtain ⟨a, c, d, same, observed, written⟩ := prior kind u v ref status claimed found
  exact ⟨⟨kind, u, v, ref, a, c, d, status, claimed, same, found, observed, written⟩, callback,
    (managed_quiet (b := ⟨boundary.identity h, h⟩) observed history cut (meaning u v ref a c d same)).2⟩

private def late : History Bool Bool where
  actual t := if t = 0 then ⟨∅, ∅⟩ else if t = 1 then ⟨∅, {true}⟩ else ⟨{true}, ∅⟩
  routes t := if t = 0 then {false} else Set.univ
  scope r := {r}
  tracked t w member := by by_cases zero : t = 0 <;> simp_all [Inventory.outstanding]

/-- With no fence on adding routes the original authority can remain
quiet forever. A second authority can still acquire a launch right after
the sample, then turn it into live work under the same old binding. -/
public theorem late_authority :
    ∃ late : History Bool Bool, late.routes 0 = {false} ∧ late.scope = (fun r => {r}) ∧
    (late.actual 0).outstanding = ∅ ∧
    (∀ r ∈ late.routes 0, NoNewOutstanding late.actual (late.scope r) 0) ∧
    true ∈ (late.actual 1).permissions ∧ true ∈ (late.actual 2).live ∧
    ¬ late.Drain 0 := by
  refine ⟨late, rfl, rfl, by simp [late, Inventory.outstanding], fun r h t _ w c => ?_,
    Set.mem_singleton _, Set.mem_singleton _, fun drained => Set.notMem_empty true
      (History.quiet drained 1 (by decide) ▸ (show true ∈ (late.actual 1).outstanding from Or.inr (Set.mem_singleton _)))⟩
  cases h; cases (c.1 : w = false); cases t <;> simp [late, Inventory.outstanding] at c

/-- Reusing an occurrence and a join reference across different grants
can erase the difference even though crossing the original evidence fails.
Retain the exact binding through recovery. -/
public theorem same_reference :
    ∃ a b : Binding Nat Nat Nat, a ≠ b ∧
      check a ⟨a, "a"⟩ ⟨a, "a", "joined"⟩ = some ⟨a.identity, "joined"⟩ ∧
      check b ⟨b, "b"⟩ ⟨b, "b", "joined"⟩ = some ⟨a.identity, "joined"⟩ ∧
      check a ⟨a, "a"⟩ ⟨b, "b", "joined"⟩ = none :=
  let grant (n : Nat) : Binding Nat Nat Nat := ⟨⟨"executor", "occurrence"⟩, ⟨⟨1, 0⟩, ⟨3, 4, 5, n⟩⟩⟩
  ⟨grant 1, grant 2, by simp [check, validReference, grant]; decide⟩
end Hydra.Agent.RemoteExecution

namespace Hydra.Agent.RemoteExecution.Launch
open WorkerRecovery WorkerExecution SupervisedExecution
open Hydra.ExecutionAuthority (Attempt Policy State Step Guard Safe)
variable {Operation Claimant Descriptor : Type} {Context Principal Worker Work Resource Physical : Type*}

/-- A cut across the authority and every route, including old endpoints. -/
public structure Cut (Context Physical : Type*) where
  /-- Shared assignments, holds and worker phases. -/
  ledger : State Context
  /-- All independent runs and unused launch rights. -/
  actual : Inventory Physical

variable (p : Policy Context Principal Worker Work Resource)
    (bind : Physical → Binding Operation Claimant Descriptor)
    (journal : Attempt → Option (Binding Operation Claimant Descriptor))
    (registered : Cut Context Physical → Binding Operation Claimant Descriptor → Prop)

/-- The route was enrolled before issue and the protected record matches
the binding. The adapter must justify persistence of that record. -/
public structure Issued (s t : Cut Context Physical) (r : Physical) : Prop where
  /-- A new physical launch right. -/
  right : r ∈ t.actual.permissions
  /-- It was previously absent. -/
  fresh : r ∉ s.actual.permissions
  /-- A registered route for the full binding at issue. -/
  enrolled : registered s (bind r)
  /-- The retained evidence binds the occurrence to the exact grant. -/
  recorded : journal (attempt (bind r)) = some (bind r)
  /-- Check the reservation and current authority at issue. -/
  allowed : Guard p s.ledger (attempt (bind r)) .begin
  /-- Install the pending phase. -/
  pending : t.ledger.phase (attempt (bind r)) = .pending

/-- Project each effect at the execution boundary. Observations and
refusals with no effect can be omitted. -/
public structure Move (s t : Cut Context Physical) : Prop where
  /-- A single checked transition in the common authority. -/
  step : Step p s.ledger t.ledger
  /-- Serialize issue even when two names address different executors. -/
  issue : ∃ selected : Option Physical, ∀ r ∈ t.actual.permissions,
    r ∉ s.actual.permissions → selected = some r ∧ Issued p bind journal registered s t r
  /-- No retained right remains exercisable after use or revocation. -/
  pending : ∀ r ∈ s.actual.permissions, r ∈ t.actual.permissions →
    t.ledger.phase (attempt (bind r)) = .pending
  /-- A new physical action exercises its own previously issued right. -/
  start : ∀ r ∈ t.actual.live, r ∉ s.actual.live →
    r ∈ s.actual.permissions ∧ t.ledger.phase (attempt (bind r)) = .active
  /-- No surviving action has been confirmed quiet. -/
  running : ∀ r ∈ s.actual.live, r ∈ t.actual.live → (t.ledger.phase (attempt (bind r))).live

/-- Every outstanding occurrence has a unique allocation, a matching
protected identity and an appropriate worker phase. -/
public structure Aligned (s : Cut Context Physical) : Prop where
  /-- Overlapping independent occurrences cannot share a slot. -/
  distinct : Set.InjOn (attempt ∘ bind) s.actual.outstanding
  /-- Recover the exact protected occurrence and dispatch. -/
  bound : ∀ r ∈ s.actual.outstanding, journal (attempt (bind r)) = some (bind r)
  /-- Every exercisable right still has its pending phase. -/
  pending : ∀ r ∈ s.actual.permissions, s.ledger.phase (attempt (bind r)) = .pending
  /-- Active descendants count even while stopping. -/
  running : ∀ r ∈ s.actual.live, (s.ledger.phase (attempt (bind r))).live

variable {p bind journal registered} {s t u : Cut Context Physical} {r q : Physical}

public theorem Aligned.covers (ok : Aligned bind journal s) :
    ∀ r ∈ s.actual.outstanding, (s.ledger.phase (attempt (bind r))).outstanding := by
  rintro r (h | h) <;> [exact Or.inl (ok.running r h); exact Or.inr (ok.pending r h)]

private theorem Move.classify (m : Move p bind journal registered s t)
    (h : r ∈ t.actual.outstanding) : r ∈ s.actual.outstanding ∨ Issued p bind journal registered s t r := by
  obtain h | h := h
  · exact by_cases (fun old : r ∈ s.actual.live => .inl (.inl old)) fun old => .inl (.inr (m.start r h old).1)
  · exact by_cases (fun old : r ∈ s.actual.permissions => .inl (.inr old)) fun old => .inr (m.issue.choose_spec r h old).2

private theorem Issued.separate (issued : Issued p bind journal registered s t r)
    (ok : Aligned bind journal s) (old : q ∈ s.actual.outstanding) : attempt (bind r) ≠ attempt (bind q) := by
  intro same; have h := ok.covers q old; simp [← same, issued.allowed.1, Phase.outstanding, Phase.live] at h

/-- A new permission cannot collide with an earlier charge, even when
the old route is being replaced in the same transition. -/
public theorem Move.aligned (m : Move p bind journal registered s t)
    (ok : Aligned bind journal s) : Aligned bind journal t := by
  refine ⟨fun r hr q hq same => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rcases m.classify hr with a | a <;> rcases m.classify hq with b | b
    · exact ok.distinct a b same
    · exact (b.separate ok a same.symm).elim
    · exact (a.separate ok b same).elim
    · obtain ⟨_, one⟩ := m.issue; exact Option.some.inj ((one r a.right a.fresh).1.symm.trans (one q b.right b.fresh).1)
  · rcases m.classify hr with a | a <;> [exact ok.bound r a; exact a.recorded]
  · exact by_cases (m.pending r · hr) fun old => (m.issue.choose_spec r hr old).2.pending
  · exact by_cases (m.running r · hr) fun old => by rw [(m.start r hr old).2]; trivial

variable (path : Relation.ReflTransGen (Move p bind journal registered) s t)
    (empty : s.actual.outstanding = ∅)
include path empty

/-- Every finite prefix preserves alignment and projects to a checked
authority history. Recovery must include the preceding history. -/
public theorem aligned : Aligned bind journal t ∧
    Relation.ReflTransGen (Step p) s.ledger t.ledger := by
  induction path with
  | refl => have e : ∀ x, x ∉ s.actual.outstanding := by simp [empty]
            exact ⟨⟨fun _ h => (e _ h).elim, fun _ h => (e _ h).elim,
              fun _ h => (e _ (.inr h)).elim, fun _ h => (e _ (.inl h)).elim⟩, .refl⟩
  | tail _ m ih => exact ⟨m.aligned ih.1, ih.2.tail m.step⟩

/-- An earlier enrollment and issue under the exact identity precede
the new physical action. Authority is checked again at the action itself
and the original right is consumed, even if no reply arrives. -/
public theorem before_start (move : Move p bind journal registered t u)
    (started : r ∈ u.actual.live) (first : r ∉ t.actual.live) :
    (∃ a b, Relation.ReflTransGen (Move p bind journal registered) s a ∧
      Move p bind journal registered a b ∧ Issued p bind journal registered a b r ∧
      Relation.ReflTransGen (Move p bind journal registered) b t) ∧
    Guard p t.ledger (attempt (bind r)) .start ∧ r ∉ u.actual.permissions := by
  obtain ⟨right, active⟩ := move.start r started first
  have pending := (aligned path empty).1.pending r right
  refine ⟨?_, Hydra.ExecutionAuthority.start_guarded p move.step _ (by simp [pending]) active,
    fun retained => by have := move.pending r right retained; simp [active] at this⟩
  clear pending started first active move
  induction path with
  | refl => have m : r ∈ s.actual.outstanding := .inr right; simp [empty] at m
  | @tail a _ prior m ih =>
    by_cases old : r ∈ a.actual.permissions
    · obtain ⟨a, b, p1, i1, rec1, p2⟩ := ih old; exact ⟨a, b, p1, i1, rec1, p2.tail m⟩
    · exact ⟨_, _, prior, m, (m.issue.choose_spec r right old).2, .refl⟩

/-- Count any finite collection of independent runs or permissions once
each, regardless of agreement on names, descriptors or logical work. -/
public theorem capacity (initial : Safe p s.ledger) (runs : Finset Physical)
    (included : (↑runs : Set Physical) ⊆ t.actual.outstanding) :
    Set.MapsTo (attempt ∘ bind) t.actual.outstanding (↑t.ledger.reservation.held) ∧
    Capacity.withinCapacity (p.limit t.ledger.reservation.context)
      (fun r => p.charge (attempt (bind r))) runs := by
  obtain ⟨ok, steps⟩ := aligned path empty
  exact charged p steps initial bind t.actual runs included ok.distinct ok.covers

/-- Two exact samples at one cut may support adoption through different
names. If their charges coincide, they describe one physical occurrence
and the recovered binding agrees with the protected record. -/
public theorem aliases {Name : Type*} (resolve : Name → Option (Binding Operation Claimant Descriptor))
    (left right : Name) (a b : Observation (Binding Operation Claimant Descriptor) Physical) (epoch : Nat)
    (exactA : a.Interprets t.actual) (exactB : b.Interprets t.actual)
    (first : Adopts resolve left (bind r) a epoch r) (second : Adopts resolve right (bind q) b epoch q)
    (same : attempt (bind r) = attempt (bind q)) :
    r = q ∧ resolve left = resolve right ∧ journal (attempt (bind r)) = resolve left := by
  have ok := (aligned path empty).1
  have live := ((adopts_iff _ _ _ _ _ _ exactA).mp first).2.2.2.2
  have other := ((adopts_iff _ _ _ _ _ _ exactB).mp second).2.2.2.2
  have eq := ok.distinct (show r ∈ t.actual.outstanding from .inl live) (show q ∈ t.actual.outstanding from .inl other) same
  subst q; exact ⟨rfl, first.1.trans second.1.symm, (ok.bound _ (.inl live)).trans first.1.symm⟩
end Hydra.Agent.RemoteExecution.Launch
