module

public import HydraWorkerLaws.SupervisedExecution
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraAuthorityLaws.Execution.ExecutionAuthority
import HydraFoundationProof.WP
import all HydraWorkerLaws.SupervisedExecution
import all HydraAuthorityLaws.Execution.RoutedQuiescence
import all HydraAuthority.WorkerRecovery
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.Capacity
import all HydraAuthorityLaws.Execution.ExecutionAuthority

/-! A remote worker can be reachable under several names. Account for each
independently exercisable run, including a Start with an unanswered result.
Within one such charge, delegated work can span overlapping authorities.
A fence on admission to new routes is separate from draining existing ones. -/

namespace Hydra.Agent.RemoteExecution

open SupervisedExecution WorkerRecovery WorkerExecution
open WorkerRecovery.RoutedQuiescence
open Hydra.WP Std.WP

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
  refine ⟨rfl, ?_, Phase.no_second_start .pending _ rfl, trivial⟩
  intro h
  cases h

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
  refine ⟨fun r hr => (holds _).mpr (Phase.outstanding_holds (covers r hr)), ?_⟩
  have fit := Hydra.ExecutionAuthority.outstanding_capacity p steps initial
    (runs.image (attempt ∘ bind)) (by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
      exact covers r (included hr))
  intro resource
  specialize fit resource
  unfold Capacity.load at fit ⊢
  rw [Finset.sum_image (distinct.mono included)] at fit
  exact fit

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
    {t : Nat} (later : cut ≤ t) :
    (h.actual t).outstanding ⊆ ⋃ r : h.routes cut, h.scope r.val := by
  have included : h.routes t ⊆ h.routes cut := by
    induction t, later using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ i hi ih => exact (freeze i hi).trans (Set.union_subset ih Set.Subset.rfl)
  intro w hw
  obtain ⟨r, member, controls⟩ := h.tracked t w hw
  exact Set.mem_iUnion.mpr ⟨⟨r, included member⟩, controls⟩

variable [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Actual calls behind a positive managed drain, with the intermediate
world at the handoff from the same executor's close to its join query. -/
@[expose] public def Calls (executor : Executor Operation Claimant Descriptor Output)
    (b : Run) (s t : Token) (closed : Fence Operation Claimant Descriptor)
    (joined : Join Operation Claimant Descriptor) : Prop :=
  b.identity = ⟨executor.scope, executor.occurrence b.handle⟩ ∧
  ∃ u, executor.close b s = .ok (some closed) u ∧
    executor.observeJoin b closed.reference u = .ok (some joined) t

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

/-- Recover the full association before reducing it to an opaque retained
reference. An existing reference alone is not evidence of these calls. -/
public theorem calls_of_quiesce {executor : Executor Operation Claimant Descriptor Output}
    {b : Run} {s t : Token} {q : Recovery.Quiescence}
    (ok : executor.managed.quiesce b.identity b.handle s = .ok (some q) t) :
    ∃ closed joined, Calls executor b s t closed joined ∧ check b closed joined = some q := by
  unfold Executor.managed at ok
  dsimp only at ok
  split at ok
  · rename_i same
    obtain ⟨answer, u, close, cont⟩ := eio_bind_ok ok
    cases answer with
    | none => cases (eio_pure_ok cont).1
    | some closed =>
      dsimp only at cont
      split at cont
      · obtain ⟨reply, v, join, done⟩ := eio_bind_ok cont
        cases reply with
        | none => cases (eio_pure_ok done).1
        | some joined =>
          obtain ⟨checked, rfl⟩ := eio_pure_ok done
          exact ⟨closed, joined, ⟨same, u, close, join⟩, checked⟩
      · cases (eio_pure_ok cont).1
  · cases (eio_pure_ok ok).1

/-- Interpretation of a fence and join pair. The roster closes by the
receipt cut. Each listed authority is observed empty under a local fence.
That fence must still cover the same scope if a name is reintroduced. -/
@[expose] public def History.Drain (h : History Route Work) (byCut : Nat) : Prop :=
  ∃ cut ≤ byCut, h.Frozen cut ∧ ∀ r ∈ h.routes cut, ∃ seen ≤ byCut,
    NoNewOutstanding h.actual (h.scope r) seen ∧
    h.scope r ∩ (h.actual seen).outstanding = ∅

/-- A retained drain continues to cover later settlement even when the
route observations came from different cuts. -/
public theorem History.quiet {h : History Route Work} {byCut : Nat}
    (evidence : h.Drain byCut) (effect : Nat) (later : byCut ≤ effect) :
    (h.actual effect).outstanding = ∅ := by
  obtain ⟨cut, early, fixed, samples⟩ := evidence
  have sample (r : h.routes cut) := samples r.val r.property
  exact quiet_of_closed_routes h.actual (fun r : h.routes cut => h.scope r.val)
    (fun r => (sample r).choose) effect
    (fun r => (sample r).choose_spec.1.trans later)
    (fun r => (sample r).choose_spec.2.1)
    (fun r => (sample r).choose_spec.2.2)
    (h.covers fixed (early.trans later))

/-- The real callback returns a usable reference only for its own binding.
The executor must justify the route and inventory facts for authenticated
fence and join observations, including delegated and in-flight work. -/
public theorem managed_quiet {executor : Executor Operation Claimant Descriptor Output}
    {b : Run} {s t : Token} {q : Recovery.Quiescence}
    (ok : executor.managed.quiesce b.identity b.handle s = .ok (some q) t)
    (history : Run → History Route Work) (byCut : Nat)
    (meaning : ∀ closed joined, Calls executor b s t closed joined →
      closed.binding = joined.binding → joined.fence = closed.reference →
      (history closed.binding).Drain byCut) :
    q.identity = b.identity ∧ ∀ effect ≥ byCut, ((history b).actual effect).outstanding = ∅ := by
  obtain ⟨closed, joined, calls, accepted⟩ := calls_of_quiesce ok
  obtain ⟨fence, join, ref, rfl⟩ := check_exact accepted
  have drain := meaning closed joined calls (fence.trans join.symm) ref
  rw [fence] at drain
  exact ⟨rfl, History.quiet drain⟩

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
    {h : DispatchHandle} {s t b x y : Token} {released : Bool}
    (route : worker.RetirementRoute launches journal boundary)
    (releases : worker.ReleasesTo ledger)
    (cold : worker.BindMiss h s b) (bound : worker.bind h s = .ok .bound t)
    (settled : worker.settle h x = .ok (.settled released) y)
    (kept : ∀ p q u, worker.Attachment h s t true p →
      Worker.Restore h launches journal boundary b p → worker.SettleRead h x u q → p = q)
    (used : ∀ u, launches.read h.key h.dispatch b ≠ .ok .retiredUnused u)
    (linked : Token → Token → String → Token → Token → Token → Prop)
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
  obtain ⟨_, ⟨kind, u, status, choice⟩, callback⟩ :=
    route.reattached releases cold bound settled kept
  have retained : (kind = .claimed ∨ kind = .retiredClaimed) ∧ ∃ ref v,
      journal.read h.key h.dispatch u = .ok (some ⟨boundary.identity h, some ref⟩) v := by
    cases kind with
    | retiredUnused => exact (used u status).elim
    | unknown => contradiction
    | unrecorded => cases choice
    | claimed | retiredClaimed =>
      refine ⟨by simp, ?_⟩
      obtain ⟨⟨identity, quiet⟩, v, found, same, phase⟩ := choice
      cases quiet with
      | none => cases phase
      | some ref =>
        change identity = boundary.identity h at same
        subst identity
        exact ⟨ref, v, found⟩
  obtain ⟨claimed, ref, v, found⟩ := retained
  obtain ⟨a, c, d, same, observed, written⟩ := prior kind u v ref status claimed found
  exact ⟨⟨kind, u, v, ref, a, c, d, status, claimed, same, found, observed, written⟩, callback,
    (managed_quiet (b := ⟨boundary.identity h, h⟩) observed history cut
      (meaning u v ref a c d same)).2⟩

private def late : History Bool Bool where
  actual t :=
    if t = 0 then ⟨∅, ∅⟩ else if t = 1 then ⟨∅, {true}⟩ else ⟨{true}, ∅⟩
  routes t := if t = 0 then {false} else Set.univ
  scope r := {r}
  tracked := by
    intro t w member
    by_cases zero : t = 0
    · simp [zero, Inventory.outstanding] at member
    · exact ⟨w, by simp [zero], Set.mem_singleton _⟩

/-- With no fence on adding routes the original authority can remain
quiet forever. A second authority can still acquire a launch right after
the sample, then turn it into live work under the same old binding. -/
public theorem late_authority :
    ∃ late : History Bool Bool, late.routes 0 = {false} ∧ late.scope = (fun r => {r}) ∧
    (late.actual 0).outstanding = ∅ ∧
    (∀ r ∈ late.routes 0, NoNewOutstanding late.actual (late.scope r) 0) ∧
    true ∈ (late.actual 1).permissions ∧ true ∈ (late.actual 2).live ∧
    ¬ late.Drain 0 := by
  refine ⟨late, rfl, rfl, by simp [late, Inventory.outstanding], ?_, Set.mem_singleton _, Set.mem_singleton _, ?_⟩
  · intro r member t _ w current
    have eq : r = false := member
    have same : w = r := current.1
    have newer := current.2
    cases t <;> simp [late, Inventory.outstanding, eq, same] at newer
  · intro drained
    have lost := History.quiet drained 1 (by decide)
    exact Set.notMem_empty true (lost ▸
      (show true ∈ (late.actual 1).outstanding from Or.inr (Set.mem_singleton _)))

/-- Reusing an occurrence and a join reference across different grants
can erase the difference even though crossing the original evidence fails.
Retain the exact binding through recovery. -/
public theorem same_reference :
    ∃ a b : Binding Nat Nat Nat, a ≠ b ∧
      check a ⟨a, "a"⟩ ⟨a, "a", "joined"⟩ = some ⟨a.identity, "joined"⟩ ∧
      check b ⟨b, "b"⟩ ⟨b, "b", "joined"⟩ = some ⟨a.identity, "joined"⟩ ∧
      check a ⟨a, "a"⟩ ⟨b, "b", "joined"⟩ = none := by
  let grant (n : Nat) : Binding Nat Nat Nat :=
    ⟨⟨"executor", "occurrence"⟩, ⟨⟨1, 0⟩, ⟨3, 4, 5, n⟩⟩⟩
  refine ⟨grant 1, grant 2, ?_⟩
  simp [check, validReference, grant]
  decide

end Hydra.Agent.RemoteExecution
