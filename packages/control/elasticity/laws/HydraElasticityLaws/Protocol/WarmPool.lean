module

public import Mathlib.Data.Finset.Card
public import HydraElasticity.WarmPool
public import HydraElasticitySession.Protocol.WarmPool
public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraSessions.EndpointSteps
public import HydraFoundationProof.WP
import all HydraElasticity.WarmPool
import all HydraElasticitySession.Protocol.WarmPool

/-! Successful controller observations at the actual IO world tokens, and their
choreographic warm-pool protocol projections. -/

namespace Hydra.Controller.WarmPool

open Hydra.WP Std.WP

variable {ledger : Ledger} {provider : Provider} {graceMs : Nat}
  {clock : IO Nat} {worker : Worker} {since idle : Option Idle}
  {s t : World}

section
set_option experimental.vcgen true

private theorem contracted
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .scaledDown) t) :
    ∃ demand now view u c v w,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      ledger.closeIdle worker.claimant demand.generation v = .ok true w ∧
      provider.set worker.claimant view.version false w = .ok () t ∧
      worker.baseline = false ∧ demand.charged = false ∧
      ¬ (!view.desired && !demand.openForLaunch) ∧
      (sample worker demand now since).start + graceMs ≤ now := by
  apply Triple.of_ok ok
  unfold reconcile activate contract
  vcgen
  all_goals subst_vars
  all_goals try (simp_all; done)
  all_goals try (split at * <;> simp_all)
  exact ⟨_, _, _, _, _, _, _, ‹ledger.observe _ _ = _›, ‹clock _ = _›,
    ‹provider.observe _ _ = _›, ‹ledger.closeIdle _ _ _ = _›,
    ‹provider.set _ _ false _ = _›, by simp_all +zetaDelta⟩

/-- Successful contraction observes the demand and replica, atomically
checks and closes this identity, then writes against the observed version. -/
public theorem scaledDown
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .scaledDown) t) :
    ∃ demand now view u c v w,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      ledger.closeIdle worker.claimant demand.generation v = .ok true w ∧
      provider.set worker.claimant view.version false w = .ok () t := by
  obtain ⟨d, n, x, u, c, v, w, a, b, r, closed, patch, _⟩ := contracted ok
  exact ⟨d, n, x, u, c, v, w, a, b, r, closed, patch⟩

/-- Reopening always follows a conditional request for one replica and a
fresh read of this claimant, including the already-desired case. -/
public theorem activated
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .activated) t) :
    ∃ demand now view fresh u c v p q,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      (worker.baseline = true ∨ demand.charged = true) ∧
      provider.set worker.claimant view.version true v = .ok () p ∧
      provider.observe worker.claimant p = .ok fresh q ∧
      fresh.desired = true ∧ fresh.ready = true ∧ fresh.version ≠ view.version ∧
      ∃ i, fresh.serving = some i ∧ ledger.reopen worker.claimant i q = .ok () t := by
  apply Triple.of_ok ok
  unfold reconcile activate contract
  vcgen
  all_goals subst_vars
  all_goals try (simp_all; done)
  all_goals try (split at * <;> simp_all)
  exact ⟨_, _, _, _, _, _, _, _, _, ‹ledger.observe _ _ = _›, ‹clock _ = _›,
    ‹provider.observe _ _ = _›, by simp_all, ‹provider.set _ _ true _ = _›,
    ‹provider.observe _ _ = _›, by simp_all, by simp_all [View.ready], by simp_all,
    _, ‹View.serving _ = some _›, ‹ledger.reopen _ _ _ = _›⟩

/-- Running without a new activation requires the very executor already
admitted by the ledger. The provider read ends this turn. -/
public theorem running
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .running) t) :
    idle = none ∧ ∃ demand now view u c i,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view t ∧
      (worker.baseline = true ∨ demand.charged = true) ∧
      view.desired = true ∧ demand.admitted = some i ∧ view.serving = some i := by
  apply Triple.of_ok ok
  unfold reconcile activate contract
  vcgen
  all_goals subst_vars
  all_goals try (simp_all [View.ready]; done)
  split at * <;> simp_all [View.ready]
  cases h : (‹View› : View).serving <;> simp_all

/-- The sample has an initial uncharged observation on this ledger followed
by the clock sample used for its start. The surrounding run supplies the
order of that observation before subsequent turns. -/
@[expose] public def Origin (ledger : Ledger) (clock : IO Nat) (idle : Idle) (s : World) : Prop :=
  ∃ u c d, ledger.observe idle.claimant s = .ok d u ∧
    d.charged = false ∧ d.generation = idle.generation ∧ clock u = .ok idle.start c

variable {past : List World}

private theorem sample_origin {demand : Demand} {now : Nat} {u c : World}
    (prior : ∀ old, since = some old → ∃ z ∈ past, Origin ledger clock old z)
    (observed : ledger.observe worker.claimant s = .ok demand u)
    (free : demand.charged = false) (tick : clock u = .ok now c) :
    let x := sample worker demand now since
    x.claimant = worker.claimant ∧ x.generation = demand.generation ∧ ∃ z ∈ s :: past, Origin ledger clock x z := by
  cases since with
  | none => exact ⟨rfl, rfl, s, List.mem_cons_self, u, c, demand, observed, free, rfl, tick⟩
  | some old =>
    simp only [sample]
    split
    · rename_i h
      obtain ⟨z, mem, origin⟩ := prior old rfl
      exact ⟨h.1, h.2.1, z, List.mem_cons_of_mem _ mem, origin⟩
    · exact ⟨rfl, rfl, s, List.mem_cons_self, u, c, demand, observed, free, rfl, tick⟩

/-- Actual successful calls since the last reset, newest first. Each turn
uses the previous output. Work for other claimants may intervene. -/
public inductive Carries (ledger : Ledger) (provider : Provider) (graceMs : Nat)
    (clock : IO Nat) (worker : Worker) : List World → Option Idle → Prop where
  /-- Start or recover with no retained interval. -/
  | reset : Carries ledger provider graceMs clock worker [] none
  /-- Record the input world at the next successful call. -/
  | step {past old next action s t} :
      Carries ledger provider graceMs clock worker past old →
      reconcile ledger provider graceMs clock worker old s = .ok (next, action) t →
      Carries ledger provider graceMs clock worker (s :: past) next

/-- Every retained interval starts at an actual uncharged observation in
the successful calls that generated this interval. -/
public theorem Carries.origin (run : Carries ledger provider graceMs clock worker past since) :
    ∀ old, since = some old → ∃ z ∈ past, Origin ledger clock old z := by
  induction run with
  | reset => simp
  | @step past prior next action s t _ ok ih =>
    intro old saved
    subst next
    apply Triple.of_ok ok
    unfold reconcile activate contract
    vcgen
    all_goals subst_vars
    all_goals try (simp_all; done)
    have heq : sample worker _ _ prior = old :=
      Option.some.inj (Prod.mk.inj ‹(some _, Action.waiting) = (some old, _)›).1
    rw [← heq]
    have free : (‹Demand› : Demand).charged = false := by
      by_contra h
      exact ‹¬ (worker.baseline || _) = true› (Bool.or_eq_true _ _ |>.mpr (.inr (Bool.eq_true_of_not_eq_false h)))
    exact (sample_origin ih ‹ledger.observe _ _ = _› free ‹clock _ = _›).2.2

/-- The elapsed grace starts at an uncharged observation within the run.
Both that observation and the final atomic close use the same all-time count.
The provider patch consumes the version read in this turn. -/
public theorem grace (run : Carries ledger provider graceMs clock worker past since)
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .scaledDown) t) :
    worker.baseline = false ∧ ∃ z ∈ s :: past, ∃ d latest view start now u c r v x w,
      ledger.observe worker.claimant z = .ok d u ∧ d.charged = false ∧
      clock u = .ok start c ∧ ledger.observe worker.claimant s = .ok latest r ∧
      latest.charged = false ∧ latest.generation = d.generation ∧
      clock r = .ok now v ∧ start + graceMs ≤ now ∧
      provider.observe worker.claimant v = .ok view x ∧
      ledger.closeIdle worker.claimant d.generation x = .ok true w ∧
      provider.set worker.claimant view.version false w = .ok () t := by
  obtain ⟨d, now, view, u, c, v, w, observed, tick, read, closed, patch, floor, free, _, elapsed⟩ :=
    contracted ok
  obtain ⟨same, count, z, mem, y, b, original, first, empty, gen, began⟩ :=
    sample_origin run.origin observed free tick
  rw [same] at first
  rw [← count, ← gen] at closed
  exact ⟨floor, z, mem, original, d, view, _, now, y, b, u, c, v, w, first, empty,
    began, observed, free, count.symm.trans gen.symm, tick, elapsed, read, closed, patch⟩

/-- A missed grant and release interrupts a positive grace interval even
when the held bit is clear at both polls. This also excludes reusing the
wrong claimant's interval or a later clock sample after a rollback. -/
public theorem uninterrupted {old : Idle} (positive : 0 < graceMs)
    (ok : reconcile ledger provider graceMs clock worker (some old) s =
      .ok (idle, .scaledDown) t) :
    ∃ demand now u c,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      old.claimant = worker.claimant ∧ old.generation = demand.generation ∧
      old.start ≤ old.last ∧ old.last ≤ now ∧ old.start + graceMs ≤ now := by
  obtain ⟨d, now, _, u, c, _, _, observed, tick, _, _, _, _, _, _, elapsed⟩ := contracted ok
  simp only [sample] at elapsed
  split at elapsed
  · rename_i h
    exact ⟨d, now, u, c, observed, tick, h.1, h.2.1, h.2.2.1, h.2.2.2, elapsed⟩
  · dsimp only at elapsed
    omega

/-- Each intervening cut has no outstanding assignment. The authority
supplies exact finite assignment identities, append-only grants and
settlements, and identifies the initial and closing counts with the
generation in the controller trace. -/
public theorem continuous {A : Type} {first middle last released settled : Finset A}
    {generation : Nat} (grow : first ⊆ middle) (later : middle ⊆ last)
    (retained : released ⊆ settled) (idle : first ⊆ released)
    (observed : first.card = generation) (closed : last.card = generation) :
    middle ⊆ settled :=
  (Finset.eq_of_subset_of_card_le grow
    ((Finset.card_le_card later).trans (closed.trans observed.symm).le)) ▸ idle.trans retained

/-- Looking at two empty endpoints alone misses a grant and release even
when both grant and settlement histories are append-only. The initial
and middle cuts share the release set; the last cut adds the settlement. -/
public theorem missedBurst :
    ∃ first middle last released settled : Finset Unit,
      first ⊆ middle ∧ middle ⊆ last ∧ released ⊆ settled ∧
      first ⊆ released ∧ last ⊆ settled ∧ ¬ middle ⊆ released ∧
      last.card ≠ first.card :=
  ⟨∅, {()}, {()}, ∅, {()}, by decide⟩

/-- If the replica write loses its answer after a successful close, the
actual controller returns that error at the resulting IO state. It does
not compensate by opening the gate. The provider may have acted. -/
public theorem lostDown {d : Demand} {view : View} {now : Nat}
    {u v r x : World} {old : Idle} {e : IO.Error}
    (observe : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now v)
    (read : provider.observe worker.claimant v = .ok view r)
    (optional : worker.baseline = false) (free : d.charged = false)
    (up : view.desired = true) (key : old.claimant = worker.claimant)
    (count : old.generation = d.generation) (first : old.start ≤ old.last)
    (monotone : old.last ≤ now) (expired : old.start + graceMs ≤ now)
    (closed : ledger.closeIdle worker.claimant d.generation r = .ok true x)
    (lost : provider.set worker.claimant view.version false x = .error e t) :
    reconcile ledger provider graceMs clock worker (some old) s = .error e t := by
  apply Triple.error_of
  unfold reconcile contract
  vcgen
  all_goals try (simp_all; done)
  simp_all [idle, sample]; omega

end

end Hydra.Controller.WarmPool

namespace Hydra.Protocol.WarmPool

open Cslib Cslib.StatefulProcesses EndpointSteps

open Hydra.Controller.WarmPool Hydra.WP

variable {messages : List Message} {m : Message} {store : Store}

variable {ledger : Ledger} {provider : Provider} {graceMs : Nat} {clock : IO Nat}
    {worker : Worker} {since idle : Option Idle} {s t : World}

/-- Omitting the guard admits literal communication of a write after a
refused close. Those same observations exclude a successful contraction
at every output state of this invocation. -/
public theorem refused_close {demand : Demand} {view : View} {now : Nat} {u c v w : World}
    (observed : ledger.observe worker.claimant s = .ok demand u) (sampled : clock u = .ok now c)
    (inspected : provider.observe worker.claimant c = .ok view v)
    (refused : ledger.closeIdle worker.claimant demand.generation v = .ok false w) :
    let messages := contraction worker demand view false
    (∀ store : Store, ∃ final, network.MTr ⟨endpoint messages, store⟩
      (messages.map Message.label) final ∧ ∀ role, final.net role = .nil) ∧
    ∀ idle t, reconcile ledger provider graceMs clock worker since s ≠ .ok (idle, .scaledDown) t := by
  refine ⟨trace _, fun idle t ok => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, read, time, current, closed, _⟩ := scaledDown ok
  cases observed.symm.trans read
  cases sampled.symm.trans time
  cases inspected.symm.trans current
  cases refused.symm.trans closed

/-- A successful request for zero replicas selects a transcript. The clock
read is local. The observed grant generation guards the close, and the
observed provider version guards the subsequent write for this claimant.
The acknowledgment says nothing about actual replica termination. -/
public theorem scaledDown_trace
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .scaledDown) t) :
    ∃ demand now view u c v w,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      ledger.closeIdle worker.claimant demand.generation v = .ok true w ∧
      provider.set worker.claimant view.version false w = .ok () t ∧
      ∀ store : Store, ∃ final,
        let messages := contraction worker demand view true
        network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
          ∀ role, final.net role = .nil := by
  obtain ⟨demand, now, view, u, c, v, w, observed, sampled, inspected, closed, written⟩ := scaledDown ok
  exact ⟨demand, now, view, u, c, v, w, observed, sampled, inspected, closed, written,
    trace (contraction worker demand view true)⟩

/-- Successful activation selects a transcript with a second provider
observation. Reopening uses the instance in that fresh observation. -/
public theorem activated_trace
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .activated) t) :
    ∃ demand now view fresh u c v p q,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      (worker.baseline = true ∨ demand.charged = true) ∧
      provider.set worker.claimant view.version true v = .ok () p ∧
      provider.observe worker.claimant p = .ok fresh q ∧
      fresh.desired = true ∧ fresh.ready = true ∧ fresh.version ≠ view.version ∧
      ∃ i, fresh.serving = some i ∧ ledger.reopen worker.claimant i q = .ok () t ∧
      ∀ store : Store, ∃ final,
        let messages := activation worker demand view fresh i
        network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
          ∀ role, final.net role = .nil := by
  obtain ⟨d, n, x, y, u, c, v, p, q, read, tick, inspect, needed, write, next, desired,
    ready, changed, i, serving, reopened⟩ := activated ok
  exact ⟨d, n, x, y, u, c, v, p, q, read, tick, inspect, needed, write, next, desired,
    ready, changed, i, serving, reopened, trace (activation worker d x y i)⟩

end Hydra.Protocol.WarmPool
