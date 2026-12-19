module

public import Mathlib.Data.Finset.Card
public import HydraElasticity.WarmPool
import all HydraElasticity.WarmPool
import HydraFoundationProof.WP

/-! Successful controller observations at the actual IO world tokens.
The authority supplies the history corresponding to those observations.
The replica provider supplies one identity, fenced versions and readiness. -/

namespace Hydra.Controller.WarmPool

open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {ledger : Ledger} {provider : Provider} {graceMs : Nat}
  {clock : IO Nat} {worker : Worker} {since idle : Option Idle}
  {s t : Token}

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {u v : Token} (ok : (x >>= f) u = .ok b v) :
    ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a w hx _ _ hf
  exact ⟨a, w, hx, hf⟩

private theorem pure_run {α : Type} (a : α) (u : Token) :
    (pure a : IO α) u = .ok a u :=
  Triple.ok_of (Triple.pure a fun _ hu => ⟨rfl, hu⟩)

end

private theorem eioBindErrorMpr {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {e : ε} {u v : Token}
    (h : x u = .error e v ∨ ∃ a w, x u = .ok a w ∧ f a w = .error e v) :
    (x >>= f) u = .error e v := by
  rcases h with err | ⟨a, w, hx, hf⟩
  · exact Hydra.WP.EIO.bind_of_error f err
  · rw [Hydra.WP.EIO.bind_of_ok f hx]
    exact hf

private theorem activate_result {key : UInt64} {view : View} {action : Action}
    (ok : activate ledger provider key view s = .ok (idle, action) t) :
    idle = none ∧ (action = .warming ∨
      action = .activated ∧ ∃ u v fresh,
        provider.set key view.version true s = .ok () u ∧
        provider.observe key u = .ok fresh v ∧ fresh.desired = true ∧
        fresh.ready = true ∧ fresh.version ≠ view.version ∧
        ∃ i, fresh.serving = some i ∧ ledger.reopen key i v = .ok () t) := by
  unfold activate at ok
  obtain ⟨_, u, patch, ok⟩ := eioBindOk ok
  obtain ⟨fresh, v, read, ok⟩ := eioBindOk ok
  cases serving : fresh.serving with
  | none =>
    simp only [serving] at ok
    rw [pure_run] at ok
    cases ok
    exact ⟨rfl, .inl rfl⟩
  | some i =>
    simp only [serving] at ok
    split at ok
    · rename_i positive
      obtain ⟨_, y, reopened, result⟩ := eioBindOk ok
      rw [pure_run] at result
      cases result
      simp only [Bool.and_eq_true, bne_iff_ne] at positive
      exact ⟨rfl, .inr ⟨rfl, u, v, fresh, patch, read, positive.1,
        by simp [View.ready, serving], positive.2, i, serving, reopened⟩⟩
    · rw [pure_run] at ok
      cases ok
      exact ⟨rfl, .inl rfl⟩

private theorem contract_result {key : UInt64} {generation : Nat} {view : View} {action : Action}
    (ok : contract ledger provider key generation view s = .ok (idle, action) t) :
    idle = none ∧ (action = .raced ∨ action = .scaledDown ∧ ∃ u,
      ledger.closeIdle key generation s = .ok true u ∧
      provider.set key view.version false u = .ok () t) := by
  unfold contract at ok
  obtain ⟨closed, u, guard, ok⟩ := eioBindOk ok
  cases closed
  · change (pure _ : IO Result) _ = _ at ok
    rw [pure_run] at ok
    cases ok
    exact ⟨rfl, .inl rfl⟩
  · obtain ⟨_, y, patch, result⟩ := eioBindOk ok
    rw [pure_run] at result
    cases result
    exact ⟨rfl, .inr ⟨rfl, u, guard, patch⟩⟩

private theorem contracted
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .scaledDown) t) :
    ∃ demand now view u c v w,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      ledger.closeIdle worker.claimant demand.generation v = .ok true w ∧
      provider.set worker.claimant view.version false w = .ok () t ∧
      worker.baseline = false ∧ demand.charged = false ∧
      (sample worker demand now since).start + graceMs ≤ now := by
  unfold reconcile at ok
  obtain ⟨demand, u, observed, ok⟩ := eioBindOk ok
  obtain ⟨now, c, tick, ok⟩ := eioBindOk ok
  obtain ⟨view, v, read, ok⟩ := eioBindOk ok
  split at ok
  · split at ok
    · rw [pure_run] at ok
      split at ok <;> cases ok
    · have := activate_result ok
      simp at this
  · rename_i free
    split at ok
    · rw [pure_run] at ok
      cases ok
    · dsimp only at ok
      split at ok
      · rename_i expired
        rcases (contract_result ok).2 with wrong | ⟨_, w, close, patch⟩
        · contradiction
        simp at free
        exact ⟨demand, now, view, u, c, v, w, observed, tick, read, close, patch, free.1, free.2, expired⟩
      · rw [pure_run] at ok
        cases ok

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
  unfold reconcile at ok
  obtain ⟨demand, u, observed, ok⟩ := eioBindOk ok
  obtain ⟨now, c, tick, ok⟩ := eioBindOk ok
  obtain ⟨view, v, read, ok⟩ := eioBindOk ok
  split at ok
  · rename_i needed
    split at ok
    · rw [pure_run] at ok
      split at ok <;> cases ok
    · rcases (activate_result ok).2 with wrong | ⟨_, p, q, fresh, patch, next, yes⟩
      · contradiction
      exact ⟨demand, now, view, fresh, u, c, v, p, q, observed, tick, read,
        Bool.or_eq_true_iff.mp needed, patch, next, yes⟩
  · split at ok
    · rw [pure_run] at ok
      cases ok
    · dsimp only at ok
      split at ok
      · have := contract_result ok
        simp at this
      · rw [pure_run] at ok
        cases ok

/-- Running without a new activation requires the very executor already
admitted by the ledger. The provider read ends this turn. -/
public theorem running
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .running) t) :
    idle = none ∧ ∃ demand now view u c i,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view t ∧
      (worker.baseline = true ∨ demand.charged = true) ∧
      view.desired = true ∧ demand.admitted = some i ∧ view.serving = some i := by
  unfold reconcile at ok
  obtain ⟨demand, u, observed, ok⟩ := eioBindOk ok
  obtain ⟨now, c, tick, ok⟩ := eioBindOk ok
  obtain ⟨view, v, read, ok⟩ := eioBindOk ok
  split at ok
  · rename_i needed
    split at ok
    · rename_i keep
      rw [pure_run] at ok
      split at ok
      · rename_i ready
        cases ok
        simp only [ready, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at keep
        obtain ⟨i, served⟩ := Option.isSome_iff_exists.mp ready
        exact ⟨rfl, demand, now, view, u, c, i, observed, tick, read, Bool.or_eq_true_iff.mp needed,
          keep.1.2, keep.2.trans served, served⟩
      · cases ok
    · have := activate_result ok
      simp at this
  · split at ok
    · rw [pure_run] at ok
      cases ok
    · dsimp only at ok
      split at ok
      · have := contract_result ok
        simp at this
      · rw [pure_run] at ok
        cases ok

/-- The sample has an initial uncharged observation on this ledger followed
by the clock sample used for its start. The surrounding run supplies the
order of that observation before subsequent turns. -/
@[expose] public def Origin (ledger : Ledger) (clock : IO Nat) (idle : Idle) (s : Token) : Prop :=
  ∃ u c d, ledger.observe idle.claimant s = .ok d u ∧
    d.charged = false ∧ d.generation = idle.generation ∧ clock u = .ok idle.start c

variable {past : List Token}

private theorem sample_origin {demand : Demand} {now : Nat} {u c : Token}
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
    (clock : IO Nat) (worker : Worker) : List Token → Option Idle → Prop where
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
    unfold reconcile at ok
    obtain ⟨d, u, observed, ok⟩ := eioBindOk ok
    obtain ⟨now, c, tick, ok⟩ := eioBindOk ok
    obtain ⟨view, v, _, ok⟩ := eioBindOk ok
    split at ok
    · split at ok
      · rw [pure_run] at ok
        cases ok
      · cases (activate_result ok).1
    · rename_i free
      split at ok
      · rw [pure_run] at ok
        cases ok
      · dsimp only at ok
        split at ok
        · cases (contract_result ok).1
        · rw [pure_run] at ok
          cases ok
          simp at free
          exact (sample_origin ih observed free.2 tick).2.2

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
  obtain ⟨d, now, view, u, c, v, w, observed, tick, read, closed, patch, floor, free, elapsed⟩ :=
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
  obtain ⟨d, now, _, u, c, _, _, observed, tick, _, _, _, _, _, elapsed⟩ := contracted ok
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
    middle ⊆ settled := by
  have same := Finset.eq_of_subset_of_card_le grow
    ((Finset.card_le_card later).trans (closed.trans observed.symm).le)
  exact same ▸ idle.trans retained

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
    {u v r x : Token} {old : Idle} {e : IO.Error}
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
  unfold reconcile
  refine eioBindErrorMpr (.inr ⟨d, u, observe, ?_⟩)
  refine eioBindErrorMpr (.inr ⟨now, v, tick, ?_⟩)
  refine eioBindErrorMpr (.inr ⟨view, r, read, ?_⟩)
  simp only [optional, free, up, Bool.false_or, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, sample, key, count, first, monotone, true_and, expired]
  unfold contract
  refine eioBindErrorMpr (.inr ⟨true, x, closed, ?_⟩)
  exact eioBindErrorMpr (.inl lost)

end Hydra.Controller.WarmPool
