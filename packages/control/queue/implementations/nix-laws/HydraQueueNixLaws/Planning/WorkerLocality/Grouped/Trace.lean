module

public import HydraQueueNix.Planning.WorkerLocality.Grouped
public import HydraQueueNixLaws.Planning.WorkerLocality.Trace
import all HydraQueueNix.Planning.WorkerLocality
import all HydraQueueNix.Planning.WorkerLocality.Grouped
import all HydraQueueNixLaws.Planning.WorkerLocality.Trace
import HydraFoundationProof.WP

/-! Acceptance requires a strict grouped improvement inside the same
budget as the additive solve. -/

namespace Hydra.Controller.Planning.WorkerLocality.Grouped

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Scheduler.Locality.Grouped (improves)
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

private theorem tryCatch_ok {ε α : Type} {x : EIO ε α} {f : ε → EIO ε α} {a : α} {s t : Token} :
    (tryCatch x f) s = .ok a t ↔
      x s = .ok a t ∨ ∃ e u, x s = .error e u ∧ f e u = .ok a t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen <;> grind
  · rintro (hx | ⟨e, u, hx, hf⟩)
    · apply Triple.ok_of; vcgen <;> grind
    · apply Triple.ok_of; vcgen <;> grind

end

variable {offers : Capture} {policy : Policy} {incumbent : Snapshot.Plan}
  {clock : IO Nat} {group : ObserveGroup} {s t : Token}
  {advice : PhaseAdvice.Advice offers.snapshot incumbent}

private theorem checked {authority : LedgerLineage} {batch : Array (Target offers policy)}
    {estimate : Locality.Estimate} {after deadline : Nat}
    {proposal : PhaseAdvice.Advice offers.snapshot incumbent}
    (ok : decideChange clock group authority batch estimate after deadline proposal s = .ok advice t)
    (changed : advice.result.1 ≠ incumbent) :
    advice = proposal ∧
    ∃ last changes a b final,
      costs clock group deadline after batch estimate incumbent advice.result.1 s =
        .ok (some (last, changes)) a ∧ improves changes = true ∧
      authority.verify a = .ok () b ∧ clock b = .ok final t ∧
      after ≤ last ∧ last ≤ final ∧ final < deadline := by
  unfold decideChange at ok
  dsimp only at ok
  split at ok
  case isFalse =>
    rename_i same
    rw [pure_apply] at ok
    cases ok
    rw [advice.changed_iff.mpr changed] at same
    exact False.elim (same rfl)
  obtain ⟨response, a, priced, rest⟩ := bind_ok.mp ok
  cases response with
  | none => dsimp only at rest; rw [pure_apply] at rest; cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  | some result =>
    obtain ⟨last, changes⟩ := result
    dsimp only at rest
    split at rest
    case isFalse => rw [pure_apply] at rest; cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    obtain ⟨_, b, verify, rest⟩ := bind_ok.mp rest
    obtain ⟨final, _, timed, done⟩ := bind_ok.mp rest
    split at done
    case isFalse => rw [pure_apply] at done; cases done; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    rename_i bounds
    rw [pure_apply] at done
    cases done
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    exact ⟨rfl, last, changes, a, b, final, priced, by assumption, verify, timed,
      bounds.1.1, bounds.1.2, bounds.2⟩

/-- A move requires the actual additive comparison and a strict decrease
in the checked joint readings for those two plans. Recheck lineage and
the original exclusive deadline after pricing the changed groups. -/
public theorem refine_changed {config : Config} {observe : Observe}
    {lineage : Option LedgerLineage} {pool : String}
    {planner : Snapshot → IO (Except String Snapshot.Plan)}
    (ok : refine clock config policy observe group lineage pool planner offers incumbent s =
      .ok advice t)
    (valid : offers.snapshot.validate incumbent = .ok ())
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority u start a b batch estimate cut c after last changes x y final,
      let deadline := start + config.timeoutMs
      lineage = some authority ∧
      Compared clock config policy observe authority planner offers incumbent advice.result.1 s u ∧
      clock s = .ok start a ∧ authority.verify a = .ok () b ∧
      probe clock observe deadline start (offers := offers) (policy := policy) batch b =
        .ok (some (cut, estimate)) c ∧
      Improvement offers policy observe deadline estimate incumbent advice.result.1 ∧
      costs clock group deadline after batch.toArray estimate incumbent advice.result.1 u =
        .ok (some (last, changes)) x ∧ improves changes = true ∧
      authority.verify x = .ok () y ∧ clock y = .ok final t ∧
      start ≤ after ∧ after ≤ last ∧ last ≤ final ∧ final < deadline := by
  unfold refine attempt at ok
  split at ok
  · rw [pure_apply] at ok
    cases ok
    exact False.elim (changed (by simp [PhaseAdvice.Advice.result]))
  split at ok
  case isFalse => rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  split at ok
  case isTrue => rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  cases lineage with
  | none => dsimp only at ok; rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  | some authority =>
    dsimp only at ok
    split at ok
    case isFalse =>
      rcases tryCatch_ok.mp ok with h | ⟨_, _, _, h⟩ <;>
        rw [pure_apply] at h <;> cases h <;>
        exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    rcases tryCatch_ok.mp ok with h | ⟨e, u, _, h⟩
    · obtain ⟨u, trace, start, batch, estimate, after, a, first, early, _, _,
        ⟨b, c, cut, verify, probed⟩, improvement, done⟩ :=
        compared h (fun _ _ _ _ _ _ h => (checked h changed).1) valid changed
      obtain ⟨_, last, changes, x, y, final, priced, strict, again, timed, bounds⟩ :=
        checked done changed
      exact ⟨authority, u, start, a, b, batch.toList, estimate, cut, c, after, last,
        changes, x, y, final, rfl, trace, first, verify, probed, improvement,
        by simpa using priced, strict, again, timed, early, bounds⟩
    · rw [pure_apply] at h
      cases h
      exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)

end Hydra.Controller.Planning.WorkerLocality.Grouped
