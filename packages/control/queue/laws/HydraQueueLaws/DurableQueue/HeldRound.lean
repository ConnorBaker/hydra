module

public import HydraQueue.DurableQueue.HeldRound
public import HydraAuthority.GrantProposal
public import HydraCompletionApi.Reserved
public import HydraQueue.DurableQueue.Cursor
public import HydraFoundationProof.WP
import all HydraQueue.DurableQueue.HeldRound

namespace Hydra.Controller.DurableQueue.HeldRound

open Hydra.Completion
open Hydra.WP Std.WP

variable {role : Role} {pin : LedgerLineage}

section
set_option experimental.vcgen true

/-- Once all visits have joined on a page with a marker, verification
precedes the revision comparison. Either error propagates. Both a winning
and a losing reply precede any one-shot error for unavailable visits. -/
public theorem run_joined (source : Source role pin) (visit : Grant role pin → IO Unit)
    (verify : IO Unit) (once : Bool) {s cursor u rows token v failed w}
    (seen : source.observe s = .ok cursor u)
    (page : source.read cursor.after u = .ok (rows, some token) v)
    (joined : consider visit rows v = .ok failed w) :
    let result := run source visit verify once s
    match verify w with
    | .error cause t => result = .error cause t
    | .ok () x =>
      match cursor.advance token x with
      | .error cause t => result = .error cause t
      | .ok _ t =>
        if failed && once then ∃ cause, result = .error cause t else result = .ok () t := by
  dsimp only
  cases hv : verify w with
  | error cause t =>
    dsimp only; apply Triple.error_of; unfold run WindowCursor.withPage; vcgen <;> grind
  | ok u x =>
    cases u; dsimp only
    cases ha : cursor.advance token x with
    | error cause t =>
      dsimp only; apply Triple.error_of; unfold run WindowCursor.withPage; vcgen <;> grind
    | ok _ t =>
      dsimp only
      by_cases hfail : (failed && once) = true
      · simp only [hfail, ↓reduceIte]
        apply Triple.exists_error_of; unfold run WindowCursor.withPage; vcgen <;> grind
      · simp only [hfail, Bool.false_eq_true, ↓reduceIte]
        apply Triple.ok_of; unfold run WindowCursor.withPage; vcgen <;> grind

/-- The actual consideration used the page at this cursor observation.
Even a lost cursor comparison requires a successful post-visit check. -/
public theorem run_ok (source : Source role pin) (visit : Grant role pin → IO Unit)
    (verify : IO Unit) (once : Bool) {s t}
    (ok : run source visit verify once s = .ok () t) :
    ∃ cursor u rows marker v failed w x,
      source.observe s = .ok cursor u ∧
      source.read cursor.after u = .ok (rows, marker) v ∧
      consider visit rows v = .ok failed w ∧ verify w = .ok () x ∧ (failed && once) = false ∧
      (match marker with
       | none => x = t
       | some token => ∃ won, cursor.advance token x = .ok won t) := by
  apply Triple.of_ok ok
  unfold run WindowCursor.withPage
  vcgen <;> try (exfalso; grind)
  · subst_vars
    refine ⟨_, _, _, some _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
      by grind, _, by assumption⟩
  · subst_vars
    cases Option.eq_none_iff_forall_ne_some.mpr (by assumption)
    exact ⟨_, _, _, none, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
      by grind, rfl⟩

end

end Hydra.Controller.DurableQueue.HeldRound
