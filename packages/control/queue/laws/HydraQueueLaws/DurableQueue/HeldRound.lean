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

private theorem discard_bool (x : IO Bool) : discard x = (x >>= fun _ => pure ()) := rfl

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
  unfold run WindowCursor.withPage
  simp only [EIO.bind_eq, seen, page, joined, discard_bool]
  cases verify w with
  | error => rfl
  | ok _ x =>
    dsimp only
    cases cursor.advance token x with
    | error => rfl
    | ok won t =>
      dsimp only
      rw [EIO.pure_eq]
      dsimp only
      by_cases bad : (failed && once) = true
      · simp only [bad, ↓reduceIte]
        exact ⟨_, EIO.throw_eq _ _⟩
      · simp only [bad, Bool.false_eq_true, ↓reduceIte]
        exact EIO.pure_eq () t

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
  unfold run WindowCursor.withPage at ok
  obtain ⟨cursor, u, ho, ok⟩ := EIO.bind_ok ok
  obtain ⟨⟨rows, marker⟩, v, hr, ok⟩ := EIO.bind_ok ok
  obtain ⟨failed, w, hc, ok⟩ := EIO.bind_ok ok
  obtain ⟨⟨⟩, x, hv, ok⟩ := EIO.bind_ok ok
  by_cases bad : (failed && once) = true
  · simp only [ite_eq_left bad] at ok
    cases marker with
    | none => dsimp only at ok; rw [EIO.throw_eq] at ok; contradiction
    | some token =>
      obtain ⟨_, _, _, ht⟩ := EIO.bind_ok ok
      rw [EIO.throw_eq] at ht
      contradiction
  refine ⟨cursor, u, rows, marker, v, failed, w, x, ho, hr, hc, hv, Bool.eq_false_iff.mpr bad, ?_⟩
  simp only [ite_eq_right bad] at ok
  cases marker with
  | none => dsimp only at ok; rw [EIO.pure_eq] at ok; cases ok; rfl
  | some token =>
    obtain ⟨_, _, ha, ht⟩ := EIO.bind_ok ok
    rw [EIO.pure_eq] at ht
    cases ht
    obtain ⟨won, h⟩ := EIO.discard_ok ha
    exact ⟨won, h⟩

end Hydra.Controller.DurableQueue.HeldRound
