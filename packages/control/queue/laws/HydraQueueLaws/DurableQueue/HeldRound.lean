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

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem throw_apply {ε α : Type} (e : ε) (s : World) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

private theorem io_bind_apply {α β : Type} (x : IO α) (f : α → IO β) (s : World) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  cases hx : x s with
  | ok a u => exact EIO.bind_of_ok _ hx
  | error e u => exact EIO.bind_of_error _ hx

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem discard_ok {α : Type} {x : IO α} {s t : World} :
    (discard x) s = .ok () t ↔ ∃ a, x s = .ok a t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, hx⟩
    apply Triple.ok_of
    vcgen <;> grind

end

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
  simp only [io_bind_apply, seen, page, joined, discard_bool]
  cases verify w with
  | error => rfl
  | ok _ x =>
    dsimp only
    cases cursor.advance token x with
    | error => rfl
    | ok won t =>
      dsimp only
      rw [pure_apply]
      dsimp only
      by_cases bad : (failed && once) = true
      · simp only [bad, ↓reduceIte]
        exact ⟨_, throw_apply _ _⟩
      · simp only [bad, Bool.false_eq_true, ↓reduceIte]
        exact pure_apply () t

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
  obtain ⟨cursor, u, ho, ok⟩ := bind_ok.mp ok
  obtain ⟨⟨rows, marker⟩, v, hr, ok⟩ := bind_ok.mp ok
  obtain ⟨failed, w, hc, ok⟩ := bind_ok.mp ok
  obtain ⟨⟨⟩, x, hv, ok⟩ := bind_ok.mp ok
  by_cases bad : (failed && once) = true
  · simp only [ite_eq_left bad] at ok
    cases marker with
    | none => dsimp only at ok; rw [throw_apply] at ok; contradiction
    | some token =>
      obtain ⟨_, _, _, ht⟩ := bind_ok.mp ok
      rw [throw_apply] at ht
      contradiction
  refine ⟨cursor, u, rows, marker, v, failed, w, x, ho, hr, hc, hv, Bool.eq_false_iff.mpr bad, ?_⟩
  simp only [ite_eq_right bad] at ok
  cases marker with
  | none => dsimp only at ok; rw [pure_apply] at ok; cases ok; rfl
  | some token =>
    obtain ⟨_, _, ha, ht⟩ := bind_ok.mp ok
    rw [pure_apply] at ht
    cases ht
    obtain ⟨won, h⟩ := discard_ok.mp ha
    exact ⟨won, h⟩

end Hydra.Controller.DurableQueue.HeldRound
