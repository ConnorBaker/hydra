module

public import Mathlib.Data.Set.Function

/-! A label may identify a retained value across observations. An
authority name generally identifies only the route to that value.
Separation is required on the possible origins of this read. -/

namespace Hydra.Evaluator.ReportRanges.Origin

variable {Piece Value Label : Type}

/-- Each labelled observation was actually obtained from a possible
origin with the advertised identity. A piece can be unlabelled before
publication of a terminal result. -/
public def Faithful (pieces : List Piece) (label : Piece → Option Label)
    (possible : Set Value) (identity : Value → Label)
    (taken : Piece → Value → Prop) : Prop :=
  ∀ p ∈ pieces, ∀ tag, label p = some tag →
    ∃ value, value ∈ possible ∧ identity value = tag ∧ taken p value

/-- The first label binds every following piece, provided it persists
and the origin relation and identity are truthful on this read. -/
public theorem together {first : Piece} {rest : List Piece} {tag : Label}
    {label : Piece → Option Label} {possible : Set Value}
    {identity : Value → Label} {taken : Piece → Value → Prop}
    (faithful : Faithful (first :: rest) label possible identity taken)
    (separate : Set.InjOn identity possible)
    (initial : label first = some tag)
    (kept : ∀ p ∈ rest, label p = some tag) :
    ∃ value, value ∈ possible ∧ identity value = tag ∧ ∀ p ∈ first :: rest, taken p value := by
  obtain ⟨v, member, same, start⟩ := faithful first (by simp) _ initial
  refine ⟨v, member, same, ?_⟩
  intro p h
  rcases List.mem_cons.mp h with rfl | later
  · exact start
  obtain ⟨w, other, eq, observed⟩ := faithful p h _ (kept p later)
  exact separate other member (eq.trans same.symm) ▸ observed

/-- Two different origins can each truthfully supply their piece and
advertise the same label when that label fails to distinguish them. -/
public theorem shared_label :
    Faithful [false, true] (fun _ => some ()) Set.univ (fun _ : Bool => ()) Eq ∧
      ¬ ∃ value, ∀ p ∈ [false, true], p = value := by
  refine ⟨fun p _ _ _ => ⟨p, Set.mem_univ _, rfl, rfl⟩, ?_⟩
  rintro ⟨value, same⟩
  exact Bool.false_ne_true ((same false (by simp)).trans (same true (by simp)).symm)

end Hydra.Evaluator.ReportRanges.Origin
