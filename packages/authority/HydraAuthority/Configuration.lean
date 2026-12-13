module

public import Init.Data.List.Perm

/-! Partial configuration edits. Observe only whether the complete batch
is defined and its resulting configuration when defined. -/

namespace Hydra.Configuration

/-- Check authority and validity in the state at this edit, including
any conditions on the proposed result. -/
public structure Edit (State : Type u) where
  /-- Authorization and validity checks at the point of the edit. -/
  allowed : State → Prop
  /-- State change applied when the check succeeds. -/
  write : State → State

variable {State : Type u}

/-- The partial effect of an edit. An undefined prefix stays undefined. -/
@[expose] public noncomputable def step (s : Option State) (e : Edit State) : Option State := by
  classical
  exact s.bind fun x => if e.allowed x then some (e.write x) else none

/-- Interpret edits in submission order. -/
@[expose] public noncomputable def apply (edits : List (Edit State)) (s : State) : Option State :=
  edits.foldl step (some s)

/-- The second batch sees exactly the first batch's result. -/
public theorem apply_append (xs ys : List (Edit State)) (s : State) :
    apply (xs ++ ys) s = (apply xs s).bind (apply ys) := by
  unfold apply
  rw [List.foldl_append]
  cases xs.foldl step (some s) with
  | some => rfl
  | none => induction ys with
    | nil => rfl
    | cons _ _ ih => exact ih

/-- Even when the writes commute, both orders must have the same domain. -/
public theorem swap_iff (a b : Edit State) (s : State)
    (writes : b.write (a.write s) = a.write (b.write s)) :
    apply [a, b] s = apply [b, a] s ↔
      (a.allowed s ∧ b.allowed (a.write s) ↔ b.allowed s ∧ a.allowed (b.write s)) := by
  by_cases ha : a.allowed s <;> by_cases hb : b.allowed s <;>
    by_cases hab : b.allowed (a.write s) <;> by_cases hba : a.allowed (b.write s) <;>
      simp [apply, step, ha, hb, hab, hba, writes]

/-- Reordering preserves the partial result when distinct edits commute
and each enabled edit preserves both truth values of the other's guard. -/
public theorem apply_perm {xs ys : List (Edit State)} (p : xs.Perm ys) (s : State)
    (writes : ∀ a ∈ xs, ∀ b ∈ xs, ∀ x, b.write (a.write x) = a.write (b.write x))
    (stable : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ x, a.allowed x →
      (b.allowed (a.write x) ↔ b.allowed x)) :
    apply xs s = apply ys s := by
  refine p.foldl_eq' ?_ (some s)
  intro a ha b hb input
  cases input with
  | none => rfl
  | some x =>
    by_cases eq : a = b
    · rw [eq]
    apply (swap_iff a b x (writes a ha b hb x)).mpr
    constructor
    · rintro ⟨aa, after⟩
      have bb := (stable a ha b hb eq x aa).mp after
      exact ⟨bb, (stable b hb a ha (Ne.symm eq) x bb).mpr aa⟩
    · rintro ⟨bb, after⟩
      have aa := (stable b hb a ha (Ne.symm eq) x bb).mp after
      exact ⟨aa, (stable a ha b hb eq x aa).mpr bb⟩

end Hydra.Configuration
