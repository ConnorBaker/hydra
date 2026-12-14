module

public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs

/-! Invocation identities are local to their allocator. A journal that
accepts only a numeric key can forget that qualifier exactly when the
allocators sharing its key space have disjoint ranges. The range assignment
belongs to the deployment of that journal. -/

namespace Hydra.Evaluation.InvocationNamespace

variable {Allocator Key : Type*}

/-- Forget an allocator after the key has been selected from its range. -/
public def key {ranges : Allocator → Set Key} (issued : Σ owner, ranges owner) : Key :=
  issued.2.val

/-- Two allocators sharing a journal can both acquire the same journal
key precisely when their ranges overlap. Pairwise disjoint ranges make
the qualified-to-journal map injective. -/
public theorem key_injective_iff (ranges : Allocator → Set Key) :
    Function.Injective (key (ranges := ranges)) ↔ (Set.univ : Set Allocator).PairwiseDisjoint ranges := by
  constructor
  · intro injective left _ right _ distinct
    refine Set.disjoint_left.mpr fun key inLeft inRight => distinct ?_
    have equal := injective (a₁ := ⟨left, ⟨key, inLeft⟩⟩) (a₂ := ⟨right, ⟨key, inRight⟩⟩) rfl
    exact congrArg Sigma.fst equal
  · intro separate
    rintro ⟨left, x⟩ ⟨right, y⟩ equal
    change x.val = y.val at equal
    have owners : left = right := separate.elim (Set.mem_univ _) (Set.mem_univ _) fun incompatible => by
      have alsoRight : x.val ∈ ranges right := equal.symm ▸ y.property
      exact Set.disjoint_left.mp incompatible x.property alsoRight
    subst right
    exact congrArg (Sigma.mk left) (Subtype.ext equal)

private def intervalOffset (start width : Nat) : Fin width ↪ Set.Ico start (start + width) where
  toFun offset :=
    ⟨start + offset.val, Nat.le_add_right start offset.val, Nat.add_lt_add_left offset.isLt start⟩
  inj' := fun _ _ equal => Fin.ext (Nat.add_left_cancel (congrArg Subtype.val equal))

/-- Encode each allocator's local ordinal by its offset in an assigned
interval of the shared journal's bounded numeric key space. -/
public def disjointIntervals {limit : Nat} (start width : Allocator → Nat)
    (fits : ∀ owner, start owner + width owner ≤ limit)
    (separate : (Set.univ : Set Allocator).PairwiseDisjoint fun owner => Set.Ico (start owner) (start owner + width owner)) :
    (Σ owner, Fin (width owner)) ↪ Fin limit :=
  let points : (Σ owner, Fin (width owner)) ↪ (Σ owner, Set.Ico (start owner) (start owner + width owner)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl Allocator) fun owner => intervalOffset (start owner) (width owner)
  ⟨fun issued => ⟨key (points issued), (points issued).2.property.2.trans_le (fits issued.1)⟩,
    fun {_ _} equal => points.injective ((key_injective_iff _).mpr separate (congrArg Fin.val equal))⟩

/-- Numeric comparisons used for one allocator's pagination preserve the
order of its local ordinals. -/
public theorem disjointIntervals_strictMono {limit : Nat} (start width : Allocator → Nat)
    (fits : ∀ owner, start owner + width owner ≤ limit)
    (separate : (Set.univ : Set Allocator).PairwiseDisjoint fun owner => Set.Ico (start owner) (start owner + width owner))
    (owner : Allocator) : StrictMono fun offset : Fin (width owner) =>
      disjointIntervals start width fits separate ⟨owner, offset⟩ :=
  fun _ _ less => Nat.add_lt_add_left less (start owner)

end Hydra.Evaluation.InvocationNamespace
