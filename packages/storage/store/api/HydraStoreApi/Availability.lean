module

public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relation
public import Mathlib.Order.Closure
public import Mathlib.Order.GaloisConnection.Basic
import Std.Data.TreeSet

/-! Closure usability in one interpreted store observation. The reference
relation is supplied by a complete interpretation of object identities and
their references. The available set is supplied for the chosen store and time.
-/

namespace Hydra.Availability

variable {Artifact : Type*}

private def reaches (refersTo : Artifact → Artifact → Prop) : SetRel Artifact Artifact :=
  {pair | Relation.ReflTransGen refersTo pair.1 pair.2}

/-- All objects reachable from a requested root, including the roots. -/
public def referenceClosure (refersTo : Artifact → Artifact → Prop) (roots : Set Artifact) :
    Set Artifact :=
  (reaches refersTo).image roots

public theorem mem_referenceClosure (refersTo : Artifact → Artifact → Prop) (roots : Set Artifact)
    (artifact : Artifact) :
    artifact ∈ referenceClosure refersTo roots ↔
      ∃ root ∈ roots, Relation.ReflTransGen refersTo root artifact :=
  SetRel.mem_image

/-- The store observation contains all objects needed by all requested roots. -/
public def usable (refersTo : Artifact → Artifact → Prop) (available roots : Set Artifact) : Prop :=
  referenceClosure refersTo roots ⊆ available

public theorem usable_iff (refersTo : Artifact → Artifact → Prop) (available roots : Set Artifact) :
    usable refersTo available roots ↔ referenceClosure refersTo roots ⊆ available :=
  Iff.rfl

/-- The roots whose references are all present in the same store observation. -/
public def usableRoots (refersTo : Artifact → Artifact → Prop) (available : Set Artifact) :
    Set Artifact :=
  (reaches refersTo).core available

/-- `usableRoots` is the largest family of roots with all its references present. -/
public theorem usable_iff_subset_usableRoots (refersTo : Artifact → Artifact → Prop)
    (available roots : Set Artifact) :
    usable refersTo available roots ↔ roots ⊆ usableRoots refersTo available :=
  SetRel.image_subset_iff

/-- `referenceClosure` is left adjoint to `usableRoots`. -/
public theorem galoisConnection_referenceClosure_usableRoots
    (refersTo : Artifact → Artifact → Prop) :
    GaloisConnection (referenceClosure refersTo) (usableRoots refersTo) :=
  fun roots available => usable_iff_subset_usableRoots refersTo available roots

/-- A closure certificate covers the roots, lies within one store observation,
and contains every immediate reference of each artifact it certifies. -/
public theorem usable_iff_exists_closed_subset (refersTo : Artifact → Artifact → Prop)
    (available roots : Set Artifact) :
    usable refersTo available roots ↔
      ∃ certificate : Set Artifact, roots ⊆ certificate ∧ certificate ⊆ available ∧
        ∀ ⦃parent child⦄, parent ∈ certificate → refersTo parent child → child ∈ certificate := by
  rw [usable_iff]
  constructor
  · intro present
    refine ⟨referenceClosure refersTo roots, ?_, present, ?_⟩
    · intro root included
      exact (mem_referenceClosure refersTo roots root).mpr ⟨root, included, .refl⟩
    · intro parent child certified reference
      obtain ⟨root, included, reachesParent⟩ :=
        (mem_referenceClosure refersTo roots parent).mp certified
      exact (mem_referenceClosure refersTo roots child).mpr
        ⟨root, included, reachesParent.tail reference⟩
  · rintro ⟨certificate, coversRoots, certifiedPresent, closed⟩ artifact included
    obtain ⟨root, rootIncluded, reachable⟩ :=
      (mem_referenceClosure refersTo roots artifact).mp included
    apply certifiedPresent
    clear included
    induction reachable with
    | refl => exact coversRoots rootIncluded
    | tail _ reference ih => exact closed ih reference

/-- The Mathlib `ClosureOperator` induced by `referenceClosure refersTo` via
`ClosureOperator.ofPred`, with closed sets equal to `refersTo`-closed sets. -/
@[expose] public def referenceClosureOp (refersTo : Artifact → Artifact → Prop) :
    ClosureOperator (Set Artifact) :=
  ClosureOperator.ofPred (referenceClosure refersTo)
    (fun S => ∀ ⦃parent child⦄, parent ∈ S → refersTo parent child → child ∈ S)
    (fun _ x hx => (mem_referenceClosure ..).mpr ⟨x, hx, .refl⟩)
    (fun _ _ _ hx step => let ⟨r, hr, path⟩ := (mem_referenceClosure ..).mp hx
      (mem_referenceClosure ..).mpr ⟨r, hr, path.tail step⟩)
    (fun _ _ sub closed => (usable_iff ..).mp ((usable_iff_exists_closed_subset ..).mpr ⟨_, sub, Set.Subset.rfl, closed⟩))

@[simp] public theorem referenceClosureOp_apply (refersTo : Artifact → Artifact → Prop) (roots : Set Artifact) :
    referenceClosureOp refersTo roots = referenceClosure refersTo roots := rfl

section FiniteReachability

variable {α : Type*} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [BEq α] [LawfulBEq α]

/-- Expand a finite graph from `seen` for at most `n` rounds along `edges`,
stopping early when a round adds no new vertices. -/
public def expandReachable (edges : α → List α) : Nat → List α → List α
  | 0, seen => seen
  | n + 1, seen =>
    let more := (Std.TreeSet.ofList (seen ++ seen.flatMap edges)).toList
    if more == seen then seen else expandReachable edges n more

/-- Every vertex produced by `expandReachable` stays inside `referenceClosure`
whenever the initial frontier does. -/
public theorem expandReachable_subset_referenceClosure (edges : α → List α) (roots : Set α)
    (n : Nat) (seen : List α)
    (inside : ∀ x ∈ seen, x ∈ referenceClosure (fun x y => y ∈ edges x) roots) :
    ∀ x ∈ expandReachable edges n seen,
      x ∈ referenceClosure (fun x y => y ∈ edges x) roots := by
  induction n generalizing seen with
  | zero => exact inside
  | succ n ih =>
    rw [expandReachable]
    dsimp only
    split
    · exact inside
    apply ih
    intro x member
    simp only [Std.TreeSet.mem_toList, Std.TreeSet.mem_ofList, List.contains_iff_mem,
      List.mem_append, List.mem_flatMap] at member
    rcases member with old | ⟨y, prior, edge⟩
    · exact inside x old
    · obtain ⟨r, hr, path⟩ := (mem_referenceClosure ..).mp (inside y prior)
      exact (mem_referenceClosure ..).mpr ⟨r, hr, path.tail edge⟩

/-- Check that `nodes` contains `root`, every node satisfies `valid`, every node
is reached from `root` within `nodes.length` expansion rounds of `edges`, and
`nodes` is closed under `edges`. -/
public def checkClosedReachable [DecidableEq α] (edges : α → List α) (valid : α → Bool)
    (root : α) (nodes : List α) : Bool :=
  let reached := expandReachable edges nodes.length [root]
  decide (root ∈ nodes ∧ ∀ x ∈ nodes,
    x ∈ reached ∧ valid x = true ∧ ∀ y ∈ edges x, y ∈ nodes)

/-- An accepted `checkClosedReachable` answer equals the exact
`referenceClosure` of `{root}` under `edges`. -/
public theorem checkClosedReachable_eq_referenceClosure [DecidableEq α] (edges : α → List α)
    (valid : α → Bool)
    (root : α) (nodes : List α)
    (ok : checkClosedReachable edges valid root nodes = true) :
    {x | x ∈ nodes} = referenceClosure (fun x y => y ∈ edges x) {root} := by
  unfold checkClosedReachable at ok
  obtain ⟨first, all⟩ := of_decide_eq_true ok
  apply Set.Subset.antisymm
  · intro x hx
    have inside := expandReachable_subset_referenceClosure edges {root} nodes.length [root]
      (by simp [mem_referenceClosure, Relation.ReflTransGen.refl])
    exact inside x (all x hx).1
  · apply (usable_iff ..).mp
    apply (usable_iff_exists_closed_subset ..).mpr
    exact ⟨_, Set.singleton_subset_iff.mpr first, Set.Subset.rfl,
      fun x y hx hy => (all x hx).2.2 y hy⟩

end FiniteReachability

end Hydra.Availability
