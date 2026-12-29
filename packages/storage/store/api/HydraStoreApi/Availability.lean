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

/-- The Mathlib `ClosureOperator` induced by `referenceClosure refersTo` via
`ClosureOperator.ofPred`, with closed sets equal to `refersTo`-closed sets. -/
@[expose] public def referenceClosureOp (refersTo : Artifact → Artifact → Prop) :
    ClosureOperator (Set Artifact) :=
  ClosureOperator.ofPred (referenceClosure refersTo)
    (fun S => ∀ ⦃parent child⦄, parent ∈ S → refersTo parent child → child ∈ S)
    (fun _ x hx => (mem_referenceClosure ..).mpr ⟨x, hx, .refl⟩)
    (fun _ _ _ hx step => let ⟨r, hr, path⟩ := (mem_referenceClosure ..).mp hx
      (mem_referenceClosure ..).mpr ⟨r, hr, path.tail step⟩)
    (by
      intro _ _ sub closed artifact included
      obtain ⟨_, starts, path⟩ := (mem_referenceClosure ..).mp included
      clear included
      induction path with
      | refl => exact sub starts
      | tail _ reference ih => exact closed ih reference)

@[simp] public theorem referenceClosureOp_apply (refersTo : Artifact → Artifact → Prop) (roots : Set Artifact) :
    referenceClosureOp refersTo roots = referenceClosure refersTo roots := rfl

/-- A closure certificate covers the roots, lies within one store observation,
and contains every immediate reference of each artifact it certifies. -/
public theorem usable_iff_exists_closed_subset (refersTo : Artifact → Artifact → Prop)
    (available roots : Set Artifact) :
    usable refersTo available roots ↔
      ∃ certificate : Set Artifact, roots ⊆ certificate ∧ certificate ⊆ available ∧
        ∀ ⦃parent child⦄, parent ∈ certificate → refersTo parent child → child ∈ certificate := by
  let c := referenceClosureOp refersTo
  exact ⟨fun h => ⟨_, c.le_closure roots, h, c.isClosed_closure roots⟩,
    fun ⟨_, start, inside, closed⟩ =>
      (ClosureOperator.closure_min (c := c) start closed).trans inside⟩

section FiniteReachability

open Std (TreeSet)

variable {α : Type*} [Ord α]

/- Discovery on enqueue, inspired by Jörg Thalheim's traversal in Rio Build
(Bernardo Meurer, Jörg Thalheim and Rio contributors), lovesegfault/rio-build
59e832144, rio-store/src/grpc/put_path_chunked/validate.rs:483–531.

`incoming` holds the unscanned suffix of one row. Drain `todo` before
expanding the next layer `fresh`. Only a first discovery joins `fresh`;
repeated edges never queue more work. Stop at the requested depth or an
empty layer. Reject an inadmissible vertex before expanding it. -/
private def walk (edges : α → List α) (allow : α → Bool) (rounds : Nat) (seen : TreeSet α)
    (todo fresh incoming : List α) : Option (TreeSet α) :=
  match incoming, todo with
  | [], [] =>
    match fresh, rounds with
    | [], _ | _ :: _, 0 => some seen
    | _ :: _, n + 1 => walk edges allow n seen fresh [] []
  | [], x :: xs => walk edges allow rounds seen xs fresh (edges x)
  | y :: ys, todo =>
    let next := seen.containsThenInsert y
    if next.1 then walk edges allow rounds next.2 todo fresh ys
    else if allow y then walk edges allow rounds next.2 todo (y :: fresh) ys
    else none
termination_by (rounds, todo.length, incoming.length)

/-- Keep the original list at depth zero. Positive rounds expand by one layer
of `edges` each; the result is canonical even if the seeds repeat. -/
public def expandReachable [Std.TransOrd α] [Std.LawfulEqOrd α]
    (edges : α → List α) (n : Nat) (seen : List α) : List α :=
  if n = 0 then seen else ((walk edges (fun _ => true) n ∅ [] [] seen).getD ∅).toList

/-- Accept just the exact reference closure of `root`, with every node valid.
Input order and duplicates are immaterial. Every allowed discovery is in
`domain`, so its size bounds the number of nonempty layers. -/
public def checkClosedReachable [Std.TransOrd α] [Std.LawfulEqOrd α]
    (edges : α → List α) (valid : α → Bool) (root : α) (nodes : List α) : Bool :=
  let domain := TreeSet.ofList nodes
  let reached := walk edges (fun x => domain.contains x && valid x) domain.size ∅ [] [] [root]
  reached.any (fun s => s.size == domain.size)

variable [Std.TransOrd α]

/-- Once every discovered vertex is in the domain, comparing sizes suffices. -/
private theorem size_eq_iff {domain seen : TreeSet α} (sub : ∀ x ∈ seen, x ∈ domain) :
    (seen.size == domain.size) = true ↔ {x | x ∈ domain} = {x | x ∈ seen} := by
  have sizes := TreeSet.size_diff_add_size_inter_eq_size_left (t₁ := domain) (t₂ := seen)
  rw [TreeSet.size_inter_eq_size_right sub] at sizes
  rw [beq_iff_eq, Set.Subset.antisymm_iff]
  have le : {x | x ∈ seen} ⊆ {x | x ∈ domain} := fun x => sub x
  rw [and_iff_left le]
  have empty := TreeSet.isEmpty_diff_iff (t₁ := domain) (t₂ := seen)
  rw [TreeSet.isEmpty_eq_size_eq_zero, beq_iff_eq] at empty
  exact (show seen.size = domain.size ↔ (domain \ seen).size = 0 by omega).trans empty

variable [Std.LawfulEqOrd α]

/- The discovered and pending vertices are reachable; together they contain
all roots and all children of discovered vertices. Thus when nothing is
pending, minimality of the closure gives equality. Each nonempty next
layer pays for one round; `budget` rules out premature exhaustion. -/
private theorem walk_spec (edges : α → List α) (allow : α → Bool) (roots : Set α)
    (domain : TreeSet α) (rounds : Nat) (seen : TreeSet α) (todo fresh incoming : List α)
    (budget : domain.size + fresh.length ≤ rounds + seen.size)
    (inside : ∀ x, x ∈ seen ∨ x ∈ incoming ++ (todo ++ fresh).flatMap edges →
      x ∈ referenceClosure (fun x y => y ∈ edges x) roots)
    (start : ∀ x ∈ roots, x ∈ seen ∨ x ∈ incoming ++ (todo ++ fresh).flatMap edges)
    (sent : ∀ x ∈ seen, ∀ y ∈ edges x, y ∈ seen ∨ y ∈ incoming ++ (todo ++ fresh).flatMap edges)
    (good : ∀ x ∈ seen, allow x = true) :
    let result := walk edges allow rounds seen todo fresh incoming
    let reach := referenceClosure (fun x y => y ∈ edges x) roots
    (∀ x ∈ result.getD ∅, x ∈ reach) ∧
      ((∀ x, allow x = true → x ∈ domain) →
        (result.any (fun s => s.size == domain.size) = true ↔
          {x | x ∈ domain} = reach ∧ ∀ x ∈ domain, allow x = true)) := by
  let c := referenceClosureOp (fun x y => y ∈ edges x)
  induction rounds, seen, todo, fresh, incoming using walk.induct edges allow with
  | case1 _ seen =>
    rw [walk]
    simp only [List.flatMap_nil, List.append_nil, List.not_mem_nil, or_false] at inside start sent
    have exactSet : {x | x ∈ seen} = referenceClosure (fun x y => y ∈ edges x) roots :=
      Set.Subset.antisymm (fun _ hx => inside _ hx)
        (ClosureOperator.closure_min (c := c) start (fun x y hx => sent x hx y))
    refine ⟨inside, fun within => ?_⟩
    change (seen.size == domain.size) = true ↔ _
    rw [size_eq_iff (fun x hx => within x (good x hx)), ← exactSet]
    exact ⟨fun eq => ⟨eq, fun x hx => good x ((Set.ext_iff.mp eq x).mp hx)⟩, And.left⟩
  | case2 seen _ _ =>
    rw [walk]
    refine ⟨fun x hx => inside x (.inl hx), fun within => ?_⟩
    have subset : ∀ x ∈ seen, x ∈ domain := fun x hx => within x (good x hx)
    have le := (TreeSet.size_inter_eq_size_left subset).symm.le.trans
      TreeSet.size_inter_le_size_right
    simp only [List.length_cons] at budget
    omega
  | case3 _ _ _ _ ih =>
    rw [walk]
    simp only [List.nil_append, List.append_nil] at inside start sent ih
    refine ih ?_ inside start sent good
    simp only [List.length_cons, List.length_nil] at budget ⊢
    omega
  | case4 _ _ _ _ _ ih =>
    rw [walk]
    simp only [List.cons_append, List.flatMap_cons, List.nil_append] at inside start sent
    exact ih budget inside start sent good
  | case5 _ _ _ _ _ _ next old ih =>
    rw [walk, ite_eq_left old]
    simp only [next, TreeSet.containsThenInsert_snd, TreeSet.containsThenInsert_fst,
      TreeSet.size_insert, TreeSet.mem_insert, TreeSet.contains_iff_mem,
      Std.LawfulEqOrd.compare_eq_iff_eq] at old ih ⊢
    rw [ite_eq_left old] at ih
    apply ih budget
    all_goals
      simp only [List.mem_append, List.mem_cons] at inside start sent ⊢
      grind only
  | case6 _ _ _ y _ _ next new pass ih =>
    rw [walk, ite_eq_right new, ite_eq_left pass]
    simp only [next, TreeSet.containsThenInsert_snd, TreeSet.containsThenInsert_fst,
      TreeSet.contains_iff_mem] at new ih ⊢
    have reaches := inside y (.inr (List.mem_cons_self ..))
    have step : ∀ z ∈ edges y, z ∈ referenceClosure (fun x y => y ∈ edges x) roots :=
      fun _ hz => c.isClosed_closure roots reaches hz
    apply ih
    · rw [List.length_cons, TreeSet.size_insert, ite_eq_right (mt TreeSet.contains_iff_mem.mp new)]
      omega
    all_goals
      simp only [TreeSet.mem_insert, Std.LawfulEqOrd.compare_eq_iff_eq, List.flatMap_cons,
        List.flatMap_append, List.mem_append, List.mem_cons] at inside start sent ⊢
      grind only
  | case7 _ _ _ y _ _ _ new blocked =>
    rw [walk, ite_eq_right new, ite_eq_right blocked]
    refine ⟨fun _ hx => (TreeSet.not_mem_emptyc hx).elim, fun _ => ⟨Bool.false_ne_true.elim, ?_⟩⟩
    rintro ⟨eq, valid⟩
    have reachable := inside y (.inr (List.mem_cons_self ..))
    exact (blocked (valid y ((Set.ext_iff.mp eq y).mpr reachable))).elim

private theorem walk_from (edges : α → List α) (allow : α → Bool) (domain : TreeSet α)
    (rounds : Nat) (roots : List α) (budget : domain.size ≤ rounds) :
    let result := walk edges allow rounds ∅ [] [] roots
    let reach := referenceClosure (fun x y => y ∈ edges x) {x | x ∈ roots}
    (∀ x ∈ result.getD ∅, x ∈ reach) ∧
      ((∀ x, allow x = true → x ∈ domain) →
        (result.any (fun s => s.size == domain.size) = true ↔
          {x | x ∈ domain} = reach ∧ ∀ x ∈ domain, allow x = true)) :=
  walk_spec edges allow {x | x ∈ roots} domain rounds ∅ [] [] roots budget
    (by
      simp only [TreeSet.not_mem_emptyc, false_or, List.append_nil, List.flatMap_nil]
      exact fun _ hx => (mem_referenceClosure ..).mpr ⟨_, hx, .refl⟩)
    (by simp only [TreeSet.not_mem_emptyc, false_or, List.append_nil, List.flatMap_nil,
      Set.mem_ofPred_eq, imp_self, implies_true])
    (fun _ hx => (TreeSet.not_mem_emptyc hx).elim)
    (fun _ hx => (TreeSet.not_mem_emptyc hx).elim)

/-- Every vertex produced by `expandReachable` stays inside `referenceClosure`
whenever the initial frontier does. -/
public theorem expandReachable_subset_referenceClosure (edges : α → List α) (roots : Set α)
    (n : Nat) (seen : List α)
    (inside : ∀ x ∈ seen, x ∈ referenceClosure (fun x y => y ∈ edges x) roots) :
    ∀ x ∈ expandReachable edges n seen,
      x ∈ referenceClosure (fun x y => y ∈ edges x) roots := by
  rw [expandReachable]
  split
  · exact inside
  let c := referenceClosureOp (fun x y => y ∈ edges x)
  have sub : {x | x ∈ seen} ⊆ c roots := fun x => inside x
  exact fun x hx => c.le_closure_iff.mp sub
    ((walk_from edges (fun _ => true) ∅ n seen (Nat.zero_le _)).1 x (TreeSet.mem_toList.mp hx))

/-- Neither a closed superset nor a reachable subset suffices. Validity is
required even at leaves, independently of their (empty) reference lists. -/
public theorem checkClosedReachable_iff (edges : α → List α) (valid : α → Bool)
    (root : α) (nodes : List α) :
    checkClosedReachable edges valid root nodes = true ↔
      {x | x ∈ nodes} = referenceClosure (fun x y => y ∈ edges x) {root} ∧
        ∀ x ∈ nodes, valid x = true := by
  let : BEq α := beqOfOrd
  let domain := TreeSet.ofList nodes
  let allow := fun x => domain.contains x && valid x
  have spec := (walk_from edges allow domain domain.size [root] le_rfl).2
    (fun _ pass => (Bool.and_eq_true_iff.mp pass).1)
  simp only [checkClosedReachable, allow, domain, TreeSet.mem_ofList, TreeSet.contains_ofList,
    List.contains_iff_mem, List.mem_singleton, Set.ofPred_eq_eq_singleton, Bool.and_eq_true] at spec ⊢
  exact spec.trans (and_congr_right fun _ =>
    forall_congr' fun _ => forall_congr' fun hx => and_iff_right hx)

/-- An accepted `checkClosedReachable` answer equals the exact
`referenceClosure` of `{root}` under `edges`. -/
public theorem checkClosedReachable_eq_referenceClosure (edges : α → List α)
    (valid : α → Bool) (root : α) (nodes : List α)
    (ok : checkClosedReachable edges valid root nodes = true) :
    {x | x ∈ nodes} = referenceClosure (fun x y => y ∈ edges x) {root} :=
  ((checkClosedReachable_iff ..).mp ok).1

end FiniteReachability
end Hydra.Availability
