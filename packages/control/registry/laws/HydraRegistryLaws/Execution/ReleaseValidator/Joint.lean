module

public import HydraRegistryLaws.Execution.ReleaseValidator
import all HydraRegistryLaws.Execution.ReleaseValidator
import all HydraRegistryLaws.Execution.ReleasePolicy

/-! A joint constraint is checked on the entire direct receipt family
before comparing ranks. In this profile each direct witness is fixed by
the report, registration and interpretation, so searching for a second
family cannot change that decision. -/

namespace Hydra.Release.Validator.Joint

/-- Constraints supplied by the caller see the candidate and all its
receipts in the independent manifest's selection order. -/
public abbrev Check := Attempt → List (Path × Receipt) → Bool

variable (m : Manifest) (o : Observations) (check : Check)

/-- A direct release assigns a full witness to every required name. -/
public abbrev Family := (policy m o).selected.toFinset → Constituent Job String String String

/-- Render the externally observable fields of a registered family. -/
public def rows (family : Family m o) : List (Path × Receipt) :=
  (names m).attach.map fun n =>
    let c := family ⟨n.val, List.mem_toFinset.mpr n.property⟩
    (n.val, ⟨c.key, c.job, c.artifact⟩)

/-- Refine the direct policy only at its joint family check. -/
@[expose] public def constrained : Policy Attempt Path String String String Job Unit Evidence Unit
    String String String String Nat :=
  { policy m o with joint := fun a family => check a (rows m o family) }

/-- The executable receipt family for one individually eligible attempt. -/
public def family (a : Attempt) (ok : eligible m o a) : Family m o :=
  fun n => (selected m o a ok n).witness

private theorem unique_witness {a : Attempt} {r : Evaluation.Result String String String Path Job Unit}
    {n : Path} {c d : Constituent Job String String String}
    (left : (policy m o).supplies a r n c) (right : (policy m o).supplies a r n d) :
    c = d := by
  obtain ⟨k, j, i, t, x⟩ := c
  obtain ⟨k', j', i', t', x'⟩ := d
  obtain ⟨job, binding, allowed, terminal, artifact⟩ := left
  obtain ⟨job', binding', allowed', terminal', artifact'⟩ := right
  have eq := job.symm.trans job'
  cases eq
  have assigned := binding.symm.trans binding'
  cases assigned
  change i = interpret j at allowed
  change i' = interpret j at allowed'
  subst i i'
  cases terminal.symm.trans terminal'
  cases artifact.symm.trans artifact'
  rfl

/-- Every accepted family is exactly the executable choice, including the
interpretations, completion keys and artifacts. Duplicate receipt copies
or a different order across the two batches cannot hide an alternative. -/
public theorem unique {a : Attempt} {r : Evaluation.Result String String String Path Job Unit}
    {chosen : Family m o} (yes : (policy m o).accepts a r chosen) (ok : eligible m o a) :
    r = result (o.scan a) ∧ chosen = family m o a ok := by
  have same : result (o.scan a) = r := congrArg Prod.snd (Policy.exact_scan yes).1
  subst r
  refine ⟨rfl, ?_⟩
  funext n
  exact unique_witness m o ((((policy m o).accepts_iff ..).mp yes).2.2.2.2.1 n).2
    ((((policy m o).accepts_iff ..).mp (accepted m o a ok)).2.2.2.2.1 n).2

/-- Keep every complete family passing the joint check, including those
below the greatest rank. An older acceptable revision can still be needed. -/
public def candidates : List (Attempt × List (Path × Receipt)) :=
  (attempts m).filterMap fun a =>
    if ok : eligible m o a then
      let receipts := rows m o (family m o a ok)
      if check a receipts then some (a, receipts) else none
    else none

/-- A candidate appears exactly when some family qualifies with these
receipts. This checks existence over the full policy witness space. -/
public theorem mem_candidates {a : Attempt} {receipts : List (Path × Receipt)} :
    (a, receipts) ∈ candidates m o check ↔
    ∃ r chosen, (constrained m o check).qualifies a r chosen ∧ rows m o chosen = receipts := by
  rw [candidates, List.mem_filterMap]
  constructor
  · rintro ⟨b, _, eq⟩
    split at eq
    · rename_i ok
      dsimp only at eq
      split at eq
      · rename_i pass
        cases eq
        obtain ⟨bound, scan, merged, _⟩ := accepted m o a ok
        exact ⟨_, family m o a ok, ((constrained m o check).accepts_iff ..).mp
          ⟨bound, scan, merged, pass⟩, rfl⟩
      · cases eq
    · cases eq
  · rintro ⟨r, chosen, yes, rfl⟩
    obtain ⟨bound, scan, merged, pass⟩ := ((constrained m o check).accepts_iff ..).mpr yes
    have base : (policy m o).accepts a r chosen := ⟨bound, scan, merged, trivial⟩
    have ok := eligible_of_accepts m o base
    have mem := (completed_info m o a (Policy.exact_scan base).2.2).2.2.1
    obtain ⟨_, rfl⟩ := unique m o base ok
    change check a (rows m o (family m o a ok)) = true at pass
    exact ⟨a, mem, by simp only [dite_eq_left ok, pass, ↓reduceIte]⟩

/-- Every qualifying result is the scan read under that attempt. -/
public theorem observed {a : Attempt} {r : Evaluation.Result String String String Path Job Unit}
    {chosen} (yes : (constrained m o check).qualifies a r chosen) : r = result (o.scan a) := by
  have exact := Policy.exact_scan (((constrained m o check).accepts_iff ..).mpr yes)
  exact (congrArg Prod.snd exact.1).symm

private def rank (a : Attempt) := (expected m a).2

/-- Return all greatest ties among the jointly acceptable families. -/
public def validate : List (Attempt × List (Path × Receipt)) :=
  let valid := candidates m o check
  valid.filter fun entry => valid.all fun other => decide (rank m other.1 ≤ rank m entry.1)

/-- The complete result of the search is exactly the set of policy-current
families projected to ordered receipts, including every tie. -/
public theorem mem_validate {a : Attempt} {receipts : List (Path × Receipt)} :
    (a, receipts) ∈ validate m o check ↔
    ∃ r chosen, (constrained m o check).current a r chosen ∧ rows m o chosen = receipts := by
  let p := constrained m o check
  simp only [validate, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨yes, best⟩
    obtain ⟨r, chosen, qualified, same⟩ := (mem_candidates m o check).mp yes
    refine ⟨r, chosen, ⟨(p.accepts_iff ..).mpr qualified, ?_⟩, same⟩
    intro b s other accepted
    exact best (b, rows m o other) ((mem_candidates m o check).mpr
      ⟨s, other, (p.accepts_iff ..).mp accepted, rfl⟩)
  · rintro ⟨r, chosen, ⟨accepted, best⟩, same⟩
    refine ⟨(mem_candidates m o check).mpr ⟨r, chosen, (p.accepts_iff ..).mp accepted, same⟩, ?_⟩
    rintro ⟨b, rs⟩ mem
    obtain ⟨s, other, qualified, _⟩ := (mem_candidates m o check).mp mem
    exact best b s other ((p.accepts_iff ..).mpr qualified)

/-- Ranking only removes candidates, preserving the complete receipt rows. -/
public theorem validated {entry} (mem : entry ∈ validate m o check) :
    entry ∈ candidates m o check := List.mem_of_mem_filter mem

/-- Transfer every candidate artifact together to one receiving view. The
provider must establish reference completeness and resolution agreement
on the certificate, including dependencies beyond the selected roots. -/
public theorem received {a : Attempt} {receipts : List (Path × Receipt)}
    (mem : (a, receipts) ∈ candidates m o check)
    (declared : String → Set String) (resolve : String → Option String) (available : Set String)
    (included : (policy m o).destination.accepted ⊆ available)
    (sameRefs : Set.EqOn declared (policy m o).destination.references
      (policy m o).destination.accepted)
    (sameResolve : Set.EqOn resolve (policy m o).destination.resolve
      (⋃ x ∈ (policy m o).destination.accepted, (policy m o).destination.references x)) :
    AddressedClosure.usable declared resolve available
      {artifact | ∃ row ∈ receipts, row.2.artifact = artifact} := by
  obtain ⟨r, chosen, qualified, rfl⟩ := (mem_candidates m o check).mp mem
  have usable := qualified.2.2.2.2.2.1
  have roots : {artifact | ∃ row ∈ rows m o chosen, row.2.artifact = artifact} =
      ⋃ n, {(chosen n).artifact} := by
    ext artifact
    simp only [rows, Set.mem_ofPred_eq, List.mem_map, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨n, _, rfl⟩, rfl⟩
      exact ⟨⟨n.val, List.mem_toFinset.mpr n.property⟩, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨⟨n.val, List.mem_toFinset.mp n.property⟩, List.mem_attach .., rfl⟩, rfl⟩
  rw [roots]
  exact AddressedClosure.usable_of_eqOn usable included sameRefs sameResolve

end Hydra.Release.Validator.Joint
