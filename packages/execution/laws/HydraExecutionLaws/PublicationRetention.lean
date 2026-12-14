module

public import HydraExecutionLaws.RetentionRelease
public import HydraExecutionLaws.StoreObservation
import all HydraExecutionLaws.StoreObservation

/-! Publication promises over coherent observations. Routes are interfaces
that make an entire answer usable together, possibly through several stores.
The caller specifies acceptable routes and which observations must be covered. -/

namespace Hydra.RetentionRelease

open Availability

variable {Use Time Route Artifact : Type*}

/-- One reason to retain a selected answer. The interval is the set of
observations owed to the caller, including its agreed endpoint policy.
Separate consumers and outstanding completion guards have separate reasons. -/
public structure Promise (Time Route Artifact : Type*) where
  /-- Exact identities of the selected outputs. -/
  roots : Set Artifact
  /-- All observations during the promised use. -/
  interval : Set Time
  /-- Routes acceptable to this caller at this observation. -/
  permits : Time → Route → Prop
  /-- An optional fixed closure. Otherwise bindings may vary by view. -/
  exact : Option (Set Artifact)

/-- A route meets the policy and any requirement for stable closure. -/
@[expose] public def Promise.allows (p : Promise Time Route Artifact)
    (view : Route → Time → StoreObservation Artifact) (t : Time) (route : Route) : Prop :=
  p.permits t route ∧ ∀ closure, p.exact = some closure →
    referenceClosure (view route t).refersTo p.roots = closure

/-- A single route must cover the full selection at each promised
observation. Different observations can use different acceptable routes. -/
@[expose] public def Promise.kept (p : Promise Time Route Artifact)
    (view : Route → Time → StoreObservation Artifact) : Prop :=
  ∀ t ∈ p.interval, ∃ route, p.allows view t route ∧
    usable (view route t).refersTo (view route t).available p.roots

/-- The fixed destination contract for a selected, defined answer. -/
public theorem kept_iff_retained {Derivation Name : Type*}
    (interpretation : Realization.Interpretation Derivation Name Artifact)
    (view : Route → Time → StoreObservation Artifact) (drv : Derivation)
    (names : Set Name) (route : Route) (interval : Set Time)
    (resolved : ∀ name ∈ names, (interpretation.output drv name).isSome) :
    let roots := {a | ∃ n ∈ names, interpretation.output drv n = some a}
    Promise.kept ⟨roots, interval, fun _ r => r = route, none⟩ view ↔
      StoreObservation.retained interpretation view drv names route interval := by
  simp [Promise.kept, Promise.allows, StoreObservation.retained,
    StoreObservation.published_iff]
  grind

/-- Requiring a single exact closure at a fixed destination recovers
the stronger observation contract. -/
public theorem kept_iff_exact (view : Route → Time → StoreObservation Artifact)
    (roots closure : Set Artifact) (route : Route) (interval : Set Time) :
    Promise.kept ⟨roots, interval, fun _ r => r = route, some closure⟩ view ↔
      StoreObservation.retainsExactClosure view roots route interval closure := by
  simp [Promise.kept, Promise.allows, StoreObservation.retainsExactClosure, usable_iff]
  grind

/-- The joint selection relation used by the release authority. -/
@[expose] public def selections (p : Use → Promise Time Route Artifact) : SetRel Use Artifact :=
  {pair | pair.2 ∈ (p pair.1).roots}

/-- A loss changes availability at each affected route. Shared physical
losses must be reflected at every route that depends on them. -/
@[expose] public def remaining (view : Route → Time → StoreObservation Artifact)
    (lost : Route → Time → Set Artifact) (route : Route) (t : Time) : StoreObservation Artifact :=
  {view route t with available := (view route t).available \ lost route t}

private theorem joint_iff (p : Use → Promise Time Route Artifact)
    (active : Set Use) (edges : Artifact → Artifact → Prop) (available : Set Artifact) :
    usable edges available ((selections p).image active) ↔
      ∀ i ∈ active, usable edges available (p i).roots := by
  simp only [usable_iff, Set.subset_def, mem_referenceClosure, SetRel.mem_image, selections,
    Set.mem_ofPred_eq]
  grind

/-- All promises survive exactly when each use has a permitted route
at each owed observation and every route can jointly serve the assigned
uses after collection. A shared dependency is checked once in that
route's joint closure. Assignment need not be unique or static.
Extra protection is permitted and does not authorize routing. -/
public theorem kept_after_iff (p : Use → Promise Time Route Artifact)
    (view : Route → Time → StoreObservation Artifact) (lost : Route → Time → Set Artifact) :
    (∀ i, (p i).kept (remaining view lost)) ↔
    ∃ assigned : Route → Time → Set Use,
      (∀ i t, t ∈ (p i).interval → ∃ route, i ∈ assigned route t ∧ (p i).allows view t route) ∧
      ∀ route t,
        usable (view route t).refersTo (view route t).available
          ((selections p).image (assigned route t)) ∧
        Disjoint ((protects (view route t).refersTo (selections p)).image (assigned route t))
          (lost route t) := by
  simp_rw [← usable_after_collection_iff, joint_iff]
  constructor
  · intro kept
    refine ⟨fun route t => {i | usable (view route t).refersTo
      ((view route t).available \ lost route t) (p i).roots}, ?_, fun _ _ _ h => h⟩
    intro i t active
    obtain ⟨route, allows, available⟩ := kept i t active
    exact ⟨route, available, allows⟩
  · rintro ⟨assigned, cover, present⟩ i t active
    obtain ⟨route, member, allows⟩ := cover i t active
    exact ⟨route, allows, present route t i member⟩

/-- A closed binding can be removed without dropping a retention
promise. Include each live guard, independent hold and promised use
in the cover. Every use relying on the retiring binding during the
affected interval must have been visible at the retirement cut.
Other bindings may be added at any time. Their protection must cover
actual losses at each route, including shared physical dependencies. -/
public theorem kept_after_retirement {Binding : Type*}
    (p : Use → Promise Time Route Artifact)
    (view : Route → Time → StoreObservation Artifact) (lost : Route → Time → Set Artifact)
    (backs : Binding → Route → Time → Set Use) (retired : Binding)
    (affected : Set Time) (atCut : Set Use)
    (cover : ∀ i t, t ∈ (p i).interval → ∃ ref route,
      i ∈ backs ref route t ∧ (p i).allows view t route)
    (closed : ∀ route t, t ∈ affected → backs retired route t ⊆ atCut)
    (drained : atCut = ∅)
    (surviving : ∀ ref route t, (ref ≠ retired ∨ t ∉ affected) →
      usable (view route t).refersTo (view route t).available
        ((selections p).image (backs ref route t)) ∧
      Disjoint ((protects (view route t).refersTo (selections p)).image (backs ref route t))
        (lost route t)) :
    ∀ i, (p i).kept (remaining view lost) := by
  simp_rw [← usable_after_collection_iff, joint_iff] at surviving
  intro i t active
  obtain ⟨ref, route, held, allowed⟩ := cover i t active
  have other : ref ≠ retired ∨ t ∉ affected := by
    apply or_iff_not_imp_left.mpr
    rw [not_not]
    rintro rfl affectedNow
    have needed := closed route t affectedNow held
    simp [drained] at needed
  exact ⟨route, allowed, surviving ref route t other i held⟩

/-- Two routes can each report the availability of one selected output
without any route supplying the complete selection. -/
public theorem separate_routes :
    ∃ view : Bool → Unit → StoreObservation Bool,
      let request := fun roots => Promise.mk (Time := Unit) (Route := Bool) roots
        Set.univ (fun _ _ => True) none
      (∀ x : Bool, (request {x}).kept view) ∧ ¬ (request Set.univ).kept view := by
  let view (route : Bool) (_ : Unit) : StoreObservation Bool := ⟨fun _ _ => False, {route}⟩
  refine ⟨view, fun x _ _ => ⟨x, ⟨trivial, by simp⟩, ?_⟩, ?_⟩
  · apply (usable_iff ..).mpr
    intro a reached
    obtain ⟨_, member, path⟩ := (mem_referenceClosure ..).mp reached
    cases path with
    | refl => exact member
    | tail _ h => exact False.elim h
  · intro kept
    obtain ⟨route, _, available⟩ := kept () (Set.mem_univ _)
    have wrong : (!route) = route := (usable_iff ..).mp available
      ((mem_referenceClosure ..).mpr ⟨!route, Set.mem_univ _, .refl⟩)
    cases route <;> contradiction

end Hydra.RetentionRelease
