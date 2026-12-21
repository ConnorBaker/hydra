module

public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraCompletionApi.ManagedRetention
public import HydraStoreApi.Availability
public import HydraStoreApi.Publication
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

/-! Store observation, publication retention promises, retention release, and ledger history laws. -/

namespace Hydra

/-- One interpretation of a destination observation. `Artifact` identifies
exact artifacts. The adapter supplies the complete resolved reference relation
and the artifacts available together under the caller's acceptance policy.
References to known unavailable identities still belong to the relation. -/
public structure StoreObservation (Artifact : Type*) where
  /-- Complete immediate references resolved to exact identities in this observation. -/
  refersTo : Artifact → Artifact → Prop
  /-- Exact artifacts available together under the destination's acceptance policy. -/
  available : Set Artifact

namespace StoreObservation

variable {Derivation Name Artifact Destination Observation : Type*}

/-- Publish the selected outputs under the references and availability of one observation. -/
public def published (interpretation : Realization.Interpretation Derivation Name Artifact)
    (observe : Destination → Observation → StoreObservation Artifact) (derivation : Derivation)
    (names : Set Name) (destination : Destination) (observation : Observation) : Prop :=
  Publication.published interpretation (observe destination observation).refersTo
    (fun target snapshot => (observe target snapshot).available) derivation names destination observation

/-- The same selected output identities are usable in each observation under
the references resolved there. This policy allows the resolved closure to vary. -/
public def retained (interpretation : Realization.Interpretation Derivation Name Artifact)
    (observe : Destination → Observation → StoreObservation Artifact) (derivation : Derivation)
    (names : Set Name) (destination : Destination) (interval : Set Observation) : Prop :=
  ∀ observation ∈ interval, published interpretation observe derivation names destination observation

/-- Every observation resolves the given roots to the promised set of exact
artifact identities and makes all of them available together. -/
public def retainsExactClosure (observe : Destination → Observation → StoreObservation Artifact)
    (roots : Set Artifact) (destination : Destination) (interval : Set Observation)
    (closure : Set Artifact) : Prop :=
  ∀ observation ∈ interval,
    Availability.referenceClosure (observe destination observation).refersTo roots = closure ∧
      closure ⊆ (observe destination observation).available

public theorem published_iff (interpretation : Realization.Interpretation Derivation Name Artifact)
    (observe : Destination → Observation → StoreObservation Artifact) (derivation : Derivation)
    (names : Set Name) (destination : Destination) (observation : Observation) :
    published interpretation observe derivation names destination observation ↔
      (∀ name ∈ names, (interpretation.output derivation name).isSome) ∧
      Availability.usable (observe destination observation).refersTo
        (observe destination observation).available
        {artifact | ∃ name ∈ names, interpretation.output derivation name = some artifact} :=
  Publication.published_iff interpretation (observe destination observation).refersTo
    (fun target snapshot => (observe target snapshot).available) derivation names destination observation

/-- A view-independent reference relation recovers the original publication contract. -/
public theorem published_fixed_iff (interpretation : Realization.Interpretation Derivation Name Artifact)
    (refersTo : Artifact → Artifact → Prop) (available : Destination → Observation → Set Artifact)
    (derivation : Derivation) (names : Set Name) (destination : Destination) (observation : Observation) :
    published interpretation (fun target snapshot => ⟨refersTo, available target snapshot⟩)
        derivation names destination observation ↔
      Publication.published interpretation refersTo available derivation names destination observation := Iff.rfl

/-- A view-independent reference relation recovers the original retention contract. -/
public theorem retained_fixed_iff (interpretation : Realization.Interpretation Derivation Name Artifact)
    (refersTo : Artifact → Artifact → Prop) (available : Destination → Observation → Set Artifact)
    (derivation : Derivation) (names : Set Name) (destination : Destination) (interval : Set Observation) :
    retained interpretation (fun target snapshot => ⟨refersTo, available target snapshot⟩)
        derivation names destination interval ↔
      Publication.retained interpretation refersTo available derivation names destination interval := by
  simp only [retained, Publication.retained_iff, published_fixed_iff]

/-- With all names resolved, retaining their exact closure implies publication
at every observation. -/
public theorem retained_of_exactClosure
    (interpretation : Realization.Interpretation Derivation Name Artifact)
    (observe : Destination → Observation → StoreObservation Artifact) (derivation : Derivation)
    (names : Set Name) (destination : Destination) (interval : Set Observation)
    (defined : ∀ name ∈ names, (interpretation.output derivation name).isSome) {closure : Set Artifact}
    (stable : retainsExactClosure observe
      {artifact | ∃ name ∈ names, interpretation.output derivation name = some artifact}
      destination interval closure) :
    retained interpretation observe derivation names destination interval := fun obs inc =>
  let ⟨resolved, present⟩ := stable obs inc
  (published_iff ..).mpr ⟨defined, (Availability.usable_iff _ _ _).mpr (resolved.symm ▸ present)⟩

/-- An immutable root can remain usable at a stable dependency address while
the exact artifact accepted at that address changes between observations. -/
public theorem retained_publication_does_not_imply_stable_closure :
    ∃ (interpretation : Realization.Interpretation Unit Unit (Option Bool))
      (address : Option Bool → Bool) (observe : Unit → Bool → StoreObservation (Option Bool)),
      (∀ name, interpretation.output () name = some none) ∧
      (∀ observation, ∃ dependency, address dependency = true ∧
        (observe () observation).refersTo none dependency ∧
        dependency ∈ (observe () observation).available) ∧
      retained interpretation observe () Set.univ () Set.univ ∧
      ¬ ∃ closure, retainsExactClosure observe {none} () Set.univ closure := by
  let interpretation : Realization.Interpretation Unit Unit (Option Bool) := fun _ => some (fun _ => some none)
  let observe (_ : Unit) (snapshot : Bool) : StoreObservation (Option Bool) :=
    ⟨fun parent child => parent = none ∧ child = some snapshot, {a | a = none ∨ a = some snapshot}⟩
  have selected (name : Unit) : interpretation.output () name = some none := (Realization.Interpretation.output_eq ..).trans rfl
  refine ⟨interpretation, Option.isSome, observe, selected, fun s => ⟨some s, rfl, ⟨rfl, rfl⟩, Or.inr rfl⟩,
    fun snapshot _ => (published_iff ..).mpr ⟨fun n _ => Option.isSome_iff_exists.mpr ⟨none, selected n⟩,
      (Availability.usable_iff_exists_closed_subset _ _ _).mpr ⟨(observe () snapshot).available,
        fun _ ⟨n, _, out⟩ => Or.inl (Option.some.inj (out.symm.trans (selected n))),
        Set.Subset.rfl, fun _ _ _ ref => Or.inr ref.2⟩⟩,
    fun ⟨closure, stable⟩ => ?_⟩
  have inFirst : some false ∈ closure := (stable false (Set.mem_univ false)).1 ▸
    (Availability.mem_referenceClosure _ _ _).mpr ⟨none, Set.mem_singleton none, .single ⟨rfl, rfl⟩⟩
  have imp := (stable true (Set.mem_univ true)).2 inFirst
  change some false = none ∨ some false = some true at imp; simp at imp

end StoreObservation
end Hydra

/-!
# Releasing shared retention reasons

At a destination with fixed reference identities, an active reason protects
its roots and every transitive dependency. The reason includes any pending
authority that can still commit to that closure, any promised retention
interval still in force, and any independent hold on the objects.
-/

namespace Hydra.RetentionRelease

section
variable {Reason Artifact : Type*}

/-- Relate a reason to every artifact in its roots' reference closure. -/
public def protects (refersTo : Artifact → Artifact → Prop) (roots : SetRel Reason Artifact) : SetRel Reason Artifact :=
  roots.comp {edge | Relation.ReflTransGen refersTo edge.1 edge.2}

/-- The protected artifacts are the joint reference closure of all active roots. -/
public theorem protects_image (refersTo : Artifact → Artifact → Prop) (roots : SetRel Reason Artifact) (active : Set Reason) :
    (protects refersTo roots).image active = Availability.referenceClosure refersTo (roots.image active) := by
  rw [protects, SetRel.image_comp]; ext; rw [SetRel.mem_image, Availability.mem_referenceClosure]; rfl

/-- An artifact loses protection exactly when it had a reason and every
active reason reaching it was withdrawn. -/
public theorem loses_protection_iff (refersTo : Artifact → Artifact → Prop)
    (roots : SetRel Reason Artifact) (active withdrawn : Set Reason) (artifact : Artifact) :
    artifact ∈ ((protects refersTo roots).image active \ (protects refersTo roots).image (active \ withdrawn)) ↔
      let reasons := StandingPolicy.reasons (protects refersTo roots) active artifact
      reasons.Nonempty ∧ reasons ⊆ withdrawn :=
  StandingPolicy.work_removed_iff (protects refersTo roots) active withdrawn artifact

/-- At the collection effect, removing objects preserves usability for all
active roots exactly when they were usable and the removal misses their
joint reference closure. The operation here changes only availability. -/
public theorem usable_after_collection_iff (refersTo : Artifact → Artifact → Prop)
    (roots : SetRel Reason Artifact) (active : Set Reason) (available collected : Set Artifact) :
    Availability.usable refersTo (available \ collected) (roots.image active) ↔
      Availability.usable refersTo available (roots.image active) ∧
      Disjoint ((protects refersTo roots).image active) collected := by
  simp only [Availability.usable_iff, protects_image, Set.subset_sdiff]

/-- A prior observation remains enough for the disjointness check if the
effect can only see a subset of its active reasons and their bindings and
the reference relation are fixed. -/
public theorem disjoint_at_effect_of_subset (refersTo : Artifact → Artifact → Prop)
    (roots : SetRel Reason Artifact) {observed current : Set Reason} {collected : Set Artifact}
    (noNewReasons : current ⊆ observed) (allowed : Disjoint ((protects refersTo roots).image observed) collected) :
    Disjoint ((protects refersTo roots).image current) collected :=
  allowed.mono_left (SetRel.image_mono noNewReasons)

/-- An observation with no active reasons permits collecting an object. A
new hold can protect that object as a dependency of a different root. The
old observation and the new set of direct roots both miss this dependency. -/
public theorem stale_collection_can_break_dependency :
    let roots : SetRel Bool Bool := SetRel.id
    let refersTo : Bool → Bool → Prop := fun parent child => parent = true ∧ child = false
    Disjoint ((protects refersTo roots).image (∅ : Set Bool)) ({false} : Set Bool) ∧
      Availability.usable refersTo Set.univ (roots.image {true}) ∧
      Disjoint (roots.image {true}) ({false} : Set Bool) ∧
      ¬ Availability.usable refersTo (Set.univ \ {false}) (roots.image {true}) := by
  dsimp only
  refine ⟨Set.disjoint_singleton_right.mpr (by simp),
    (Availability.usable_iff _ _ _).mpr (Set.subset_univ _), by simp [SetRel.image_id], fun usable => ?_⟩
  apply Set.disjoint_singleton_right.mp ((usable_after_collection_iff _ _ _ _ _).mp usable).2
  rw [protects_image, SetRel.image_id, Availability.mem_referenceClosure]; exact ⟨true, Set.mem_singleton true, .single ⟨rfl, rfl⟩⟩

end

/-! Publication promises over coherent observations. Routes are interfaces
that make an entire answer usable together, possibly through several stores.
The caller specifies acceptable routes and which observations must be covered. -/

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
  p.permits t route ∧ ∀ closure, p.exact = some closure → referenceClosure (view route t).refersTo p.roots = closure

/-- A single route must cover the full selection at each promised
observation. Different observations can use different acceptable routes. -/
@[expose] public def Promise.kept (p : Promise Time Route Artifact)
    (view : Route → Time → StoreObservation Artifact) : Prop :=
  ∀ t ∈ p.interval, ∃ route, p.allows view t route ∧ usable (view route t).refersTo (view route t).available p.roots

/-- The fixed destination contract for a selected, defined answer. -/
public theorem kept_iff_retained {Derivation Name : Type*}
    (interpretation : Realization.Interpretation Derivation Name Artifact)
    (view : Route → Time → StoreObservation Artifact) (drv : Derivation) (names : Set Name)
    (route : Route) (interval : Set Time)
    (resolved : ∀ name ∈ names, (interpretation.output drv name).isSome) :
    let roots := {a | ∃ n ∈ names, interpretation.output drv n = some a}
    Promise.kept ⟨roots, interval, fun _ r => r = route, none⟩ view ↔
      StoreObservation.retained interpretation view drv names route interval := by
  simp [Promise.kept, Promise.allows, StoreObservation.retained, StoreObservation.published_iff]; grind

/-- Requiring a single exact closure at a fixed destination recovers
the stronger observation contract. -/
public theorem kept_iff_exact (view : Route → Time → StoreObservation Artifact)
    (roots closure : Set Artifact) (route : Route) (interval : Set Time) :
    Promise.kept ⟨roots, interval, fun _ r => r = route, some closure⟩ view ↔
      StoreObservation.retainsExactClosure view roots route interval closure := by
  simp [Promise.kept, Promise.allows, StoreObservation.retainsExactClosure, usable_iff]; grind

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
    usable edges available ((selections p).image active) ↔ ∀ i ∈ active, usable edges available (p i).roots := by
  simp only [usable_iff_subset_usableRoots, SetRel.image_subset_iff]; rfl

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
        usable (view route t).refersTo (view route t).available ((selections p).image (assigned route t)) ∧
        Disjoint ((protects (view route t).refersTo (selections p)).image (assigned route t)) (lost route t) := by
  simp_rw [← usable_after_collection_iff, joint_iff]
  exact ⟨fun kept => ⟨fun route t => {i | usable (view route t).refersTo
      ((view route t).available \ lost route t) (p i).roots},
      fun i t active => let ⟨route, allows, avail⟩ := kept i t active; ⟨route, avail, allows⟩,
      fun _ _ _ h => h⟩,
    fun ⟨assigned, cover, present⟩ i t active =>
      let ⟨route, member, allows⟩ := cover i t active; ⟨route, allows, present route t i member⟩⟩

/-- A closed binding can be removed without dropping a retention
promise. Include each live guard, independent hold and promised use
in the cover. Every use relying on the retiring binding during the
affected interval must have been visible at the retirement cut.
Other bindings may be added at any time. Their protection must cover
actual losses at each route, including shared physical dependencies. -/
public theorem kept_after_retirement {Binding : Type*} (p : Use → Promise Time Route Artifact)
    (view : Route → Time → StoreObservation Artifact) (lost : Route → Time → Set Artifact)
    (backs : Binding → Route → Time → Set Use) (retired : Binding) (affected : Set Time) (atCut : Set Use)
    (cover : ∀ i t, t ∈ (p i).interval → ∃ ref route, i ∈ backs ref route t ∧ (p i).allows view t route)
    (closed : ∀ route t, t ∈ affected → backs retired route t ⊆ atCut) (drained : atCut = ∅)
    (surviving : ∀ ref route t, (ref ≠ retired ∨ t ∉ affected) →
      usable (view route t).refersTo (view route t).available ((selections p).image (backs ref route t)) ∧
      Disjoint ((protects (view route t).refersTo (selections p)).image (backs ref route t)) (lost route t)) :
    ∀ i, (p i).kept (remaining view lost) := by
  simp_rw [← usable_after_collection_iff, joint_iff] at surviving
  intro i t active
  obtain ⟨ref, route, held, allowed⟩ := cover i t active
  refine ⟨route, allowed, surviving ref route t (or_iff_not_imp_left.mpr fun h aff => ?_) i held⟩
  have needed := closed route t aff (not_not.mp h ▸ held); simp [drained] at needed

/-- Two routes can each report the availability of one selected output
without any route supplying the complete selection. -/
public theorem separate_routes :
    ∃ view : Bool → Unit → StoreObservation Bool,
      let request := fun roots => Promise.mk (Time := Unit) (Route := Bool) roots Set.univ (fun _ _ => True) none
      (∀ x : Bool, (request {x}).kept view) ∧ ¬ (request Set.univ).kept view := by
  let view (route : Bool) (_ : Unit) : StoreObservation Bool := ⟨fun _ _ => False, {route}⟩
  refine ⟨view, fun x _ _ => ⟨x, ⟨trivial, by simp⟩, (usable_iff ..).mpr fun a h => ?_⟩, fun kept => ?_⟩
  · obtain ⟨_, member, path⟩ := (mem_referenceClosure ..).mp h
    cases path with | refl => exact member | tail _ step => exact False.elim step
  · obtain ⟨route, _, avail⟩ := kept () (Set.mem_univ _)
    have wrong : (!route) = route := (usable_iff ..).mp avail ((mem_referenceClosure ..).mpr ⟨!route, Set.mem_univ _, .refl⟩)
    cases route <;> contradiction

end Hydra.RetentionRelease

namespace Hydra.Completion.ManagedRetention

/-- Project a history onto one immutable staged dispatch and reference. -/
public structure Ledger where
  /-- The staging grant is still the pending winner, even before confirmation. -/
  pending : Prop
  /-- The exact staged success was accepted. -/
  accepted : Prop
  /-- This binding has been retired from new use. -/
  closed : Prop
  /-- Currently active consumer names. -/
  active : Set HoldId
  /-- Durable end markers, including ends before admission. -/
  ended : Set HoldId

namespace Ledger

/-- Changes visible in the projection. Ignore reads, confirmations, refusals
and unchanged retries. The projection permits any open pending success,
even if an implementation requires additional evidence. -/
public inductive Step : Ledger → Ledger → Prop where
  /-- A fresh guarded success of this dispatch. -/
  | commit {l : Ledger} (pending : l.pending) (live : ¬l.closed) :
      Step l {l with pending := False, accepted := True}
  /-- Supersession or settlement without this success. -/
  | discard {l : Ledger} (pending : l.pending) :
      Step l {l with pending := False}
  /-- A new admission, as distinct from recovery of a durable hold. -/
  | admit {l : Ledger} (id : HoldId) (won : l.accepted) (live : ¬l.closed)
      (fresh : id ∉ l.ended) : Step l {l with active := insert id l.active}
  /-- Record that the consumer has stopped, even if admission is uncertain. -/
  | endUse {l : Ledger} (id : HoldId) :
      Step l {l with active := l.active \ {id}, ended := insert id l.ended}
  /-- Close even when some prior consumers still hold the reference. -/
  | close {l : Ledger} (settled : ¬l.pending) : Step l {l with closed := True}

variable {a b : Ledger}

/-- An uncertain admission cannot revive a use that ended before it. -/
public theorem ended_persists (steps : Relation.ReflTransGen Step a b)
    {id : HoldId} (marked : id ∈ a.ended) (absent : id ∉ a.active) :
    id ∈ b.ended ∧ id ∉ b.active := by
  induction steps with
  | refl => exact ⟨marked, absent⟩
  | tail _ step ih => cases step with
    | admit _ _ _ fresh => exact ⟨ih.1, fun h => (Set.mem_insert_iff.mp h).elim (fun eq => fresh (eq ▸ ih.1)) ih.2⟩
    | endUse _ => exact ⟨Set.mem_insert_of_mem _ ih.1, fun h => ih.2 h.1⟩
    | _ => exact ih

/-- Between closing and the physical effect, exactly the newly ended names
disappear from the active set. Acceptance and the fence cannot change. -/
public theorem after_close (steps : Relation.ReflTransGen Step {a with closed := True} b)
    (settled : ¬a.pending) (distinct : Disjoint a.active a.ended) :
    b.closed ∧ ¬b.pending ∧ b.accepted = a.accepted ∧ b.active = a.active \ b.ended := by
  induction steps with
  | refl => exact ⟨trivial, settled, rfl, Set.Subset.antisymm (fun _ h => ⟨h, Set.disjoint_left.mp distinct h⟩) (fun _ h => h.1)⟩
  | tail _ step ih => cases step with
    | commit p _ | discard p => exact (ih.2.1 p).elim
    | admit _ _ live _ => exact (live ih.1).elim
    | close _ => exact ⟨trivial, ih.2⟩
    | endUse id =>
      refine ⟨ih.1, ih.2.1, ih.2.2.1, Set.ext fun i => ?_⟩
      have := Set.ext_iff.mp ih.2.2.2 i; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff] at *; tauto

/-- Retirement on a known binding. A pending winner keeps the binding open.
Otherwise retirement closes admission before reporting the remaining holds. -/
public noncomputable def retire {Op : Type} (l : Ledger) (owner : Owner Op) : Retirement Op × Ledger := by
  classical
  exact if l.pending then (.completionPending, l)
    else (if l.active = ∅ then .ready owner else .consumersActive, {l with closed := True})

/-- Every history capable of using the same binding must be covered.
Readiness in each such history can be observed at a different earlier cut. -/
public theorem ready_at_effect {History : Type*} {Op : Type} {cut effect : History → Ledger}
    {owner : History → Owner Op} (ready : ∀ h, ((cut h).retire (owner h)).1 = .ready (owner h))
    (steps : ∀ h, Relation.ReflTransGen Step ((cut h).retire (owner h)).2 (effect h)) :
    ∀ h, (effect h).closed ∧ ¬(effect h).pending ∧ (effect h).accepted = (cut h).accepted ∧ (effect h).active = ∅ := by
  intro h; have hr := ready h; have hs := steps h; unfold retire at hr hs
  split at hr
  · contradiction
  · rename_i settled
    rw [ite_eq_right settled] at hs
    split at hr
    · rename_i drained; have s := after_close hs settled (by simp [drained])
      exact ⟨s.1, s.2.1, s.2.2.1, by simp [s.2.2.2, drained]⟩
    · contradiction

end Ledger
end Hydra.Completion.ManagedRetention

namespace Hydra.RetentionRelease

open Availability Completion.ManagedRetention

/-- When every remaining obligation on a retired binding is represented
by a pending winner or a hold, the fence excludes that binding at every
affected observation. Surviving promises still require joint protection. -/
public theorem kept_after_ready {Use Time Route Artifact Binding History : Type*} {Op : Type}
    {owner : History → Owner Op} {cut : History → Ledger} {later : Time → History → Ledger}
    (p : Use → Promise Time Route Artifact) (view : Route → Time → StoreObservation Artifact)
    (lost : Route → Time → Set Artifact) (backs : Binding → Route → Time → Set Use)
    (retired : Binding) (affected : Set Time) (ready : ∀ h, ((cut h).retire (owner h)).1 = .ready (owner h))
    (steps : ∀ t ∈ affected, ∀ h, Relation.ReflTransGen Ledger.Step ((cut h).retire (owner h)).2 (later t h))
    (recorded : ∀ route t, t ∈ affected → ∀ i ∈ backs retired route t,
      ∃ h, (later t h).pending ∨ (later t h).active.Nonempty)
    (cover : ∀ i t, t ∈ (p i).interval → ∃ ref route, i ∈ backs ref route t ∧ (p i).allows view t route)
    (surviving : ∀ ref route t, (ref ≠ retired ∨ t ∉ affected) →
      usable (view route t).refersTo (view route t).available ((selections p).image (backs ref route t)) ∧
      Disjoint ((protects (view route t).refersTo (selections p)).image (backs ref route t)) (lost route t)) :
    ∀ i, (p i).kept (remaining view lost) := by
  refine kept_after_retirement p view lost backs retired affected ∅ cover (fun route t ht i hi => ?_) rfl surviving
  obtain ⟨h, reason⟩ := recorded route t ht i hi
  obtain ⟨_, settled, _, drained⟩ := Ledger.ready_at_effect ready (steps t ht) h
  simp [settled, drained] at reason

end Hydra.RetentionRelease
