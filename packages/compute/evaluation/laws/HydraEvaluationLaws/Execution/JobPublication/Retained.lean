module

public import HydraEvaluationLaws.Execution.JobPublication
public import HydraStoreLaws.Execution.PublicationRetention
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraStoreLaws.Execution.StoreObservation

/-!
# Carrying a cited job's answer to a retained destination

A capture at the worker and a separate observation of the receiving store
can certify the same selected answer. Compare addresses only within the
certificate. The receiver need never provide the derivations followed at
the worker. Its observations must cover all the promised times.
-/

namespace Hydra.JobPublication

open Availability

variable {Artifact Address : Type*}

/-- Resolved edges between exact artifacts. In isolation these edges omit
unresolved addresses. The transfer certificate accounts for each address. -/
@[expose] public def DestinationObservation.resolved (view : DestinationObservation Artifact Address) :
    StoreObservation Artifact :=
  ⟨fun x y => ∃ p ∈ view.references x, view.resolve p = some y, view.accepted⟩

/-- Evidence at a single receiving observation. The certificate may include
more than the reachable closure. References must agree in both directions,
and every declared address must resolve to the same certified identity. -/
@[expose] public def Transfer (worker receiver : DestinationObservation Artifact Address)
    (roots : Set Artifact) : Prop :=
  ∃ objects : Set Artifact, roots ⊆ objects ∧ objects ⊆ receiver.accepted ∧
    ∀ x ∈ objects, worker.references x = receiver.references x ∧
      ∀ p ∈ worker.references x, ∃ y ∈ objects,
        worker.resolve p = some y ∧ receiver.resolve p = some y

variable {worker receiver : DestinationObservation Artifact Address} {roots : Set Artifact}

/-- At fixed worker and receiver observations the individual certificates
combine into a transfer of the whole answer, including repeated roots. -/
public theorem Transfer.range_iff {Index : Type*} (answer : Index → Artifact) :
    Transfer worker receiver (Set.range answer) ↔
      ∀ i, Transfer worker receiver {answer i} := by
  constructor
  · rintro ⟨objects, selected, accepted, closed⟩ i
    exact ⟨objects, Set.singleton_subset_iff.mpr (selected (Set.mem_range_self i)), accepted, closed⟩
  · intro each
    refine ⟨{x | Transfer worker receiver {x}}, Set.range_subset_iff.mpr each, ?_, ?_⟩
    · rintro x ⟨objects, selected, accepted, _⟩
      exact accepted (selected rfl)
    · rintro x ⟨objects, selected, accepted, closed⟩
      obtain ⟨same, refs⟩ := closed x (selected rfl)
      refine ⟨same, fun p declared => ?_⟩
      obtain ⟨y, present, resolutions⟩ := refs p declared
      exact ⟨y, ⟨objects, Set.singleton_subset_iff.mpr present, accepted, closed⟩, resolutions⟩

/-- The receiver can serve each output at its own time yet never serve the
whole family at once, even with a fixed worker and no dependencies. -/
public theorem separate_transfers :
    ∃ (w : DestinationObservation Bool Bool) (v : Bool → DestinationObservation Bool Bool),
      (∀ x, Transfer w (v x) {x}) ∧ ¬ ∃ t, Transfer w (v t) Set.univ := by
  let w : DestinationObservation Bool Bool := ⟨fun _ => ∅, some, Set.univ⟩
  let v := fun t => {w with accepted := {t}, resolve := fun p => if p = t then some t else none}
  refine ⟨w, v, fun x => ⟨{x}, Set.Subset.rfl, Set.Subset.rfl, ?_⟩, ?_⟩
  · simp [v, w]
  · rintro ⟨t, objects, selected, accepted, _⟩
    have impossible : (!t) = t := accepted (selected (Set.mem_univ (!t)))
    cases t <;> contradiction

/-- A reference-closed upper bound suffices to establish equality of the
actual reachable sets. Neither store has to serve unrelated objects. -/
public theorem Transfer.exact (copy : Transfer worker receiver roots) :
    AddressedClosure.usable receiver.references receiver.resolve receiver.accepted roots ∧
    referenceClosure receiver.resolved.refersTo roots =
      referenceClosure worker.resolved.refersTo roots ∧
    referenceClosure worker.resolved.refersTo roots ⊆ receiver.accepted := by
  obtain ⟨objects, selected, accepted, same⟩ := copy
  have edges (x : Artifact) (inSet : x ∈ objects) :
      ∀ y, (worker.resolved.refersTo x y ↔ receiver.resolved.refersTo x y) ∧
        (worker.resolved.refersTo x y → y ∈ objects) := by
    intro y
    obtain ⟨declared, closed⟩ := same x inSet
    simp only [DestinationObservation.resolved, ← declared]
    refine ⟨?_, ?_⟩
    · apply exists_congr
      intro p
      apply and_congr_right
      intro required
      obtain ⟨_, _, left, right⟩ := closed p required
      rw [left, right]
    · rintro ⟨p, required, atWorker⟩
      obtain ⟨_, inSet, left, _⟩ := closed p required
      exact Option.some.inj (left.symm.trans atWorker) ▸ inSet
  have follow {src dst : StoreObservation Artifact}
      (transport : ∀ x ∈ objects, ∀ y, src.refersTo x y → y ∈ objects ∧ dst.refersTo x y) :
      ∀ y ∈ referenceClosure src.refersTo roots,
        y ∈ objects ∧ y ∈ referenceClosure dst.refersTo roots := by
    intro y member
    obtain ⟨x, root, path⟩ := (mem_referenceClosure ..).mp member
    clear member
    induction path with
    | refl => exact ⟨selected root, (mem_referenceClosure ..).mpr ⟨x, root, .refl⟩⟩
    | tail _ edge ih =>
      obtain ⟨inside, other⟩ := transport _ ih.1 _ edge
      obtain ⟨start, chosen, path⟩ := (mem_referenceClosure ..).mp ih.2
      exact ⟨inside, (mem_referenceClosure ..).mpr ⟨start, chosen, path.tail other⟩⟩
  have forward := follow (src := worker.resolved) (dst := receiver.resolved) fun x hx y edge =>
    ⟨(edges x hx y).2 edge, (edges x hx y).1.mp edge⟩
  have backward := follow (src := receiver.resolved) (dst := worker.resolved) fun x hx y edge =>
    let atWorker := (edges x hx y).1.mpr edge
    ⟨(edges x hx y).2 atWorker, atWorker⟩
  refine ⟨(AddressedClosure.usable_iff_exists_closed_subset ..).mpr
    ⟨objects, selected, accepted, ?_⟩,
    Set.Subset.antisymm (fun _ hy => (backward _ hy).2) (fun _ hy => (forward _ hy).2),
    fun _ hy => accepted (forward _ hy).1⟩
  intro x hx p required
  obtain ⟨declared, closed⟩ := same x hx
  obtain ⟨y, present, _, atReceiver⟩ := closed p (declared.symm ▸ required)
  exact ⟨y, present, atReceiver⟩

variable {Fact Invocation Id Key Provenance JobName Job Diagnostic Derivation Output Time Route : Type*}

/-- A single admitted citation and a transfer at each promised observation
preserve the exact named output function and keep the same closure there.
The original worker need never be consulted again. -/
public theorem retained_citation
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    (invocation : Invocation) (name : JobName)
    (allowed : Evaluation.InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (root : Job → Derivation) (asDerivation : Artifact → Option Derivation) (chain : List Output)
    {names : Set Output} (facts : Set Fact) (source : Evaluation.InputObservation Id Key Provenance)
    (answer : names → Artifact)
    (selected : (source, answer) ∈ citedResults history invocation name
      (fun input job => Realization.admissibleResults (allowed input job) asDerivation
        (root job) chain names) facts)
    (view : Route → Time → DestinationObservation Artifact Address) (destination : Route)
    (interval : Set Time)
    (copies : ∀ t ∈ interval, Transfer worker (view destination t) (Set.range answer)) :
    (∀ t ∈ interval, (source, answer) ∈ citedResults history invocation name
      (fun input job => directResults (allowed input job) asDerivation (root job) chain names
        (view destination t)) facts) ∧
    RetentionRelease.Promise.kept
      ⟨Set.range answer, interval, fun _ r => r = destination,
        some (referenceClosure worker.resolved.refersTo (Set.range answer))⟩
      (fun r t => (view r t).resolved) := by
  constructor
  · intro t ht
    obtain ⟨job, member, admitted⟩ := selected
    exact ⟨job, member, admitted, (copies t ht).exact.1⟩
  · apply (RetentionRelease.kept_iff_exact ..).mpr
    exact fun t ht => (copies t ht).exact.2

/-- A receiving store can declare one missing dependency without changing
any resolved edge or accepted object. The root then fails publication. -/
public theorem missing_address :
    ∃ w r : DestinationObservation Unit Bool, w.resolved = r.resolved ∧
      AddressedClosure.usable w.references w.resolve w.accepted {()} ∧
      ¬ AddressedClosure.usable r.references r.resolve r.accepted {()} := by
  let w : DestinationObservation Unit Bool := ⟨fun _ => ∅, fun a => if a then none else some (), {()}⟩
  let r := { w with references := fun _ => {true} }
  refine ⟨w, r, by simp [DestinationObservation.resolved, w, r], ?_, ?_⟩
  · exact (AddressedClosure.usable_iff_exists_closed_subset ..).mpr
      ⟨{()}, Set.Subset.rfl, Set.Subset.rfl, fun _ _ _ mem => False.elim mem⟩
  · exact AddressedClosure.not_usable_of_unresolved_root_reference
      (Set.mem_singleton ()) (Set.mem_singleton true) rfl

end Hydra.JobPublication
