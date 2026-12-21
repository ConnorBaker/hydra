module

public import HydraStoreApi.AddressedClosure
public import HydraStoreApi.AdmissibleRealization
public import HydraEvaluationLaws.MembershipHistory
public import HydraStoreLaws.Execution.PublicationRetention
public import HydraStoreApi.Capabilities
public import HydraStoreLaws.Capabilities
public import HydraFoundationProof.WP
import HydraStoreLaws.Execution.PublicationCompletion
import all HydraStoreApi.AdmissibleRealization
import all HydraStoreLaws.Execution.StoreObservation
import all HydraStoreApi.Capabilities
import all HydraStoreApi.Realization

/-! Publication of selected outputs from a cited job. A historical lookup
fixes the input and job. One admitted realization supplies the path and the
selected outputs. A single destination observation accounts for their declared
references and availability. -/

namespace Hydra.JobPublication

variable {Fact Invocation Id Key Provenance JobName Job Diagnostic : Type*}
variable {Derivation Output Artifact Address Answer : Type*}

/-- A view in which the destination's address resolutions and accepted
artifacts can be used together. -/
public structure DestinationObservation (Artifact Address : Type*) where
  /-- Addresses declared by the exact artifact. -/
  references : Artifact → Set Address
  /-- The exact artifact, if any, resolved at each address in this view. -/
  resolve : Address → Option Artifact
  /-- The artifacts available together and accepted under the request's policy. -/
  accepted : Set Artifact

/-- A direct realization answer is published when its selected outputs are
jointly usable in the destination observation. The chain still has to resolve
for a request with no terminal output names. -/
public def directResults (allowed : Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Output)
    (names : Set Output) (observation : DestinationObservation Artifact Address) :
    Demand Fact (names → Artifact) :=
  fun facts => Realization.admissibleResults allowed asDerivation root chain names facts ∩
    {answer | AddressedClosure.usable observation.references observation.resolve
      observation.accepted (Set.range answer)}

/-- Publication composes a coherent generated-output lookup with an addressed
closure certificate. Every reference of every certified artifact resolves
within the certificate, so a known unresolved address cannot be erased from
the closure by discarding failed resolutions. -/
public theorem mem_directResults_iff
    (allowed : Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Output)
    {names : Set Output} (observation : DestinationObservation Artifact Address)
    (facts : Set Fact) (answer : names → Artifact) :
    answer ∈ directResults allowed asDerivation root chain names observation facts ↔
      (∃ interpretation ∈ allowed facts, ∃ terminal,
        interpretation.resolveChain asDerivation root chain = some terminal ∧
          ∀ name : names, interpretation.output terminal name = some (answer name)) ∧
      ∃ certificate : Set Artifact, Set.range answer ⊆ certificate ∧
        certificate ⊆ observation.accepted ∧
        ∀ ⦃artifact⦄, artifact ∈ certificate →
          ∀ ⦃address⦄, address ∈ observation.references artifact →
            ∃ target ∈ certificate, observation.resolve address = some target := by
  change (_ ∧ AddressedClosure.usable _ _ _ _) ↔ _
  rw [AddressedClosure.usable_iff_exists_closed_subset]
  rfl

/-- Interpret the request bound by a positive historical lookup. Invocation
and job name address the lookup. The result retains its original input
observation, which also selects the direct request's acceptance context. -/
public def citedResults
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    (invocation : Invocation) (name : JobName)
    (request : Evaluation.InputObservation Id Key Provenance → Job → Demand Fact Answer) :
    Demand Fact (Evaluation.InputObservation Id Key Provenance × Answer) :=
  fun facts => { result | ∃ job, history.lookup invocation name = some (result.1, job) ∧
    result.2 ∈ request result.1 job facts }

/-- At one accepted invocation and job name, CI yields the corresponding
direct request's answers with exactly the retained source attribution. This
law applies to publication as well as to realization alone. -/
public theorem citedResults_of_lookup
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    {invocation : Invocation} {name : JobName}
    (request : Evaluation.InputObservation Id Key Provenance → Job → Demand Fact Answer)
    (facts : Set Fact) {source : Evaluation.InputObservation Id Key Provenance} {job : Job}
    (observed : history.lookup invocation name = some (source, job)) :
    citedResults history invocation name request facts = Prod.mk source '' request source job facts := by
  ext ⟨input, answer⟩
  change (∃ other, history.lookup invocation name = some (input, other) ∧
    answer ∈ request input other facts) ↔ _
  rw [observed, Set.mem_image]
  exact ⟨fun ⟨_, bound, auth⟩ => by cases Option.some.inj bound; exact ⟨answer, auth, rfl⟩,
    fun ⟨_, auth, bound⟩ => by cases bound; exact ⟨job, rfl, auth⟩⟩

/-- Dropping attribution recovers the direct observations for the same
reported job, source, and acceptance context. -/
public theorem image_citedResults_of_lookup
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    {invocation : Invocation} {name : JobName}
    (request : Evaluation.InputObservation Id Key Provenance → Job → Demand Fact Answer)
    (facts : Set Fact) {source : Evaluation.InputObservation Id Key Provenance} {job : Job}
    (observed : history.lookup invocation name = some (source, job)) :
    Prod.snd '' citedResults history invocation name request facts = request source job facts := by
  rw [citedResults_of_lookup history request facts observed, Set.image_image]
  exact Set.image_id _

/-- Further recording preserves an already observed citation and its demand
for any fixed request policy and supplied evidence. -/
public theorem citedResults_foldl_record
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    (records : List (Invocation × Evaluation.Result Id Key Provenance JobName Job Diagnostic))
    {invocation : Invocation} {name : JobName}
    (request : Evaluation.InputObservation Id Key Provenance → Job → Demand Fact Answer)
    (facts : Set Fact) {source : Evaluation.InputObservation Id Key Provenance} {job : Job}
    (observed : history.lookup invocation name = some (source, job)) :
    citedResults (records.foldl (fun current (key, result) => current.record key result) history)
        invocation name request facts =
      citedResults history invocation name request facts := by
  rw [citedResults_of_lookup _ request facts (history.lookup_foldl_record_preserved records observed),
    citedResults_of_lookup history request facts observed]

/-- An attributed publication has literal membership of this job in this
invocation, a coherent generated-output witness under that job's policy,
and one reference-closed set of accepted artifacts in the observed destination. -/
public theorem mem_cited_publication_iff
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    (invocation : Invocation) (name : JobName)
    (allowed : Evaluation.InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (root : Job → Derivation) (asDerivation : Artifact → Option Derivation) (chain : List Output)
    {names : Set Output} (observation : DestinationObservation Artifact Address)
    (facts : Set Fact) (source : Evaluation.InputObservation Id Key Provenance)
    (answer : names → Artifact) :
    (source, answer) ∈ citedResults history invocation name
        (fun input job => directResults (allowed input job) asDerivation (root job) chain names
          observation) facts ↔
      ∃ job, history.lookup invocation name = some (source, job) ∧
        (∃ interpretation ∈ allowed source job facts, ∃ terminal,
          interpretation.resolveChain asDerivation (root job) chain = some terminal ∧
            ∀ name : names, interpretation.output terminal name = some (answer name)) ∧
        ∃ certificate : Set Artifact, Set.range answer ⊆ certificate ∧
          certificate ⊆ observation.accepted ∧
          ∀ ⦃artifact⦄, artifact ∈ certificate →
            ∀ ⦃address⦄, address ∈ observation.references artifact →
              ∃ target ∈ certificate, observation.resolve address = some target := by
  change (∃ job, history.lookup invocation name = some (source, job) ∧
    answer ∈ directResults (allowed source job) asDerivation (root job) chain names
      observation facts) ↔ _
  simp only [mem_directResults_iff]

section Retained

open Availability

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
  refine ⟨fun ⟨objects, selected, accepted, closed⟩ i =>
      ⟨objects, Set.singleton_subset_iff.mpr (selected (Set.mem_range_self i)), accepted, closed⟩,
    fun each => ⟨{x | Transfer worker receiver {x}}, Set.range_subset_iff.mpr each,
      fun _ ⟨_, sel, acc, _⟩ => acc (sel rfl), fun x ⟨objects, sel, acc, closed⟩ => by
        obtain ⟨same, refs⟩ := closed x (sel rfl)
        refine ⟨same, fun p declared => ?_⟩
        obtain ⟨y, present, resolutions⟩ := refs p declared
        exact ⟨y, ⟨objects, Set.singleton_subset_iff.mpr present, acc, closed⟩, resolutions⟩⟩⟩

/-- The receiver can serve each output at its own time yet never serve the
whole family at once, even with a fixed worker and no dependencies. -/
public theorem separate_transfers :
    ∃ (w : DestinationObservation Bool Bool) (v : Bool → DestinationObservation Bool Bool),
      (∀ x, Transfer w (v x) {x}) ∧ ¬ ∃ t, Transfer w (v t) Set.univ := by
  let w : DestinationObservation Bool Bool := ⟨fun _ => ∅, some, Set.univ⟩
  let v := fun t => {w with accepted := {t}, resolve := fun p => if p = t then some t else none}
  refine ⟨w, v, fun x => ⟨{x}, Set.Subset.rfl, Set.Subset.rfl, by simp [v, w]⟩, ?_⟩
  rintro ⟨t, _, sel, acc, _⟩
  have impossible : (!t) = t := acc (sel (Set.mem_univ (!t)))
  cases t <;> contradiction

/-- A reference-closed upper bound suffices to establish equality of the
actual reachable sets. Neither store has to serve unrelated objects. -/
public theorem Transfer.exact (copy : Transfer worker receiver roots) :
    AddressedClosure.usable receiver.references receiver.resolve receiver.accepted roots ∧
    referenceClosure receiver.resolved.refersTo roots =
      referenceClosure worker.resolved.refersTo roots ∧
    referenceClosure worker.resolved.refersTo roots ⊆ receiver.accepted := by
  obtain ⟨objects, selected, accepted, same⟩ := copy
  have edges (x : Artifact) (inSet : x ∈ objects) (y : Artifact) :
      (worker.resolved.refersTo x y ↔ receiver.resolved.refersTo x y) ∧
        (worker.resolved.refersTo x y → y ∈ objects) := by
    obtain ⟨declared, closed⟩ := same x inSet
    simp only [DestinationObservation.resolved, ← declared]
    exact ⟨exists_congr fun p => and_congr_right fun req => by obtain ⟨_, _, l, r⟩ := closed p req; rw [l, r],
      fun ⟨p, req, atW⟩ => let ⟨_, mem, l, _⟩ := closed p req; Option.some.inj (l.symm.trans atW) ▸ mem⟩
  have follow {src dst : StoreObservation Artifact}
      (tr : ∀ x ∈ objects, ∀ y, src.refersTo x y → y ∈ objects ∧ dst.refersTo x y) :
      ∀ y ∈ referenceClosure src.refersTo roots, y ∈ objects ∧ y ∈ referenceClosure dst.refersTo roots := fun y m => by
    obtain ⟨x, root, path⟩ := (mem_referenceClosure ..).mp m; clear m
    induction path with
    | refl => exact ⟨selected root, (mem_referenceClosure ..).mpr ⟨x, root, .refl⟩⟩
    | tail _ edge ih =>
      obtain ⟨inside, other⟩ := tr _ ih.1 _ edge
      obtain ⟨start, chosen, path⟩ := (mem_referenceClosure ..).mp ih.2
      exact ⟨inside, (mem_referenceClosure ..).mpr ⟨start, chosen, path.tail other⟩⟩
  have fwd := follow (src := worker.resolved) (dst := receiver.resolved) fun x hx y e => ⟨(edges x hx y).2 e, (edges x hx y).1.mp e⟩
  have bwd := follow (src := receiver.resolved) (dst := worker.resolved) fun x hx y e => let w := (edges x hx y).1.mpr e; ⟨(edges x hx y).2 w, w⟩
  refine ⟨(AddressedClosure.usable_iff_exists_closed_subset ..).mpr
    ⟨objects, selected, accepted, fun x hx p req => let ⟨d, cl⟩ := same x hx; let ⟨y, pr, _, r⟩ := cl p (d.symm ▸ req); ⟨y, pr, r⟩⟩,
    Set.Subset.antisymm (fun _ hy => (bwd _ hy).2) (fun _ hy => (fwd _ hy).2), fun _ hy => accepted (fwd _ hy).1⟩

variable {Time Route : Type*}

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
      (fun r t => (view r t).resolved) :=
  ⟨fun t ht => let ⟨job, member, admitted⟩ := selected; ⟨job, member, admitted, (copies t ht).exact.1⟩,
    (RetentionRelease.kept_iff_exact ..).mpr fun t ht => (copies t ht).exact.2⟩

/-- A receiving store can declare one missing dependency without changing
any resolved edge or accepted object. The root then fails publication. -/
public theorem missing_address :
    ∃ w r : DestinationObservation Unit Bool, w.resolved = r.resolved ∧
      AddressedClosure.usable w.references w.resolve w.accepted {()} ∧
      ¬ AddressedClosure.usable r.references r.resolve r.accepted {()} := by
  let w : DestinationObservation Unit Bool := ⟨fun _ => ∅, fun a => if a then none else some (), {()}⟩
  refine ⟨w, { w with references := fun _ => {true} }, by simp [DestinationObservation.resolved, w],
    (AddressedClosure.usable_iff_exists_closed_subset ..).mpr
      ⟨{()}, Set.Subset.rfl, Set.Subset.rfl, fun _ _ _ mem => False.elim mem⟩,
    AddressedClosure.not_usable_of_unresolved_root_reference (Set.mem_singleton ()) (Set.mem_singleton true) rfl⟩

end Retained

section Capabilities

open Store.Capabilities Availability Evaluation Hydra.WP Std.WP

variable {BuildContext StoreContext Derivation Name Artifact Destination Revision Address
    BuildDiagnostic StoreDiagnostic : Type} [DecidableEq Artifact]
  {realizer : Realizer BuildContext Derivation Name Artifact BuildDiagnostic}
  {reader : DestinationReader StoreContext Destination Revision Artifact Address StoreDiagnostic}
  {build : BuildContext} {store : StoreContext}
  {request : Request Derivation Name} {destination : Destination}
  {result : Realized request Artifact}
  {capture : CertifiedView destination Revision Artifact Address result.selection.roots}
  {s t : World}

section
set_option experimental.vcgen true

private theorem observeCall_ok {ε α : Type} {call : IO (Except (Failure ε) α)} {ans : α} {s t : World}
    (ok : observeCall call s = .ok (.ok ans) t) :
    call s = .ok (.ok ans) t := by
  apply Triple.of_ok ok; unfold observeCall; vcgen <;> grind

/-- A successful publication performed the specified realization call
and passed the checked selection's exact roots to the destination reader. -/
public theorem publication_calls
    (ok : observePublication realizer reader build store request destination s =
      .ok (.realized result (.ok capture)) t) :
    ∃ u, realizer.realize build request s = .ok (.ok result.view) u ∧
      reader.read store destination result.selection.roots u = .ok (.ok capture) t := by
  have hstep : ∃ view u, observeCall (realizer.realize build request) s = .ok (.ok view) u ∧
      request.realized? view = some result ∧
      observeCall (reader.read store destination result.selection.roots) u = .ok (.ok capture) t := by
    apply Triple.of_ok ok; unfold observePublication; vcgen <;> grind
  obtain ⟨view, u, hreal, hchecked, hread⟩ := hstep
  have same : result.view = view := by
    unfold Request.realized? at hchecked; split at hchecked <;> cases hchecked; rfl
  exact ⟨u, same ▸ observeCall_ok hreal, observeCall_ok hread⟩

end

omit [DecidableEq Artifact] in
/-- The whole family's reachable artifacts are the union of each named
root's closure, with aliases and shared dependencies counted once. -/
public theorem family_closure {Index : Type} (edge : Artifact → Artifact → Prop)
    (answer : Index → Artifact) :
    referenceClosure edge (Set.range answer) =
      ⋃ n, referenceClosure edge {answer n} := by
  ext a
  simp only [mem_referenceClosure, Set.mem_iUnion, Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, ⟨n, rfl⟩, path⟩ => ⟨n, _, rfl, path⟩, fun ⟨n, _, rfl, path⟩ => ⟨_, ⟨n, rfl⟩, path⟩⟩

omit [DecidableEq Artifact] in
/-- At a fixed receiving cut, compare declarations and address resolutions
only on the reachable part of the recorded graph. Even a certificate with
extra rows needs physical acceptance only for this reachable set. -/
public theorem usable_at_cut_iff
    {recorded receiver : DestinationObservation Artifact Address} {roots : Set Artifact}
    (usable : AddressedClosure.usable recorded.references recorded.resolve recorded.accepted roots)
    (agree : ∀ x ∈ referenceClosure recorded.resolved.refersTo roots,
      recorded.references x = receiver.references x ∧
      ∀ p ∈ recorded.references x, recorded.resolve p = receiver.resolve p) :
    AddressedClosure.usable receiver.references receiver.resolve receiver.accepted roots ↔
      referenceClosure recorded.resolved.refersTo roots ⊆ receiver.accepted := by
  let needed := referenceClosure recorded.resolved.refersTo roots
  have total := ((AddressedClosure.usable_iff_resolved_usable_and_total
    _ _ _ _ recorded.resolved.refersTo (fun _ _ => Iff.rfl)).mp usable).2
  have transfer : Transfer recorded { receiver with accepted := needed } roots :=
    ⟨needed, fun a h => (mem_referenceClosure ..).mpr ⟨a, h, .refl⟩, Set.Subset.rfl, fun a m => by
      obtain ⟨same, res⟩ := agree a m
      refine ⟨same, fun p e => ?_⟩
      obtain ⟨b, f⟩ := Option.isSome_iff_exists.mp (total a m p e)
      obtain ⟨r, st, pa⟩ := (mem_referenceClosure ..).mp m
      exact ⟨b, (mem_referenceClosure ..).mpr ⟨r, st, pa.tail ⟨p, e, f⟩⟩, f, (res p e).symm.trans f⟩⟩
  exact ⟨fun acc => transfer.exact.2.1 ▸ (usable_iff ..).mp ((AddressedClosure.usable_iff_resolved_usable_and_total
      _ _ _ _ receiver.resolved.refersTo (fun _ _ => Iff.rfl)).mp acc).1,
    fun acc => AddressedClosure.usable_of_eqOn transfer.exact.1 acc (fun _ _ => rfl) (fun _ _ => rfl)⟩

/-- Interpret a certified reader's declarations, resolutions and acceptance
as one recorded observation, before comparison with the physical receiver. -/
@[expose] public def recordedDestination {destination : Destination}
    (view : DestinationView destination Revision Artifact Address) :
    DestinationObservation Artifact Address :=
  ⟨view.declared, view.resolve, view.accepted⟩

/-- Bind the complete request to its historical source and job. Interpret
the two successful calls under that source's policy and at one receiving
cut. The original named answer is published there exactly when every
artifact reachable from any selected name remains acceptable there. -/
public theorem observed_family_iff {Fact Invocation Id Key Provenance JobName Job Diagnostic : Type*}
    {history : MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic}
    {invocation : Invocation} {name : JobName} {source : InputObservation Id Key Provenance} {job : Job}
    (member : history.lookup invocation name = some (source, job))
    (demand : InputObservation Id Key Provenance → Job → Request Derivation Name)
    (requested : request = demand source job)
    (allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Name Artifact))
    (classify : InputObservation Id Key Provenance → Job → Artifact → Option Derivation)
    (facts : Set Fact)
    (ok : observePublication realizer reader build store request destination s =
      .ok (.realized result (.ok capture)) t)
    (admit : ∀ u, realizer.realize build request s = .ok (.ok result.view) u →
      result.view.outputs ∈ allowed source job facts ∧
      ∀ a d, result.view.asDerivation a = some d → classify source job a = some d)
    (receiver : DestinationObservation Artifact Address)
    (interpret : ∀ u, reader.read store destination result.selection.roots u = .ok (.ok capture) t →
      ∀ x ∈ referenceClosure (recordedDestination capture.view).resolved.refersTo
        (Set.range result.selection.output),
      capture.view.declared x = receiver.references x ∧
        ∀ p ∈ capture.view.declared x, capture.view.resolve p = receiver.resolve p) :
    (source, result.selection.output) ∈ citedResults history invocation name
      (fun input j => directResults (allowed input j) (classify input j) (demand input j).root
        request.chain request.names receiver) facts ↔
    (⋃ n, referenceClosure (recordedDestination capture.view).resolved.refersTo
      {result.selection.output n}) ⊆ receiver.accepted := by
  obtain ⟨u, realized, read⟩ := publication_calls ok
  obtain ⟨accepted, classified⟩ := admit u realized
  obtain ⟨authorized, usable⟩ := selected_and_usable (allowed source job) facts accepted
    (classify source job) classified result.checked capture
  rw [← family_closure, ← usable_at_cut_iff (recorded := recordedDestination capture.view)
    (receiver := receiver) usable (interpret u read)]
  exact ⟨fun ⟨_, _, _, avail⟩ => avail,
    fun avail => ⟨job, member, congrArg Request.root requested ▸ authorized, avail⟩⟩

/-- Changing which derivation a generated artifact denotes can swap both
output names without changing their root set. A reader of those roots alone
cannot establish the source's classification. -/
public theorem swapped_generated_outputs :
    ∃ (request : Request Bool Bool) (graph : Realization.Interpretation Bool Bool Bool)
      (answer : Bool → Selection request Bool),
      request.chain = [false] ∧ request.names = {false, true} ∧
      (∀ source, request.select ⟨graph, fun _ => some source⟩ = some (answer source)) ∧
      (answer false).roots = (answer true).roots ∧
      (∀ n, (answer false).output n = n.val ∧ (answer true).output n = !n.val) ∧
      (answer false).output ∉ Realization.admissibleResults
        (fun _ : Set Unit => {graph}) (fun _ => some true) request.root request.chain
          request.names ∅ := by
  let graph : Realization.Interpretation Bool Bool Bool :=
    fun drv => some fun name => some (if drv then !name else name)
  let request : Request Bool Bool := ⟨false, [false], {false, true}⟩
  let answer (source : Bool) : Selection request Bool := ⟨source, fun n => if source then !n.val else n.val⟩
  refine ⟨request, graph, answer, rfl, rfl, fun s => Request.select_eq_some_iff.mpr (by cases s <;> exact ⟨rfl, fun _ => rfl⟩),
    ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩
  · apply Finset.coe_injective; rw [Selection.coe_roots, Selection.coe_roots]; ext b
    exact ⟨fun _ => ⟨⟨!b, by cases b <;> simp [request]⟩, by cases b <;> rfl⟩,
      fun _ => ⟨⟨b, by cases b <;> simp [request]⟩, rfl⟩⟩
  · rw [Realization.mem_admissibleResults_iff]
    rintro ⟨g, eq, term, reached, supplies⟩; cases eq; cases Option.some.inj reached
    cases supplies ⟨false, by simp [request]⟩

end Capabilities

end Hydra.JobPublication
