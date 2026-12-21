module

public import HydraEvaluationLaws.Execution.JobPublication
public import HydraStore.PublicationSelection
public import HydraStore.NamedReceipt
public import HydraStore.Retention
public import HydraStoreNixLaws.RealizationRefinement
public import HydraStoreNixLaws.RealizationRefinement.Invocation
public import HydraStoreNixLaws.NamedReceipt
public import HydraStoreNixLaws.PublicationEvidence
public import HydraStoreNixLaws.Retention
public import HydraStoreLaws.Capabilities
public import HydraStoreLaws.Execution.PublicationCompletion
public import HydraFoundationProof.WP
import HydraStoreNixLaws.RealizationRefinement.Invocation
import all HydraStoreNixLaws.RealizationRefinement.Invocation
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraStore.PublicationSelection
import all HydraStoreNixLaws.NamedReceipt
import Std.Data.TreeMap.Lemmas
import Mathlib.Data.Set.Lattice.Indexed

namespace Hydra.Store.PublicationRefinement

open Capabilities PublicationEvidence JobPublication

/-- An exact output requires both its reported path and its resolved NAR
identity in the same origin table. -/
public theorem exactView_output (observed : Realization.Observations) (origin : Table)
    (drv name : String) :
    (exactView observed origin).outputs.output drv name =
      (observed.interpretation.output drv name).bind (resolve origin) := by
  cases entry : observed.interpretation drv <;>
    simp [exactView, Hydra.Realization.Interpretation.output_eq, entry]

/-- An exact selection's identity for each requested name is the one at its
terminal report's path in the fixed origin table. -/
public theorem Selected.output_origin {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin) (name : request.names) :
    resolve origin.table (selected.result.output name).path = some (selected.result.output name) := by
  have supplies := (Request.select_eq_some_iff.mp selected.checked).2 name; rw [exactView_output] at supplies
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp supplies; rwa [resolve_path found]

/-- A passing comparison preserves the complete metadata of each receiving
address, including its reference addresses. -/
public theorem agreesOnRows_lookup {origin destination : Table}
    (checked : agreesOnRows origin destination = true) {path : String} {metadata : Metadata}
    (found : destination[path]? = some metadata) : origin[path]? = some metadata :=
  of_decide_eq_true ((List.all_eq_true.mp checked) (path, metadata)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found))

/-- A passing receiving capture establishes a usable closure for all selected
artifacts together in one coherent destination observation. -/
public theorem checkDestination_usable {request : Request String String} {transcript : Realization.ChainObservation}
    {origin : Receipt} (selected : Selected request transcript origin) {expected : Scope} {selector : String}
    {receiving : Receipt} {observation : DestinationObservation Artifact String}
    (checked : checkDestination selected expected selector receiving = true)
    (coherent : Coherent receiving.table observation.references observation.resolve observation.accepted) :
    AddressedClosure.usable observation.references observation.resolve observation.accepted
      (Set.range selected.result.output) := by
  have roots : receiving.roots.toList.toFinset = selected.result.roots := by
    simp only [checkDestination, Bool.and_eq_true, decide_eq_true_eq] at checked; exact checked.1.2
  convert receiving.usable coherent using 1; rw [← selected.result.coe_roots, ← roots]; ext; simp

/-- A passing capture preserves the expected scope and its origin metadata.
The operator's configuration binds the logical destination to its selector. -/
public theorem checkDestination_scope {request : Request String String} {transcript : Realization.ChainObservation}
    {origin : Receipt} (selected : Selected request transcript origin) {expected : Scope} {selector : String}
    {receiving : Receipt} (checked : checkDestination selected expected selector receiving = true) :
    receiving.scope.destination = expected.destination ∧ receiving.scope.observation = expected.observation ∧
    receiving.scope.storeDir = expected.storeDir ∧ receiving.selector = selector ∧
    agreesOnRows origin.table receiving.table = true := by
  simp only [checkDestination, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked; tauto

section
variable {Fact Invocation Id Key Provenance JobName Job Diagnostic : Type*}
  {request : Request String String} {transcript : Realization.ChainObservation} {origin : Receipt}
  (selected : Selected request transcript origin)
  (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
  {invocation : Invocation} {name : JobName} {source : Evaluation.InputObservation Id Key Provenance} {job : Job}
  (member : history.lookup invocation name = some (source, job)) (root : Job → String) (requested : request.root = root job)
  (allowed : Evaluation.InputObservation Id Key Provenance → Job →
    Demand Fact (Hydra.Realization.Interpretation String String Artifact)) (facts : Set Fact)
  (admitted : (exactView transcript.observed origin.table).outputs ∈ allowed source job facts)
  (classify : Artifact → Option String)
  (classified : ∀ artifact drv, (exactView transcript.observed origin.table).asDerivation artifact = some drv → classify artifact = some drv)
include member requested admitted classified

/-- One admissible answer at the historical job, before any transfer.
All its output names refer to the same terminal derivation. -/
public theorem Selected.cited_realization :
    (source, selected.result.output) ∈ citedResults history invocation name
      (fun source job => Hydra.Realization.admissibleResults (allowed source job) classify
        (root job) request.chain request.names) facts := by
  obtain ⟨reach, supplied⟩ := Request.select_eq_some_iff.mp selected.checked
  have reached := (exactView transcript.observed origin.table).resolveChain_of_classified classify classified reach
  rw [requested] at reached; exact ⟨job, member, _, admitted, selected.result.terminal, reached, supplied⟩

/-- A selected Nix transcript and a matching receiving capture establish a
published answer for a historical job. The caller supplies the resolution
of the reported job, the acceptance policy for the exact origin view, and
the correspondence of the receiving capture to one store observation. -/
public theorem Selected.cited_publication {expected : Scope} {selector : String} {receiving : Receipt}
    {observation : DestinationObservation Artifact String}
    (checked : checkDestination selected expected selector receiving = true)
    (coherent : Coherent receiving.table observation.references observation.resolve observation.accepted) :
    (source, selected.result.output) ∈ citedResults history invocation name
      (fun source job => directResults (allowed source job) classify (root job)
        request.chain request.names observation) facts :=
  let ⟨cited, lookup, answer⟩ := selected.cited_realization history member root requested allowed facts admitted classify classified
  ⟨cited, lookup, answer, checkDestination_usable selected checked coherent⟩
end

/-- The union of worker selections supplies precisely the named paths
of this single joint selection. The origin supplies artifact identity,
which the individual path reports cannot establish. -/
public theorem Selected.coordinated {request : Request String String} {transcript : Realization.ChainObservation}
    {origin : Receipt} (selected : Selected request transcript origin) {calls : List Realization.Bundle} {names : List String}
    (demand : ∀ name, name ∈ names ↔ name ∈ request.names)
    (checked : transcript.terminal.checkDemand names calls = true) :
    ∀ name : request.names, ∀ path, (∃ worker ∈ calls, (name.val, path) ∈ worker.outputs) ↔ path = (selected.result.output name).path := by
  obtain ⟨agree, covered⟩ := Realization.Bundle.checkDemand_iff.mp checked
  intro name path; have exactPath := selected.terminalOutputs name
  refine ⟨fun ⟨worker, _, seen⟩ => Option.some.inj (((agree worker ‹_›).2.2.2.1 _ _ seen).2.symm.trans exactPath), ?_⟩
  rintro rfl; obtain ⟨worker, included, found⟩ := covered _ ((demand _).mpr name.property)
  obtain ⟨_, read⟩ := Option.isSome_iff_exists.mp found; have seen := Realization.Bundle.output_mem read
  exact ⟨worker, included, Option.some.inj (((agree worker included).2.2.2.1 _ _ seen).2.symm.trans exactPath) ▸ seen⟩

section

open Hydra.Agent.NixInvocation Hydra.Realization Hydra.Realization.Acceptance Hydra.WP Std.WP

variable {nix dir : System.FilePath} {source target : Nix.Client} {job : Hydra.Evaluator.Iets.Job}
  {name terminal : String} {additional : List String} {s t a b : World}
  {result : Realization.GeneratedResult} {rows : List TraceRow}
  {request : Request String String} {origin : Receipt} {selected : Selected request result.chain origin}

/-- A successful audit of a generated invocation checked the original
demand against one query response from the same target selector. -/
public theorem auditGenerated_calls
    (run : Generated nix source target dir job name terminal s t result additional)
    (audit : auditGenerated nix result selected a = .ok rows b) :
    request.root = job.drvPath ∧ request.chain = [name] ∧
    ∃ same : (terminal :: additional).toFinset = request.names,
      rows.Perm (selected.traceRows name (terminal :: additional) same) ∧
      ∃ reply, IO.Process.output (traceCommand nix target job.drvPath name (terminal :: additional))
        none a = .ok reply b ∧ reply.exitCode = 0 ∧ readTrace dir reply.stdout = .ok rows := by
  obtain ⟨_, _, _, _, producer, _, _, _, _, _, _, _, _, output, _, _, requested, _⟩ := run
  obtain ⟨root, client, store, _⟩ := producer.selection; apply Triple.of_ok audit; unfold auditGenerated Selected.checkTrace
  simp only [root, client, store, output, requested]; set_option experimental.vcgen true in vcgen <;> simp_all [beq_iff_eq]
  obtain ⟨_, _, same, _⟩ := ‹request.root = _ ∧ _›; exact same

/-- Recover the exact intermediate artifact and every named terminal
artifact at the origin. The trace supplies addresses only. -/
public theorem auditGenerated_bindings
    (run : Generated nix source target dir job name terminal s t result additional)
    (audit : auditGenerated nix result selected a = .ok rows b) :
    ∃ child, resolve origin.table selected.result.terminal = some child ∧
      (exactView result.chain.observed origin.table).outputs.output request.root name = some child ∧
      TraceRow.named request.root name child.path ∈ rows ∧
      ∀ n : request.names, resolve origin.table (selected.result.output n).path =
        some (selected.result.output n) ∧ TraceRow.named child.path n (selected.result.output n).path ∈ rows := by
  obtain ⟨root, chain, same, perm, _⟩ := auditGenerated_calls run audit
  obtain ⟨_, _, _, _, producer, output, _, _, _, _, _, _, _, _, accepted, _⟩ := run
  have reported := (Interpretation.extends_iff ..).mp (Realization.observeGeneratedChain_sound accepted).1 _ _ _
    ((result.producer.interpretation_output_iff ..).mpr ⟨rfl, output⟩)
  rw [producer.selection.1, ← root, ← selected.terminal] at reported
  obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.mp (by simpa [chain, Interpretation.resolveChain_cons] using (Request.select_eq_some_iff.mp selected.checked).1)
  obtain ⟨child, produced, _⟩ := Option.bind_eq_some_iff.mp first
  have resolved := produced; rw [exactView_output, reported, Option.bind_some] at resolved
  refine ⟨child, resolved, produced, by rw [resolve_path resolved, perm.mem_iff]; exact List.mem_cons_self, fun n => ⟨selected.output_origin n, ?_⟩⟩
  rw [resolve_path resolved, perm.mem_iff]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨(n.val, (selected.result.output n).path), List.mem_map.mpr ⟨⟨n.val, List.mem_toFinset.mp (same.symm ▸ n.property)⟩, List.mem_attach .., rfl⟩, rfl⟩))

/-- An external interpretation need agree only on the named trace rows,
and the classifier need identify only the generated artifact. The report
and trace themselves settle none of the acceptance policy. -/
public theorem auditGenerated_accepted_iff {I P : Type*}
    (run : Generated nix source target dir job name terminal s t result additional)
    (audit : auditGenerated nix result selected a = .ok rows b)
    (policy : Policy (Evidence I String String Artifact P)) (input : I) (e : Evidence I String String Artifact P)
    (agrees : ∀ drv output path, TraceRow.named drv output path ∈ rows → e.interpretation.output drv output = resolve origin.table path)
    (classify : Artifact → Option String)
    (generated : ∀ child, resolve origin.table selected.result.terminal = some child → classify child = some selected.result.terminal) :
    selected.result.output ∈ admissibleResults (allowed policy input job.drvPath)
      classify job.drvPath request.chain request.names {e} ↔ Accepts policy input job.drvPath e := by
  obtain ⟨root, chain, _⟩ := auditGenerated_calls run audit; obtain ⟨child, found, _, link, outputs⟩ := auditGenerated_bindings run audit
  have first := agrees _ _ _ link; rw [root, resolve_path found, found] at first; rw [answer_iff]
  refine ⟨fun ⟨_, m, acc, _⟩ => Set.mem_singleton_iff.mp m ▸ acc, fun acc => ⟨e, rfl, acc, selected.result.terminal,
    by simp only [chain, Interpretation.resolveChain_cons, first, Option.bind_some, generated child found, Interpretation.resolveChain_nil],
    fun n => by obtain ⟨resolved, present⟩ := outputs n; rw [resolve_path found] at present; exact (agrees _ _ _ present).trans resolved⟩⟩

end

/-! ## From checked Nix receipts to job output transfer -/

/-- Equal metadata, as checked for a named receipt, suffices for the
one-sided comparison used by the general selection adapter. -/
public theorem agreesOnRows_of_sameMetadata {origin receiving : Table}
    (same : sameMetadata origin receiving = true) : agreesOnRows origin receiving = true :=
  List.all_eq_true.mpr fun ⟨_, _⟩ found => decide_eq_true
    ((sameMetadata_lookup same).trans (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found))

/-- A checked receipt and row comparison justify an address-total transfer
between coherent views. Only the receiving selection needs to be closed. -/
public theorem transfer_of_receipt {origin : Table} (receiving : Receipt) {worker receiver : DestinationObservation Artifact String}
    (same : agreesOnRows origin receiving.table = true) (source : Coherent origin worker.references worker.resolve worker.accepted)
    (target : Coherent receiving.table receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver {a | a ∈ receiving.roots} := by
  let paired : Set Artifact := {a | a ∈ receiver.accepted ∧ worker.references a = receiver.references a ∧
    worker.resolve a.path = some a ∧ receiver.resolve a.path = some a}
  have certified : Coherent receiving.table worker.references (resolve receiving.table) paired := fun p m row => by
    have left := source (agreesOnRows_lookup same row); have right := target row
    exact ⟨by simp [resolve, row], ⟨right.2.1, left.2.2.trans right.2.2.symm, left.1, right.1⟩, left.2.2⟩
  obtain ⟨objects, covered, rows, closed⟩ := (AddressedClosure.usable_iff_exists_closed_subset ..).mp (checkClosure_sound receiving.checked certified)
  refine ⟨objects, covered, fun _ hx => (rows hx).1, fun x hx => ⟨(rows hx).2.1, fun p req => ?_⟩⟩
  obtain ⟨y, hy, resolved⟩ := closed hx req; exact ⟨y, hy, resolve_path resolved ▸ (rows hy).2.2⟩

/-- A fresh confirmation of a named worker claim transfers its one exact
root. The caller authenticates the worker claim and identifies the two
observations. A later time requires its own coherent receiving evidence. -/
public theorem named_receipt_transfer {claim : NamedReceipt.Claim} (confirmation : NamedReceipt.Confirmed claim)
    {worker receiver : DestinationObservation Artifact String} (source : Coherent claim.table worker.references worker.resolve worker.accepted)
    (target : Coherent confirmation.retained.observation.table receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver {claim.root} := by
  convert transfer_of_receipt confirmation.retained.observation (agreesOnRows_of_sameMetadata confirmation.exactMetadata) source target using 1
  rw [confirmation.roots]; ext; simp

private theorem resolves_in_view {table : Table} {view : DestinationObservation Artifact String} {x : Artifact}
    (coherent : Coherent table view.references view.resolve view.accepted) (resolved : resolve table x.path = some x) :
    view.resolve x.path = some x := by
  obtain ⟨row, found, eq⟩ := Option.map_eq_some_iff.mp resolved; exact (coherent found).1.trans (congrArg some eq)

/-- At one worker observation the selected output and a named receipt for
its path must designate the same exact artifact. At one receiving observation
the confirmations together transfer the selected answer. Both observations
and the attribution of each claim to a name are supplied by the caller. -/
public theorem Selected.named_transfer {request : Capabilities.Request String String} {transcript : Realization.ChainObservation}
    {origin : Receipt} (selected : Selected request transcript origin) {worker receiver : DestinationObservation Artifact String}
    (source : Coherent origin.table worker.references worker.resolve worker.accepted)
    (confirmed : ∀ i, ∃ (claim : NamedReceipt.Claim) (result : NamedReceipt.Confirmed claim),
      claim.root.path = (selected.result.output i).path ∧ Coherent claim.table worker.references worker.resolve worker.accepted ∧
      Coherent result.retained.observation.table receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver (Set.range selected.result.output) := by
  apply (Transfer.range_iff _).mpr; intro i
  obtain ⟨claim, result, path, atWorker, atReceiver⟩ := confirmed i
  have checked := claim.checked; simp only [checkClosure, Bool.and_eq_true] at checked
  have root : resolve claim.table claim.root.path = some claim.root :=
    of_decide_eq_true (Array.all_eq_true.mp checked.1.2 0 (by simp))
  have exactRoot : claim.root = selected.result.output i := Option.some.inj <| by
    rw [← resolves_in_view atWorker root, path, resolves_in_view source (selected.output_origin i)]
  exact exactRoot ▸ named_receipt_transfer result atWorker atReceiver

/-- Interpret a binding's recorded rows as a graph of exact artifacts.
Membership here describes a certificate, not current store availability. -/
@[expose] public def recordedView (table : Table) : DestinationObservation Artifact String where
  references source := {address | ∃ row, table[source.path]? = some row ∧
    row.artifact source.path = source ∧ address ∈ row.references}
  resolve := resolve table
  accepted := {a | resolve table a.path = some a}

private theorem recorded_coherent (table : Table) :
    Coherent table (recordedView table).references (recordedView table).resolve
      (recordedView table).accepted := fun path row found => by
  simp [recordedView, resolve, Metadata.artifact, found]

open Availability

/-- Even a root with no incoming edges resolves at its own path. A coherent
confirmation preserves every reachable direct reference set. The comparison
is with the recorded claim, without a live worker premise. -/
public theorem named_receipt_graph {claim : NamedReceipt.Claim}
    (confirmation : NamedReceipt.Confirmed claim)
    {receiver : DestinationObservation Artifact String}
    (target : Coherent confirmation.retained.observation.table
      receiver.references receiver.resolve receiver.accepted) :
    let recorded := recordedView claim.table
    let reachable := referenceClosure recorded.resolved.refersTo {claim.root}
    referenceClosure receiver.resolved.refersTo {claim.root} = reachable ∧
      reachable ⊆ receiver.accepted ∧
      Set.EqOn (fun x => receiver.resolve x.path) some reachable ∧
      Set.EqOn receiver.references recorded.references reachable := by
  intro recorded reachable; have source := recorded_coherent claim.table
  have exactGraph := (named_receipt_transfer confirmation source target).exact.2
  have rows := (named_receipt_transfer confirmation source (recorded_coherent confirmation.retained.observation.table)).exact.2.2
  have matched (x : Artifact) (hx : x ∈ reachable) : receiver.resolve x.path = some x ∧ receiver.references x = recorded.references x := by
    obtain ⟨row, present, identity⟩ := Option.map_eq_some_iff.mp (rows hx)
    have current := target present; have original := source ((confirmation.metadata_eq x.path).trans present)
    exact ⟨current.1.trans (congrArg some identity), identity ▸ current.2.2.trans original.2.2.symm⟩
  exact ⟨exactGraph.1, exactGraph.2, fun x hx => (matched x hx).1, fun x hx => (matched x hx).2⟩

/-- A transfer alone need not register a root. There may be no incoming
edge to constrain the lookup, even when the receiver accepts the artifact. -/
public theorem transfer_without_root_lookup (root : Artifact) :
    ∃ worker receiver : DestinationObservation Artifact String,
      worker.resolve root.path = some root ∧ Transfer worker receiver {root} ∧
      receiver.resolve root.path = none :=
  let worker : DestinationObservation Artifact String :=
    ⟨fun _ => ∅, fun p => if p = root.path then some root else none, {root}⟩
  ⟨worker, {worker with resolve := fun _ => none}, by simp [worker],
    ⟨{root}, Set.Subset.rfl, Set.Subset.rfl, fun _ _ => ⟨rfl, fun _ h => False.elim h⟩⟩, rfl⟩

/-- A coherent receiving observation and the original binding agree on
everything reachable from the retained roots. The table can contain other
closed components that are unreachable from those roots. -/
public theorem retained_closure (pin : Retention.Retained)
    {view : DestinationObservation Artifact String}
    (coherent : Coherent pin.observation.table view.references view.resolve view.accepted) :
    let roots := {a | a ∈ pin.observation.roots}
    referenceClosure view.resolved.refersTo roots =
      referenceClosure (recordedView pin.original).resolved.refersTo roots ∧
    referenceClosure (recordedView pin.original).resolved.refersTo roots ⊆ view.accepted :=
  (transfer_of_receipt pin.observation (agreesOnRows_of_sameMetadata pin.exactMetadata)
    (recorded_coherent pin.original) coherent).exact.2

/-- At a single coherent view, the roots of every active hold survive
an availability loss exactly when that loss misses all their recorded
reachable artifacts. The caller supplies the active holds at the effect,
including any admitted after another binding was retired. -/
public theorem retained_after_collection_iff {Hold : Type*} (pins : Hold → Retention.Retained)
    (active : Set Hold) {view : DestinationObservation Artifact String}
    (coherent : ∀ i ∈ active, Coherent (pins i).observation.table
      view.references view.resolve view.accepted) (lost : Set Artifact) :
    let roots : SetRel Hold Artifact := {p | p.2 ∈ (pins p.1).observation.roots}
    usable view.resolved.refersTo (view.accepted \ lost) (roots.image active) ↔
      Disjoint (⋃ i ∈ active, referenceClosure (recordedView (pins i).original).resolved.refersTo
        {a | a ∈ (pins i).observation.roots}) lost := by
  intro roots; rw [RetentionRelease.usable_after_collection_iff, RetentionRelease.protects_image, usable_iff]
  have joint : referenceClosure view.resolved.refersTo (roots.image active) =
      ⋃ i ∈ active, referenceClosure (recordedView (pins i).original).resolved.refersTo {a | a ∈ (pins i).observation.roots} := by
    rw [← RetentionRelease.protects_image, SetRel.image_eq_biUnion]; refine Set.iUnion₂_congr fun i hold => ?_
    rw [← (retained_closure (pins i) (coherent i hold)).1]
    simpa [SetRel.image_eq_biUnion, roots] using RetentionRelease.protects_image view.resolved.refersTo roots {i}
  rw [joint, and_iff_right]; exact Set.iUnion₂_subset fun i hold => (retained_closure (pins i) (coherent i hold)).2

end Hydra.Store.PublicationRefinement

/-! ## Rechecking a receiving store after a lost reply -/

namespace Hydra.Store.PublicationRecovery

open Capabilities PublicationEvidence PublicationRefinement

/-- Compare a fresh observation with the expected operation and its receiving
capture. Compare the original receiving rows, since an origin may also
contain intermediate derivations. Check only the paths of the selected
roots here. The two closure checks determine their exact NAR identities. -/
public def checkRecovery (previous : Receipt) (key : String) (reference : ByteArray) (tag : String) (pin : Retention.Retained) : Bool :=
  decide (pin.handle.key = key ∧ pin.handle.reference = reference ∧ pin.handle.destination = previous.scope.destination ∧
    pin.observation.scope.destination = previous.scope.destination ∧ pin.observation.scope.observation = tag ∧
    pin.observation.scope.storeDir = previous.scope.storeDir ∧ pin.observation.selector = previous.selector ∧
    pin.observation.roots.map Artifact.path = previous.roots.map Artifact.path ∧ sameMetadata previous.table pin.original = true)

private theorem root_resolves (receipt : Receipt) {root : Artifact} (member : root ∈ receipt.roots) :
    resolve receipt.table root.path = some root := by
  have checked := receipt.checked; simp only [checkClosure, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at checked
  exact of_decide_eq_true (checked.1.2 root member)

private theorem roots_eq (live previous : Receipt) (paths : live.roots.map Artifact.path = previous.roots.map Artifact.path)
    (rows : live.table.toList = previous.table.toList) : live.roots = previous.roots := by
  refine Array.ext (by simpa using congrArg Array.size paths) fun i left right => Option.some.inj ?_
  have path : live.roots[i].path = previous.roots[i].path := by
    simpa [Array.getElem?_eq_getElem left, Array.getElem?_eq_getElem right] using congrArg (fun a => a[i]?) paths
  rw [← root_resolves live (Array.getElem_mem left), ← root_resolves previous (Array.getElem_mem right), path]
  unfold resolve; rw [sameMetadata_lookup (first := live.table) (second := previous.table) (decide_eq_true rows)]

variable {request : Request String String} {transcript : Realization.ChainObservation}
  {origin previous : Receipt} {expected : Scope} {selector key tag : String} {reference : ByteArray} {pin : Retention.Retained}

/-- An exact recovered reference and matching receiving metadata suffice to
rerun the destination check on the original selection. Only the observation
label changes. The tag identifies the requested view, without asserting
when that observation occurred. -/
public theorem checkRecovery_destination (selected : Selected request transcript origin)
    (historical : checkDestination selected expected selector previous = true) (recovered : checkRecovery previous key reference tag pin = true) :
    pin.handle.key = key ∧ pin.handle.reference = reference ∧ pin.handle.destination = expected.destination ∧
    checkDestination selected { expected with observation := tag } selector pin.observation = true := by
  obtain ⟨bound, exactRef, owner, destination, observation, directory, store, paths, metadata⟩ := of_decide_eq_true recovered
  have rows : pin.observation.table.toList = previous.table.toList := ((of_decide_eq_true metadata).trans (of_decide_eq_true pin.exactMetadata)).symm
  have roots := roots_eq _ _ paths rows; refine ⟨bound, exactRef, owner.trans (checkDestination_scope selected historical).1, ?_⟩
  simp only [checkDestination, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, agreesOnRows, roots, rows, destination, observation, directory, store] at historical ⊢; tauto

/-- At a coherent observation of the recovered pin, the exact selected
roots survive a loss of availability precisely when the loss misses their
joint dependency closure. Declarations and resolutions stay fixed. Extra
rows in the receiving certificate need not survive. This criterion concerns
the receiver alone, independently of the origin's current availability. -/
public theorem usable_after_collection_iff (selected : Selected request transcript origin)
    (historical : checkDestination selected expected selector previous = true)
    (recovered : checkRecovery previous key reference tag pin = true)
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent pin.observation.table view.references view.resolve view.accepted) (collected : Set Artifact) :
    AddressedClosure.usable view.references view.resolve (view.accepted \ collected) (Set.range selected.result.output) ↔
    Disjoint (Availability.referenceClosure
      (fun source target => ∃ address ∈ view.references source, view.resolve address = some target)
      (Set.range selected.result.output)) collected := by
  have checked := (checkRecovery_destination selected historical recovered).2.2.2
  have usable := checkDestination_usable selected (observation := view) checked coherent
  let edges := fun source target => ∃ address ∈ view.references source, view.resolve address = some target
  have criterion := fun accepted => AddressedClosure.usable_iff_resolved_usable_and_total
    view.references view.resolve accepted (Set.range selected.result.output) edges (fun _ _ => Iff.rfl)
  obtain ⟨present, total⟩ := (criterion _).mp usable; rw [criterion, Availability.usable_iff, Set.subset_sdiff]
  exact ⟨fun reached => reached.1.2, fun disjoint => ⟨⟨(Availability.usable_iff ..).mp present, disjoint⟩, total⟩⟩

/-- Even a successful recheck permits a gap in availability. With the
same declarations and resolutions throughout, both receiving tables can
be coherent at their respective endpoints and all roots can be usable at
both endpoints, while even a single requested root fails in between. -/
public theorem endpoint_checks_allow_gap
    (recovered : checkRecovery previous key reference tag pin = true)
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent pin.observation.table view.references view.resolve view.accepted) :
    ∃ accepted : ℕ → Set Artifact,
      accepted 0 = view.accepted ∧ accepted 2 = view.accepted ∧
      Coherent previous.table view.references view.resolve (accepted 0) ∧
      Coherent pin.observation.table view.references view.resolve (accepted 2) ∧
      ¬ ∀ t ∈ Set.Icc 0 2, AddressedClosure.usable view.references view.resolve
        (accepted t) {root | root ∈ pin.observation.roots} := by
  obtain ⟨_, _, _, _, _, _, _, _, metadata⟩ := of_decide_eq_true recovered
  refine ⟨fun t => if t = 1 then ∅ else view.accepted, rfl, rfl, fun _ _ found => ?_, coherent, fun continuous => ?_⟩
  · rw [sameMetadata_lookup metadata, pin.metadata_eq] at found; exact coherent found
  · obtain ⟨_, roots, accepted, _⟩ := (AddressedClosure.usable_iff_exists_closed_subset ..).mp (continuous 1 ⟨by decide, by decide⟩)
    have nonempty : pin.observation.roots ≠ #[] := fun empty => by have checked := pin.observation.checked; simp [checkClosure, empty] at checked
    exact accepted (roots (Array.exists_mem_of_ne_empty _ nonempty).choose_spec)

end Hydra.Store.PublicationRecovery

namespace Hydra.Store.Retention

open PublicationEvidence
open Hydra.WP Std.WP

section

variable {s u v t : World} {registry : Registry} {key : String} {retained : Retained}
  {handoff : IO Unit}

@[spec]
private theorem Spec.withLock {α : Type} (registry : Registry) (act : IO α)
    (post : α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (registry.withLock act)
      (wp (IO.FS.Handle.mk (registry.directory / ".lock") .append)
        (fun lock => wp (IO.FS.Handle.lock lock)
          (fun _ => wp (tryFinally' act (fun _ => IO.FS.Handle.unlock lock)) (fun p => post p.1) eposts)
          eposts)
        eposts)
      post eposts := by
  unfold Registry.withLock; rw [IO.FS.withFile_eq]
  exact Triple.bind _ _ _ (Triple.intro fun _ h => h) fun lock =>
    Triple.bind _ _ _ (Triple.intro fun _ h => h) fun _ =>
      Spec.tryFinally act (IO.FS.Handle.unlock lock) post eposts

@[spec]
public theorem Spec.absentOr {α : Type} (act : IO α)
    (post : Option α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (Retention.absentOr act)
      (fun s =>
        (∀ a t, act s = .ok a t → post (some a) t) ∧
        (∀ name code detail t, act s = .error (.noFileOrDirectory name code detail) t → post none t) ∧
        (∀ e t, (∀ name code detail, e ≠ IO.Error.noFileOrDirectory name code detail) →
          act s = .error e t → eposts e t))
      post eposts := by
  have hthrow {β γ : Type} (e : β) (u : World) : (throw e : ExceptT β IO γ) u = (pure (Except.error e) : IO _) u := rfl
  unfold Retention.absentOr; set_option experimental.vcgen true in vcgen <;> simp only [hthrow, EIO.pure_ok_iff] at *
  all_goals try exact False.elim (EIO.pure_error_absurd (by assumption))
  all_goals rename_i hpair; rcases hpair with ⟨rfl, rfl⟩; simp_all [EIO.pure_eq]

@[spec]
private theorem Spec.checkHandle (registry : Registry) (handle : Handle)
    (post : PUnit → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (registry.checkHandle handle)
      (fun s =>
        (∀ u, registry.checkHandle handle s = .ok () u →
          u = s →
          validKey handle.key = true →
          handle.destination = registry.destination →
          handle.directory = registry.directory.toString → post () u) ∧
        (∀ e u, registry.checkHandle handle s = .error e u → eposts e u))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_; rw [EIO.wp_apply_eq]
  match hc : registry.checkHandle handle s with
  | .error e u => exact herr e u hc
  | .ok () u =>
    have h : validKey handle.key = true ∧ handle.destination = registry.destination ∧ handle.directory = registry.directory.toString ∧ u = s := by
      apply Triple.of_ok hc; unfold Registry.checkHandle requireKey; set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, beq_iff_eq]
    exact hok u hc h.2.2.2 h.1 h.2.1 h.2.2.1

@[spec]
private theorem Spec.readForHandle (registry : Registry) (handle : Handle)
    (post : Option Binding → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (readForHandle registry handle)
      (fun s =>
        (∀ binding t, readForHandle registry handle s = .ok (some binding) t →
          readBinding registry handle.key s = .ok (some binding) t → binding.handle = handle → post (some binding) t) ∧
        (∀ current t, readForHandle registry handle s = .ok none t →
          readBinding registry handle.key s = .ok current t → (∀ binding, current = some binding → binding.handle ≠ handle) → post none t) ∧
        (∀ e t, readForHandle registry handle s = .error e t → eposts e t))
      post eposts := by
  refine Triple.intro fun s ⟨hsome, hnone, herr⟩ => ?_; rw [EIO.wp_apply_eq]
  cases hr : Retention.readForHandle registry handle s with
  | error e t => exact herr e t hr
  | ok res t =>
    have hrb := hr; unfold Retention.readForHandle at hrb; obtain ⟨current, w, original, done⟩ := EIO.bind_ok hrb; obtain ⟨selected, hw⟩ := EIO.pure_ok done; subst hw
    cases res with
    | some binding => obtain ⟨rfl, identity⟩ := Option.filter_eq_some_iff.mp selected; exact hsome binding w hr original (beq_iff_eq.mp identity)
    | none => exact hnone current w hr original (by simpa using Option.filter_eq_none_iff.mp selected)

@[spec]
public theorem Spec.writeRecord (path : System.FilePath) (contents : String)
    (post : PUnit → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (Retention.writeRecord path contents)
      (fun s =>
        (∀ u t,
          Retention.writeRecord path contents s = .ok () t →
          IO.FS.writeFile (System.FilePath.mk (path.toString ++ ".new")) contents s = .ok () u →
          IO.FS.rename (System.FilePath.mk (path.toString ++ ".new")) path u = .ok () t →
          post () t) ∧
        (∀ e t, Retention.writeRecord path contents s = .error e t → eposts e t))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_; rw [EIO.wp_apply_eq]
  match hw : Retention.writeRecord path contents s with
  | .error e t => exact herr e t hw
  | .ok () t => have hwr := hw; unfold Retention.writeRecord at hwr; obtain ⟨_, u, wrote, renamed⟩ := EIO.bind_ok hwr; exact hok u t hw wrote renamed

/-- A cooperating lock encloses the immutable binding check, absence of
a release marker, observation of all registered roots and the handoff. -/
public def GuardedBy (registry : Registry) (key : String) (retained : Retained) (handoff : World → World → Prop) (s t : World) : Prop :=
  ∃ lock start u v w x y z a binding,
    registry.checkHandle retained.handle s = .ok () start ∧ IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧ readBinding registry retained.handle.key v = .ok (some binding) w ∧
    binding.handle = retained.handle ∧ released registry key w = .ok false x ∧ binding.roots x = .ok retained.observation.roots y ∧
    sameMetadata binding.table retained.original = true ∧ rootsRegistered registry binding y = .ok true z ∧ handoff z a ∧ lock.unlock a = .ok () t

/-- Keep the same locked interval while interpreting the protected handoff. -/
public theorem GuardedBy.map {f g : World → World → Prop}
    (guard : GuardedBy registry key retained f s t) (interpret : ∀ a b, f a b → g a b) :
    GuardedBy registry key retained g s t :=
  let ⟨l, st, u, v, w, x, y, z, a, b, c, o, e, r, h, rel, rts, tbl, reg, body, lv⟩ := guard
  ⟨l, st, u, v, w, x, y, z, a, b, c, o, e, r, h, rel, rts, tbl, reg, interpret z a body, lv⟩

/-- Specialize the protected interval to a successful handoff call. -/
public def Guarded (registry : Registry) (key : String) (retained : Retained)
    (handoff : IO Unit) (s t : World) : Prop :=
  GuardedBy registry key retained (fun z a => handoff z = .ok () a) s t

/-- A successful handoff takes place after checking the current binding.
Continued protection after unlock and physical exclusion are separate premises. -/
public theorem Registry.withRetained_guarded
    (ok : registry.withRetained key retained handoff s = .ok () t) :
    retained.handle.key = key ∧ Guarded registry key retained handoff s t := by
  apply Triple.of_ok ok; unfold Registry.withRetained; set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, beq_iff_eq]
  cases ‹PUnit›; cases ‹PUnit›; obtain ⟨⟨_, htable⟩, _⟩ := ‹(_ = _ ∧ _) ∧ _›; unfold Guarded GuardedBy; rw [‹retained.handle.key = key›]
  exact ⟨_, s, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, htable, ‹_›, ‹_›, ‹_›⟩

/-- Acquire a shared use lock inside the exact retention guard. The
directory unlock precedes the action. Only this key stays protected. -/
public def UsedBy (registry : Registry) (key : String) (retained : Retained)
    (action : World → World → Prop) (s t : World) : Prop :=
  ∃ lock u v w x,
    requireKey key s = .ok () u ∧
    IO.FS.Handle.mk (registry.usePath key) .append u = .ok lock v ∧
    GuardedBy registry key retained (fun a b => lock.tryLock false a = .ok true b) v w ∧
    action w x ∧ lock.unlock x = .ok () t

/-- Invert successful use through the two ordered locks. Physical exclusion
requires cooperating releasers and stable files for both locks. -/
public theorem Registry.withUse_checked {α : Type} {action : IO α} {result : α}
    (ok : registry.withUse key retained action s = .ok result t) :
    retained.handle.key = key ∧
    UsedBy registry key retained (fun a b => action a = .ok result b) s t := by
  apply Triple.of_ok ok; unfold withUse beginUse; rw [IO.FS.withFile_eq]; set_option experimental.vcgen true in vcgen <;> simp_all
  · exact (withRetained_guarded ‹Registry.withRetained _ _ _ _ _ = _›).1
  · cases ‹PUnit›; cases ‹PUnit›; obtain ⟨_, guard⟩ := withRetained_guarded ‹Registry.withRetained _ _ _ _ _ = _›
    exact ⟨_, _, _, _, _, ‹requireKey _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›,
      GuardedBy.map guard fun _ _ h => by apply Triple.of_ok h; set_option experimental.vcgen true in vcgen; simp_all, ‹action _ = _›, ‹IO.FS.Handle.unlock _ _ = _›⟩

/-- Keep the same locked interval while interpreting the protected action. -/
public theorem UsedBy.map {f g : World → World → Prop}
    (use : UsedBy registry key retained f s t) (interpret : ∀ a b, f a b → g a b) :
    UsedBy registry key retained g s t :=
  let ⟨l, u, v, w, x, valid, opened, checked, body, leave⟩ := use
  ⟨l, u, v, w, x, valid, opened, checked, interpret w x body, leave⟩

public def Attached (registry : Registry) (retained : Retained) (attachment : String)
    (handoff : IO Unit) (z a : World) : Prop :=
  ∃ binding b,
      readBinding registry retained.handle.key z = .ok (some binding) b ∧
      binding.handle = retained.handle ∧ binding.attachment? = some attachment ∧
      binding.family? = none ∧ handoff b = .ok () a

/-- The same protected interval checks the ordered roots, the exact
ordinary attachment and the full reference before invoking the handoff. -/
public theorem Registry.withAttached_guarded {expected attachment}
    (ok : registry.withAttached key retained expected attachment handoff s = .ok () t) :
    retained.handle.key = key ∧ retained.observation.roots = expected ∧
    GuardedBy registry key retained (Attached registry retained attachment handoff) s t := by
  unfold Registry.withAttached at ok; dsimp +zetaHave only at ok; split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
  rename_i exactRoots; obtain ⟨same, guard⟩ := Registry.withRetained_guarded ok
  refine ⟨same, exactRoots, GuardedBy.map guard fun _ _ h => ?_⟩; apply Triple.of_ok h; set_option experimental.vcgen true in (vcgen; simp_all)
  cases ‹PUnit›; rename_i hattach _ _; unfold Attached; rw [same]; exact ⟨_, _, ‹readBinding _ _ _ = _›, ‹Binding.handle _ = _›, hattach.1, hattach.2, ‹handoff _ = _›⟩

/-- The release capability belongs to the registry provisioned with the
given client and namespace. This says nothing about physical identity. -/
public def ReleaseAuthority.Provisioned (authority : ReleaseAuthority) (registry : Registry)
    (client : Nix.Client) (storeDir : System.FilePath) (destination : String) : Prop :=
  authority.registry = registry ∧ registry.client = client ∧ registry.storeDir = storeDir ∧
    registry.destination = destination

/-- The releasing authority returned by opening a local registry uses the
same registry and the supplied client and logical store directory. -/
public theorem openLocal_release {nix directory storeDir : System.FilePath} {destination : String}
    {client : Nix.Client} {authority : ReleaseAuthority}
    (opened : openLocal nix client directory destination storeDir s = .ok (registry, authority) t) :
    authority.Provisioned registry client storeDir destination := by
  apply Triple.of_ok opened; unfold openLocal; set_option experimental.vcgen true in vcgen
  simp_all [ReleaseAuthority.Provisioned]; rcases ‹_ ∧ _› with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem checked_store {binding : Binding}
    (ok : readBinding registry key s = .ok (some binding) t) :
    binding.key = key ∧ binding.selector = registry.client.store ∧ binding.storeDir = registry.storeDir.toString := by
  apply Triple.of_ok ok; unfold readBinding; set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true]

/-- The release path acquired and released the exclusive per-key lock
without waiting. Its surrounding directory lock still excludes new uses. -/
public def Idle (registry : Registry) (key : String) (s t : World) : Prop :=
  ∃ lock u v,
    IO.FS.Handle.mk (registry.usePath key) .append s = .ok lock u ∧
    lock.tryLock true u = .ok true v ∧ lock.unlock v = .ok () t

private theorem idle_iff : idle registry key s = .ok true t ↔ Idle registry key s t := by
  unfold idle; rw [IO.FS.withFile_eq]
  refine ⟨fun ok => by apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen; simp_all [Idle],
    fun ⟨_, _, _, opened, attempt, leave⟩ => (EIO.bind_of_ok _ opened).trans <|
      (EIO.bind_of_ok _ attempt).trans <| (EIO.bind_of_ok _ leave).trans (EIO.pure_eq _ t)⟩

/-- Under the registry lock, the exact binding matched the store selector and
namespace before the release observed or recorded a marker and retired the
root names. -/
public def RecordedRelease (authority : ReleaseAuthority) (handle : Handle) (s t : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w startRetire x y binding,
    registry.checkHandle handle s = .ok () start ∧ IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧ readBinding registry handle.key v = .ok (some binding) w ∧ binding.handle = handle ∧
    binding.selector = registry.client.store ∧ binding.storeDir = registry.storeDir.toString ∧ Idle registry handle.key w startRetire ∧
    (released registry handle.key startRetire = .ok true x ∨
      ∃ q, released registry handle.key startRetire = .ok false q ∧ writeRecord (registry.tombstone handle.key) "" q = .ok () x) ∧
    (do for index in [:binding.rootPaths.size] do retireLink (registry.link handle.key index) : IO Unit) x = .ok () y ∧ lock.unlock y = .ok () t

/-- A positive release reply includes exact replays. It establishes
neither collection nor permission to discard any other binding. -/
public theorem ReleaseAuthority.release_recorded {authority : ReleaseAuthority} {handle : Handle}
    (ok : authority.release handle s = .ok true t) :
    RecordedRelease authority handle s t := by
  apply Triple.of_ok ok; unfold release retire; set_option experimental.vcgen true in (vcgen; simp_all)
  cases ‹PUnit›; obtain ⟨_, selector, namespaceEq⟩ := checked_store ‹readBinding _ _ _ = _›
  have hret := ‹retireRoots _ _ _ _ = _›; unfold retireRoots at hret
  obtain ⟨free, _, useCheck, hret⟩ := EIO.bind_ok hret; cases free; · cases (EIO.pure_ok hret).1
  obtain ⟨existsAlready, q, checked, hret⟩ := EIO.bind_ok hret
  cases existsAlready
  · obtain ⟨_, _, wrote, rest⟩ := EIO.bind_ok hret; obtain ⟨_, _, retired, done2⟩ := EIO.bind_ok rest; obtain ⟨_, rfl⟩ := EIO.pure_ok done2
    exact ⟨_, s, _, _, _, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›, ‹IO.FS.Handle.lock _ _ _ = _›, ‹readBinding _ _ _ = _›, ‹Binding.handle _ = _›, selector, namespaceEq, idle_iff.mp useCheck, .inr ⟨q, checked, wrote⟩, (EIO.bind_of_ok _ retired).trans (EIO.pure_eq _ _), ‹IO.FS.Handle.unlock _ _ = _›⟩
  · obtain ⟨_, _, retired, done2⟩ := EIO.bind_ok hret; obtain ⟨_, rfl⟩ := EIO.pure_ok done2
    exact ⟨_, s, _, _, _, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›, ‹IO.FS.Handle.lock _ _ _ = _›, ‹readBinding _ _ _ = _›, ‹Binding.handle _ = _›, selector, namespaceEq, idle_iff.mp useCheck, .inl checked, (EIO.bind_of_ok _ retired).trans (EIO.pure_eq _ _), ‹IO.FS.Handle.unlock _ _ = _›⟩

private theorem lock_run {α : Type} {x : IO α} {a : α}
    {lock : IO.FS.Handle} {u v w : World}
    (opened : IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u)
    (enter : lock.lock true u = .ok () v) (body : x v = .ok a w)
    (leave : lock.unlock w = .ok () t) :
    registry.withLock x s = .ok a t := by
  unfold Registry.withLock; rw [IO.FS.withFile_eq]
  exact (EIO.bind_of_ok _ opened).trans <| (EIO.bind_of_ok _ enter).trans (EIO.tryFinally_ok_of body leave)

/-- A derivation root command passes the bare validated path to the
configured Nix store. There is no output selection or build capacity. -/
public theorem Registry.derivation_command {path : String} (drv : path.endsWith ".drv" = true)
    (registry : Registry) (link : System.FilePath) :
    let command := registry.rootCommand link path
    command.cmd = registry.nix.toString ∧
    command.args = #["--store", registry.client.store, "--option", "substitute", "false",
      "--option", "max-jobs", "0", "--option", "builders", "",
      "--extra-experimental-features", "nix-command", "build", "--out-link", link.toString, "--", path] := by
  unfold Registry.rootCommand; rw [ite_eq_left drv]; exact ⟨rfl, rfl⟩

/-- The release transaction inspected the exact attachment under its lock. -/
public def AttachedAtRelease (authority : ReleaseAuthority) (handle : Handle)
    (attachment : String) (s : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w binding,
    registry.checkHandle handle s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧ readForHandle registry handle v = .ok (some binding) w ∧
    binding.attachment? = some attachment

/-- Positive release requires the originally attached bytes at the
locked handle read and the entire ordinary release trace. -/
public theorem ReleaseAuthority.releaseAttached_recorded {authority : ReleaseAuthority} {handle : Handle}
    {attachment : String} (ok : authority.releaseAttached handle attachment s = .ok true t) :
    RecordedRelease authority handle s t ∧ AttachedAtRelease authority handle attachment s := by
  apply Triple.of_ok ok; unfold releaseAttached; set_option experimental.vcgen true in vcgen <;> simp_all
  all_goals cases ‹PUnit›
  · refine release_recorded ((EIO.bind_of_ok _ ‹Registry.checkHandle _ _ _ = _›).trans (lock_run ‹IO.FS.Handle.mk _ _ _ = _›
      ‹IO.FS.Handle.lock _ _ _ = _› ((EIO.bind_of_ok _ ‹readForHandle _ _ _ = .ok (some _) _›).trans ‹retire _ _ _ _ = _›) ‹IO.FS.Handle.unlock _ _ = _›))
  · exact ⟨_, s, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›, ‹IO.FS.Handle.lock _ _ _ = _›, ‹readForHandle _ _ _ = _›, ‹Binding.attachment? _ = _›⟩

/-- The exclusive lock on the protected registry was unavailable. -/
public def RegistryBusy (authority : ReleaseAuthority) (key : String) (s t : World) : Prop :=
  ∃ lock start u, requireKey key s = .ok () start ∧
    IO.FS.Handle.mk (authority.registry.directory / ".lock") .append start = .ok lock u ∧
    lock.tryLock true u = .ok false t

/-- A busy registry returns without reading any binding or touching roots. -/
public theorem ReleaseAuthority.tryReleaseAttached_busy {authority : ReleaseAuthority}
    (failed : RegistryBusy authority key s t) (attachment : String) :
    authority.tryReleaseAttached key attachment s = .ok .busy t := by
  obtain ⟨lock, start, u, valid, opened, busy⟩ := failed
  unfold tryReleaseAttached; rw [IO.FS.withFile_eq]
  exact (EIO.bind_of_ok _ valid).trans <| (EIO.bind_of_ok _ opened).trans <|
    (EIO.bind_of_ok _ busy).trans (EIO.pure_eq _ t)

/-- The nonblocking release acquired the lock, checked the attached
binding and retired its roots before unlocking. -/
public def AttachedCleanup (authority : ReleaseAuthority) (key attachment : String) (s t : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w x binding,
    requireKey key s = .ok () start ∧ IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.tryLock true u = .ok true v ∧ readBinding registry key v = .ok (some binding) w ∧ binding.attachment? = some attachment ∧
    binding.selector = registry.client.store ∧ binding.storeDir = registry.storeDir.toString ∧
    retireRoots registry binding.handle binding w = .ok true x ∧ (∃ z, Idle registry key w z) ∧ lock.unlock x = .ok () t

public theorem ReleaseAuthority.tryReleaseAttached_recorded {authority : ReleaseAuthority}
    {attachment : String} (ok : authority.tryReleaseAttached key attachment s = .ok .released t) :
    AttachedCleanup authority key attachment s t := by
  apply Triple.of_ok ok; unfold tryReleaseAttached; rw [IO.FS.withFile_eq]; set_option experimental.vcgen true in vcgen <;> simp_all
  cases ‹PUnit›; cases ‹PUnit›; obtain ⟨keyEq, selector, dir⟩ := checked_store ‹readBinding _ _ _ = _›
  have hret := ‹retireRoots _ _ _ _ = _›; refine ⟨_, _, _, _, _, _, _, ‹requireKey _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›,
    ‹IO.FS.Handle.tryLock _ _ _ = _›, ‹readBinding _ _ _ = _›, ‹Binding.attachment? _ = _›, selector, dir, hret, ?_, ‹IO.FS.Handle.unlock _ _ = _›⟩
  unfold retireRoots at hret; obtain ⟨free, z, useCheck, rest⟩ := EIO.bind_ok hret; cases free; · cases (EIO.pure_ok rest).1
  rw [← keyEq]; exact ⟨z, idle_iff.mp useCheck⟩

/-- Both first release and retry need the complete retirement loop and
unlock. Seeing a pre-existing marker alone cannot justify an acknowledgement. -/
public theorem ReleaseAuthority.release_true_iff {authority : ReleaseAuthority} {handle : Handle} :
    authority.release handle s = .ok true t ↔ RecordedRelease authority handle s t := by
  refine ⟨release_recorded, ?_⟩
  rintro ⟨lock, start, u, v, w, _, x, y, binding, valid, opened, enter, read, identity, _, _, useCheck, marker, roots, leave⟩
  have matched : readForHandle authority.registry handle v = .ok (some binding) w := by
    unfold readForHandle; exact (EIO.bind_of_ok _ read).trans (by simp [Option.filter_some, identity, EIO.pure_eq])
  obtain ⟨_, y', retire, done⟩ := EIO.bind_ok roots; obtain ⟨_, rfl⟩ := EIO.pure_ok done
  have hRetireRoots : retireRoots authority.registry handle binding w = .ok true y' := by
    unfold retireRoots; refine (EIO.bind_of_ok _ (idle_iff.mpr useCheck)).trans ?_
    rcases marker with prev | ⟨_, abs, wr⟩
    · exact (EIO.bind_of_ok _ prev).trans <| (EIO.bind_of_ok _ retire).trans (EIO.pure_eq _ y')
    · exact (EIO.bind_of_ok _ abs).trans <| (EIO.bind_of_ok _ wr).trans <| (EIO.bind_of_ok _ retire).trans (EIO.pure_eq _ y')
  unfold release Hydra.Store.Retention.retire
  exact (EIO.bind_of_ok _ valid).trans (lock_run opened enter ((EIO.bind_of_ok _ matched).trans
    ((EIO.bind_of_ok _ hRetireRoots).trans (by dsimp +zetaHave only; simp only [↓reduceIte]; exact EIO.pure_eq true y'))) leave)

/-- The registry read a matching binding and the marker under its lock.
The unlock immediately followed the marker read. -/
public def ReadReleased (registry : Registry) (reference : ByteArray) (s t : World) : Prop :=
  ∃ handle lock start u v w x y binding,
    IO.ofExcept (Handle.decodeReference reference) s = .ok handle start ∧
    registry.checkHandle handle start = .ok () u ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append u = .ok lock v ∧
    lock.lock true v = .ok () w ∧
    readForHandle registry handle w = .ok (some binding) x ∧
    released registry handle.key x = .ok true y ∧
    lock.unlock y = .ok () t

private theorem released_step {reference : ByteArray} (read : ReadReleased registry reference s t)
    {body : Handle → IO Observation}
    (step : ∀ handle w y,
      (∃ binding x, readForHandle registry handle w = .ok (some binding) x ∧
        released registry handle.key x = .ok true y) →
      body handle w = .ok .released y) :
    (do let handle ← IO.ofExcept (Handle.decodeReference reference)
        registry.checkHandle handle
        registry.withLock (body handle) : IO Observation) s = .ok .released t := by
  obtain ⟨handle, _, _, _, _, w, x, y, binding, decoded, valid, opened, enter, matched, marker, leave⟩ := read
  exact (EIO.bind_of_ok _ decoded).trans <| (EIO.bind_of_ok _ valid).trans <|
    lock_run opened enter (step handle w y ⟨binding, x, matched, marker⟩) leave

/-- A fresh marker check takes precedence over testing the registered
roots, even if the root names have not yet been retired. -/
public theorem Registry.observeReference_released {reference : ByteArray}
    (read : ReadReleased registry reference s t) (tag : String) :
    registry.observeReference reference tag s = .ok .released t :=
  released_step read fun _ _ _ ⟨_, _, matched, marker⟩ =>
    (EIO.bind_of_ok _ matched).trans <| (EIO.bind_of_ok _ marker).trans (EIO.pure_eq _ _)

/-- A marked reference cannot be resumed by requesting a different
observation or different expected roots. This is a fresh read premise. -/
public theorem Registry.resumeReference_released {reference : ByteArray}
    (read : ReadReleased registry reference s t) (tag : String) (roots : Option (Array Artifact)) :
    registry.resumeReference reference tag roots s = .ok .released t :=
  released_step read fun _ _ _ ⟨_, _, matched, marker⟩ =>
    (EIO.bind_of_ok _ matched).trans <| (EIO.bind_of_ok _ marker).trans (EIO.pure_eq _ _)

/-- A decoded binding under the worker lock has a different store selector.
The trace requires the read to succeed and the lock to be released
immediately afterward. Other binding fields may also conflict. -/
public def SelectorConflict (authority : ReleaseAuthority) (handle : Handle) (s t : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w raw json, ∃ binding : Binding,
    registry.checkHandle handle s = .ok () start ∧ IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧ absentOr (IO.FS.readFile (registry.bindingPath handle.key)) v = .ok (some raw) w ∧
    Lean.Json.parse raw = .ok json ∧ (∀ value, json.getObjVal? "attachment" = .ok value → ∃ text, value.getStr? = .ok text) ∧
    Lean.fromJson? json = .ok binding ∧ binding.selector ≠ registry.client.store ∧ lock.unlock w = .ok () t

private theorem lock_failure {α : Type} {x : IO α} {error : IO.Error}
    {lock : IO.FS.Handle} {u v w : World}
    (opened : IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u)
    (enter : lock.lock true u = .ok () v) (body : x v = .error error w)
    (leave : lock.unlock w = .ok () t) :
    registry.withLock x s = .error error t := by
  unfold Registry.withLock; rw [IO.FS.withFile_eq]
  exact (EIO.bind_of_ok _ opened).trans <| (EIO.bind_of_ok _ enter).trans (EIO.tryFinally_error_of body leave)

/-- A selector mismatch is a hard error before either the marker check
or retirement. It is distinct from a missing handle. -/
public theorem ReleaseAuthority.release_conflict {authority : ReleaseAuthority} {handle : Handle}
    (conflict : SelectorConflict authority handle s t) :
    authority.release handle s =
      .error (IO.userError "retention binding conflicts with the configured registry") t := by
  obtain ⟨lock, start, u, v, w, raw, json, binding, checked, opened, enter, read, parsed, attachment, decoded, different, leave⟩ := conflict
  unfold release; refine (EIO.bind_of_ok _ checked).trans ?_; apply lock_failure opened enter _ leave
  apply EIO.bind_of_error; unfold readForHandle; apply EIO.bind_of_error; unfold readBinding
  refine (EIO.bind_of_ok _ read).trans ?_; simp only [parsed]
  refine (EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨rfl, rfl⟩)).trans ?_
  obtain ⟨obj, rfl⟩ : ∃ obj, json = .obj obj := by
    cases json <;> first | exact ⟨_, rfl⟩ | simp [Lean.fromJson?, instFromJsonBinding.fromJson, Lean.Json.getObjValAs?,
      Lean.Json.getObjValD, Option.getD, Except.toOption, Lean.Json.getObjVal?, Lean.Json.getStr?, Bind.bind, Except.bind, Except.mapError, throw] at decoded
  refine (EIO.bind_of_ok _ (IO.ofExcept_ok_iff (a := (obj, binding)) |>.mpr ⟨?_, rfl⟩)).trans ?_
  · unfold Hydra.Config.decodeObj; simp only [Lean.Json.getObj?, Bind.bind, Except.bind, Pure.pure, Except.pure, Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept]
    cases hGet : obj.get? "attachment" with
    | none => simp [Hydra.Config.Validate.ofExcept, decoded]; rfl
    | some value => obtain ⟨_, hStr⟩ := attachment value (by simp [Lean.Json.getObjVal?, hGet, pure, Except.pure]); simp [hStr, Hydra.Config.Validate.ofExcept, decoded]; rfl
  · dsimp +zetaHave only; simp [different]; exact EIO.bind_of_error _ (EIO.throw_eq _ w)

/-- The binding read inside this lock interval found no exact match.
Unlock follows that read directly, without a tombstone or root operation. -/
public def UnmatchedRelease (authority : ReleaseAuthority) (handle : Handle)
    (s t : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w current,
    registry.checkHandle handle s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧
    readBinding registry handle.key v = .ok current w ∧
    (∀ binding, current = some binding → binding.handle ≠ handle) ∧
    lock.unlock w = .ok () t

/-- A missing key or a different handle, even for identical content,
accounts for exactly the negative release replies. IO failures are separate. -/
public theorem ReleaseAuthority.release_false_iff {authority : ReleaseAuthority} {handle : Handle} :
    authority.release handle s = .ok false t ↔ UnmatchedRelease authority handle s t := by
  unfold release; refine ⟨fun ok => ?_, fun ⟨lock, start, u, v, w, current, validHandle, opened, enter, read, miss, leave⟩ => ?_⟩
  · apply Triple.of_ok ok; unfold retire; set_option experimental.vcgen true in (vcgen; simp_all)
    cases ‹PUnit›; exact ⟨_, s, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›, ‹IO.FS.Handle.lock _ _ _ = _›,
      ‹readBinding _ _ _ = _›, by simpa using ‹∀ (b : Binding), _ = some b → ¬b.handle = handle›, ‹IO.FS.Handle.unlock _ _ = _›⟩
  · have absent : readForHandle authority.registry handle v = .ok none w := by
      unfold readForHandle; refine (EIO.bind_of_ok _ read).trans ?_; rw [Option.filter_eq_none_iff.mpr (by simpa using miss)]; exact EIO.pure_eq none w
    exact (EIO.bind_of_ok _ validHandle).trans <| lock_run opened enter ((EIO.bind_of_ok _ absent).trans (EIO.pure_eq false w)) leave

end

end Hydra.Store.Retention

namespace Hydra.Store.NamedReceipt.Handoff

open Retention
open Hydra.WP Std.WP

variable {claim : Claim} {registry : Registry} {origin : Nix.Client}
  {s u v t : World} {tag : String} {reference : ByteArray}

/-- The invocation generated its own observation tag. This does not
require tags to be unique, nor does tag equality identify a call. -/
@[expose] public def Tagged (s : World) (tag : String) (u : World) : Prop :=
  ∃ bytes, IO.getRandomBytes 16 s = .ok bytes u ∧
    tag = (Lean.toJson (bytes.data.map UInt8.toNat)).compress

private theorem tag_iff : Tagged s tag u ↔ freshTag s = .ok tag u := by
  unfold freshTag Tagged; simp only [EIO.bind_ok_iff, EIO.pure_ok_iff]
  exact ⟨fun ⟨b, r, h⟩ => ⟨b, u, r, h.symm, rfl⟩, fun ⟨b, _, r, h, ht⟩ => ⟨b, ht ▸ r, h.symm⟩⟩

/-- A found reference whose live read reports release does not enter
the transfer and installation branch. -/
public theorem receive_released
    (destination : registry.destination = claim.destination)
    (fresh : Tagged s tag u)
    (lookup : registry.lookupReference claim.key u = .ok (some reference) v)
    (seen : registry.observeReference reference tag v = .ok .released t) :
    receive claim registry origin s =
      .error (IO.userError "destination retention is not active") t := by
  have fresh := tag_iff.mp fresh
  simp only [receive, checked, destination, beq_self_eq_true, ite_true, bind_assoc,
    EIO.bind_of_ok _ fresh, EIO.bind_of_ok _ lookup, EIO.bind_of_ok _ seen]
  exact EIO.bind_throw_eq _ _ t

/-- A matching historical record alone cannot support an observation. -/
public theorem observe_inactive {expected : String} {state : Observation}
    (destination : registry.destination = claim.destination)
    (matched : registry.matchesReference claim.key expected.toUTF8 #[claim.root] s = .ok true u)
    (fresh : Tagged u tag v)
    (seen : registry.observeReference expected.toUTF8 tag v = .ok state t)
    (inactive : state = .released ∨ state = .pending ∨ state = .missing) :
    observe claim registry expected s =
      .error (IO.userError "destination retention is not active") t := by
  have fresh := tag_iff.mp fresh
  simp only [observe, checked, destination, beq_self_eq_true, Bool.and_true, ite_true, bind_assoc,
    EIO.bind_of_ok _ matched, EIO.bind_of_ok _ fresh, EIO.bind_of_ok _ seen]
  rcases inactive with rfl | rfl | rfl <;> exact EIO.bind_throw_eq _ _ t

private theorem receive_active {result : Confirmed claim}
    (destination : registry.destination = claim.destination)
    (fresh : Tagged s tag u)
    (lookup : registry.lookupReference claim.key u = .ok (some reference) v)
    (seen : registry.observeReference reference tag v = .ok (.retained result.retained) t)
    (directory : result.retained.handle.directory = registry.directory.toString) :
    receive claim registry origin s = .ok result t := by
  have fresh := tag_iff.mp fresh
  simp only [receive, checked, destination, beq_self_eq_true, ite_true, bind_assoc,
    EIO.bind_of_ok _ fresh, EIO.bind_of_ok _ lookup, EIO.bind_of_ok _ seen, confirm]
  rw [dite_eq_left ⟨result.key, result.destination, result.roots, result.exactMetadata⟩, pure_bind]
  change ((if result.retained.handle.directory = registry.directory.toString ∧ true = true
      then pure result else throw (IO.userError "destination retention reference mismatch")) : IO _) t = _
  rw [ite_eq_left ⟨directory, rfl⟩]; exact EIO.pure_eq result t

private theorem capture_scope {binding : Binding} {receipt : PublicationEvidence.Receipt}
    (h : Retention.capture registry binding tag s = .ok receipt t) :
    receipt.scope = ⟨registry.destination, tag, registry.storeDir⟩ ∧
    ∃ a, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ receipt.roots
      (some binding.table) a = .ok receipt t := by
  unfold Retention.capture at h; obtain ⟨_, _, _, captured⟩ := EIO.bind_ok h
  obtain ⟨scope, _, roots⟩ := PublicationEvidence.capture_result captured
  exact ⟨scope, _, by rw [roots]; exact captured⟩

/-- Recover the handle and the actual destination capture from a successful
registry observation. The input reference may have a noncanonical encoding. -/
public theorem active_capture {current : Retained}
    (h : registry.observeReference reference tag s = .ok (.retained current) t) :
    Handle.decodeReference reference = .ok current.handle ∧
      ∃ a b, PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ current.observation.roots
        (some current.original) a = .ok current.observation b := by
  apply Triple.of_ok h; unfold Registry.observeReference Registry.observe observeWith Retention.receipt; set_option experimental.vcgen true in vcgen <;> simp_all
  all_goals cases ‹{ handle := _, original := _, observation := _, exactMetadata := _ } = current›
  · rfl
  · rcases capture_scope ‹Retention.capture _ _ _ _ = _› with ⟨_, a, run⟩; exact ⟨a, _, run⟩

/-- A returned but undelivered first result is enough. If the retry finds
the same reference and verifies the selected closure again, it needs no
further work from its transfer source. The tag comes from this retry. -/
public theorem receive_retry {first : Confirmed claim} {old before after} {current : Retained}
    (returned : receive claim registry old before = .ok first after) (canonical : Handle.decodeReference (answer first).reference = .ok first.retained.handle)
    (destination : registry.destination = claim.destination) (fresh : Tagged s tag u)
    (lookup : registry.lookupReference claim.key u = .ok (some (answer first).reference) v)
    (seen : registry.observeReference (answer first).reference tag v = .ok (.retained current) t)
    (roots : current.observation.roots = #[claim.root]) (metadata : PublicationEvidence.sameMetadata claim.table current.observation.table = true) :
    ∃ result : Confirmed claim, result.retained = current ∧ (∀ source, receive claim registry source s = .ok result t) ∧
      Corresponds (request claim registry none) (answer result) ∧ (answer result).reference = (answer first).reference ∧ (answer result).tag = tag := by
  obtain ⟨decoded, _, _, ran⟩ := active_capture seen; have same := Except.ok.inj (decoded.symm.trans canonical)
  have dir : current.handle.directory = registry.directory.toString := by
    rw [same]; exact congrArg Subject.directory (Protocol.ReceiptHandoff.delivered_iff.mp (receive_returns returned).1).1
  let result : Confirmed claim := ⟨current, same ▸ first.key, same ▸ first.destination, roots, metadata⟩
  have replay (source) : receive claim registry source s = .ok result t := receive_active destination fresh lookup seen dir
  exact ⟨result, rfl, replay, receive_returns (replay old), congrArg Handle.reference same, congrArg PublicationEvidence.Scope.observation (PublicationEvidence.capture_result ran).1⟩

/-- An actual successful local observation matched the historical binding
and performed a registry read for the tag carried in the new reply. -/
public theorem observe_active {expected : String} {result : Confirmed claim}
    (h : observe claim registry expected s = .ok result t) :
    ∃ u v tag, registry.matchesReference claim.key expected.toUTF8 #[claim.root] s = .ok true u ∧
      Tagged u tag v ∧ registry.observeReference expected.toUTF8 tag v =
        .ok (.retained result.retained) t ∧ (answer result).tag = tag := by
  apply Triple.of_ok h; unfold NamedReceipt.observe checked confirm; set_option experimental.vcgen true in vcgen; subst_vars; simp_all only [Bool.and_eq_true]
  obtain ⟨_, _, _, run⟩ := active_capture ‹Registry.observeReference _ _ _ _ = _›
  exact ⟨_, _, _, rfl, tag_iff.mpr ‹freshTag _ = _›, ‹Registry.observeReference _ _ _ _ = _›, congrArg PublicationEvidence.Scope.observation (PublicationEvidence.capture_result run).1⟩

/-- Compare a successful local recheck with an earlier confirmation for
the same worker claim. Recovery of the earlier selection needs exactly
the pinned reference and receiving scope below. Neither confirmation
establishes a continuous pin or the identity of the physical receiver. -/
public theorem recheck_recovery_iff {json : Lean.Json} {result : Confirmed claim} (first : Confirmed claim)
    (h : recheck claim registry json s = .ok result t) :
    ∃ saved : Saved claim registry json, checkSaved claim registry json = .ok saved ∧
      (∃ u v, registry.matchesReference claim.key saved.reference.toUTF8 #[claim.root] s = .ok true u ∧ Tagged u (answer result).tag v ∧
        registry.observeReference saved.reference.toUTF8 (answer result).tag v = .ok (.retained result.retained) t) ∧
      (PublicationRecovery.checkRecovery first.retained.observation claim.key (answer first).reference (answer result).tag result.retained = true ↔
        saved.ack.reference = (answer first).reference ∧ registry.destination = first.retained.observation.scope.destination ∧
        registry.storeDir = first.retained.observation.scope.storeDir ∧ registry.client.store = first.retained.observation.selector) := by
  obtain ⟨saved, checked, _, _, pinned⟩ := recheck_returns h; unfold recheck at h; rw [checked] at h
  obtain ⟨u, v, tag, matched, generated, seen, label⟩ := observe_active h; obtain ⟨_, _, _, capture⟩ := active_capture seen
  obtain ⟨scope, selector, _⟩ := PublicationEvidence.capture_result capture
  have rows : PublicationEvidence.sameMetadata first.retained.observation.table result.retained.original = true :=
    decide_eq_true <| ((of_decide_eq_true first.exactMetadata).symm.trans (of_decide_eq_true result.exactMetadata)).trans (of_decide_eq_true result.retained.exactMetadata).symm
  refine ⟨saved, checked, ⟨u, v, matched, label ▸ ⟨generated, seen⟩⟩, ?_⟩
  change result.retained.handle.reference = saved.ack.reference at pinned
  simp only [PublicationRecovery.checkRecovery, decide_eq_true_eq, result.key, pinned, result.destination, ← saved.bound.2.2.2, scope, selector, label, first.roots, result.roots, rows, and_self, true_and, and_true, and_self_left]

private theorem finished_capture {binding : Binding} {prior : PublicationEvidence.Receipt}
    {retained : Retained}
    (h : finish registry binding.handle binding prior s = .ok retained t)
    (earlier : ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ prior.roots
      (some binding.table) x = .ok prior y) :
    ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ retained.observation.roots
      (some retained.original) x = .ok retained.observation y := by
  obtain ⟨x, y, previous⟩ := earlier; unfold finish at h; obtain ⟨_, _, _, h⟩ := EIO.bind_ok h; obtain ⟨installed, _, _, h⟩ := EIO.bind_ok h
  apply Triple.of_ok h; unfold receipt; set_option experimental.vcgen true in vcgen <;> simp_all
  · subst_vars; rw [(PublicationEvidence.capture_result previous).1] at *; rcases capture_scope ‹Retention.capture _ _ _ _ = _› with ⟨_, a, actual⟩; exact ⟨a, _, actual⟩
  · subst_vars; exact ⟨x, y, previous⟩

private theorem prepared_capture {key : String} {binding : Binding}
    {table : PublicationEvidence.Table} {retained : Retained}
    (h : prepareLocked registry key binding table tag
      (fun durable before => finish registry durable.handle durable before) s = .ok retained t) :
    ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩
      retained.observation.roots (some retained.original) x = .ok retained.observation y := by
  apply Triple.of_ok h; unfold prepareLocked; set_option experimental.vcgen true in vcgen
  all_goals subst_vars; refine finished_capture ‹finish _ _ _ _ _ = _› ?_; rcases capture_scope ‹Retention.capture _ _ _ _ = _› with ⟨_, a, actual⟩; exact ⟨a, _, actual⟩

/-- A successful installation or retry observed the original binding at
this registry. A fresh pin triggers another capture after registration.
An existing pin can use the capture from this invocation's preparation. -/
public theorem ensure_capture {key : String} {attachment : Option String}
    {evidence : PublicationEvidence.Receipt} {retained : Retained}
    (h : registry.ensure key evidence attachment s = .ok retained t) :
    ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, evidence.scope.observation, registry.storeDir⟩
      retained.observation.roots (some retained.original) x = .ok retained.observation y := by
  apply Triple.of_ok h; unfold Registry.ensure prepareBinding
  set_option experimental.vcgen true in (vcgen; simp_all)
  exact prepared_capture ‹prepareLocked _ _ _ _ _ _ _ = _›

/-- A replacement with the authenticated claim and saved report can recheck
the exact receiving reference and hold that binding through source release.
This traces successful local calls, including release replay. It presumes
independent registries and leaves issuer authority, exclusion, physical
retention and durability to the deployment. -/
public theorem recheck_release {claim : Claim} {registry : Registry} {authority : ReleaseAuthority} {json : Lean.Json} {missing : IO.Error} {s t : World}
    (ok : (do let result ← recheck claim registry json
              registry.withRetained claim.key result.retained do unless ← authority.release claim.source do throw missing : IO Unit) s = .ok () t) :
    ∃ (saved : Saved claim registry json) (result : Confirmed claim) (u : World),
      checkSaved claim registry json = .ok saved ∧ recheck claim registry json s = .ok result u ∧
      (answer result).reference = saved.ack.reference ∧
      (∃ a b, PublicationEvidence.capture registry.nix registry.client ⟨registry.destination, (answer result).tag, registry.storeDir⟩
        #[claim.root] (some result.retained.original) a = .ok result.retained.observation b) ∧
      GuardedBy registry claim.key result.retained (RecordedRelease authority claim.source) u t := by
  apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen; rename_i _ _ hrec _ _ hret _ ht; subst ht
  obtain ⟨saved, checked, _, _, pinned⟩ := recheck_returns hrec; have hcur := hrec; unfold recheck at hcur; rw [checked] at hcur
  obtain ⟨_, _, _, _, _, seen, tag⟩ := observe_active hcur; obtain ⟨_, guard⟩ := Registry.withRetained_guarded hret
  refine ⟨saved, _, _, checked, hrec, pinned, by simpa [Confirmed.roots, tag] using (active_capture seen).2, GuardedBy.map guard fun _ _ h => ?_⟩
  apply Triple.of_ok h; set_option experimental.vcgen true in (vcgen; simp_all); exact ReleaseAuthority.release_recorded ‹_›

end Hydra.Store.NamedReceipt.Handoff
