module

public import HydraEvaluationLaws.Execution.JobPublication
public import HydraEvaluationLaws.Execution.JobPublication.Retained
public import HydraStore.PublicationSelection
public import HydraStore.NamedReceipt
public import HydraStore.Retention
public import HydraStoreNixLaws.RealizationRefinement
public import HydraStoreNixLaws.RealizationObservations
public import HydraStoreNixLaws.RealizationRefinement.GeneratedInvocation
public import HydraStoreNixLaws.NamedReceipt
public import HydraStoreNixLaws.Retention
public import HydraStoreLaws.Capabilities
public import HydraStoreLaws.Execution.PublicationCompletion
public import HydraFoundationProof.WP
import HydraNixLaws.Realization
import all HydraStoreNixLaws.RealizationRefinement.GeneratedInvocation
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraStore.PublicationSelection
import all HydraStore.PublicationEvidence
import all HydraStoreApi.AdmissibleRealization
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
  have supplies := (Request.select_eq_some_iff.mp selected.checked).2 name
  rw [exactView_output] at supplies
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
public theorem checkDestination_usable {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin) {expected : Scope} {selector : String}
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
public theorem checkDestination_scope {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin) {expected : Scope} {selector : String}
    {receiving : Receipt} (checked : checkDestination selected expected selector receiving = true) :
    receiving.scope.destination = expected.destination ∧
    receiving.scope.observation = expected.observation ∧
    receiving.scope.storeDir = expected.storeDir ∧
    receiving.selector = selector ∧ agreesOnRows origin.table receiving.table = true := by
  simp only [checkDestination, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨d, o⟩, s⟩, _⟩, sel⟩, _⟩, m⟩ := checked; exact ⟨d, o, s, sel, m⟩

section

variable
    {Fact Invocation Id Key Provenance JobName Job Diagnostic : Type*}
    {request : Request String String} {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin)
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    {invocation : Invocation} {name : JobName}
    {source : Evaluation.InputObservation Id Key Provenance} {job : Job}
    (member : history.lookup invocation name = some (source, job))
    (root : Job → String) (requested : request.root = root job)
    (allowed : Evaluation.InputObservation Id Key Provenance → Job →
      Demand Fact (Hydra.Realization.Interpretation String String Artifact)) (facts : Set Fact)
    (admitted : (exactView transcript.observed origin.table).outputs ∈ allowed source job facts)
    (classify : Artifact → Option String)
    (classified : ∀ artifact drv, (exactView transcript.observed origin.table).asDerivation artifact =
      some drv → classify artifact = some drv)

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
public theorem Selected.cited_publication
    {expected : Scope} {selector : String} {receiving : Receipt}
    {observation : DestinationObservation Artifact String}
    (checked : checkDestination selected expected selector receiving = true)
    (coherent : Coherent receiving.table observation.references observation.resolve observation.accepted) :
    (source, selected.result.output) ∈ citedResults history invocation name
      (fun source job => directResults (allowed source job) classify (root job)
        request.chain request.names observation) facts := by
  obtain ⟨cited, lookup, answer⟩ := selected.cited_realization history member root requested
    allowed facts admitted classify classified
  exact ⟨cited, lookup, answer, checkDestination_usable selected checked coherent⟩

end

/-- The union of worker selections supplies precisely the named paths
of this single joint selection. The origin supplies artifact identity,
which the individual path reports cannot establish. -/
public theorem Selected.coordinated {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin)
    {calls : List Realization.Bundle} {names : List String}
    (demand : ∀ name, name ∈ names ↔ name ∈ request.names)
    (checked : transcript.terminal.checkDemand names calls = true) :
    ∀ name : request.names, ∀ path,
      (∃ worker ∈ calls, (name.val, path) ∈ worker.outputs) ↔
        path = (selected.result.output name).path := by
  obtain ⟨agree, covered⟩ := Realization.Bundle.checkDemand_iff.mp checked
  intro name path; have exactPath := selected.terminalOutputs name
  refine ⟨fun ⟨worker, included, seen⟩ =>
    Option.some.inj (((agree worker included).2.2.2.1 _ _ seen).2.symm.trans exactPath), ?_⟩
  rintro rfl
  obtain ⟨worker, included, found⟩ := covered _ ((demand _).mpr name.property)
  obtain ⟨_, read⟩ := Option.isSome_iff_exists.mp found
  have seen := Realization.Bundle.output_mem read
  exact ⟨worker, included, Option.some.inj (((agree worker included).2.2.2.1 _ _ seen).2.symm.trans exactPath) ▸ seen⟩

section

open Hydra.Agent.NixInvocation
open Hydra.Realization Hydra.Realization.Acceptance
open Hydra.WP Std.WP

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
  obtain ⟨root, client, store, _⟩ := producer.selection
  apply Triple.of_ok audit; unfold auditGenerated Selected.checkTrace
  simp only [root, client, store, output, requested]
  set_option experimental.vcgen true in vcgen <;> simp_all [beq_iff_eq]
  obtain ⟨_, _, same, _⟩ := ‹request.root = _ ∧ _›
  exact same

/-- Recover the exact intermediate artifact and every named terminal
artifact at the origin. The trace supplies addresses only. -/
public theorem auditGenerated_bindings
    (run : Generated nix source target dir job name terminal s t result additional)
    (audit : auditGenerated nix result selected a = .ok rows b) :
    ∃ child, resolve origin.table selected.result.terminal = some child ∧
      (exactView result.chain.observed origin.table).outputs.output request.root name = some child ∧
      TraceRow.named request.root name child.path ∈ rows ∧
      ∀ n : request.names, resolve origin.table (selected.result.output n).path =
        some (selected.result.output n) ∧
        TraceRow.named child.path n (selected.result.output n).path ∈ rows := by
  obtain ⟨root, chain, same, perm, _⟩ := auditGenerated_calls run audit
  obtain ⟨_, _, _, _, producer, output, _, _, _, _, _, _, _, _, accepted, _⟩ := run
  have reported := (Interpretation.extends_iff ..).mp (Realization.observeGeneratedChain_sound accepted).1 _ _ _
    ((result.producer.interpretation_output_iff ..).mpr ⟨rfl, output⟩)
  rw [producer.selection.1, ← root, ← selected.terminal] at reported
  have reached := (Request.select_eq_some_iff.mp selected.checked).1
  rw [chain, Interpretation.resolveChain_cons] at reached
  obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.mp reached
  obtain ⟨child, produced, _⟩ := Option.bind_eq_some_iff.mp first
  have resolved := produced; rw [exactView_output, reported, Option.bind_some] at resolved
  refine ⟨child, resolved, produced, by rw [resolve_path resolved, perm.mem_iff]; exact List.mem_cons_self,
    fun n => ⟨selected.output_origin n, ?_⟩⟩
  rw [resolve_path resolved, perm.mem_iff]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨(n.val, (selected.result.output n).path),
      List.mem_map.mpr ⟨⟨n.val, List.mem_toFinset.mp (same.symm ▸ n.property)⟩, List.mem_attach .., rfl⟩, rfl⟩))

/-- An external interpretation need agree only on the named trace rows,
and the classifier need identify only the generated artifact. The report
and trace themselves settle none of the acceptance policy. -/
public theorem auditGenerated_accepted_iff {I P : Type*}
    (run : Generated nix source target dir job name terminal s t result additional)
    (audit : auditGenerated nix result selected a = .ok rows b)
    (policy : Policy (Evidence I String String Artifact P)) (input : I)
    (e : Evidence I String String Artifact P)
    (agrees : ∀ drv output path, TraceRow.named drv output path ∈ rows →
      e.interpretation.output drv output = resolve origin.table path)
    (classify : Artifact → Option String)
    (generated : ∀ child, resolve origin.table selected.result.terminal = some child →
      classify child = some selected.result.terminal) :
    selected.result.output ∈ admissibleResults (allowed policy input job.drvPath)
      classify job.drvPath request.chain request.names {e} ↔ Accepts policy input job.drvPath e := by
  obtain ⟨root, chain, _⟩ := auditGenerated_calls run audit
  obtain ⟨child, found, _, link, outputs⟩ := auditGenerated_bindings run audit
  have first := agrees _ _ _ link; rw [root, resolve_path found, found] at first; rw [answer_iff]
  refine ⟨fun ⟨_, m, acc, _⟩ => Set.mem_singleton_iff.mp m ▸ acc, fun acc =>
    ⟨e, rfl, acc, selected.result.terminal, by simp only [chain, Interpretation.resolveChain_cons,
      first, Option.bind_some, generated child found, Interpretation.resolveChain_nil], fun n => by
      obtain ⟨resolved, present⟩ := outputs n; rw [resolve_path found] at present
      exact (agrees _ _ _ present).trans resolved⟩⟩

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
public theorem transfer_of_receipt {origin : Table} (receiving : Receipt)
    {worker receiver : DestinationObservation Artifact String}
    (same : agreesOnRows origin receiving.table = true)
    (source : Coherent origin worker.references worker.resolve worker.accepted)
    (target : Coherent receiving.table receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver {a | a ∈ receiving.roots} := by
  let paired : Set Artifact := {a | a ∈ receiver.accepted ∧ worker.references a = receiver.references a ∧
    worker.resolve a.path = some a ∧ receiver.resolve a.path = some a}
  have certified : Coherent receiving.table worker.references (resolve receiving.table) paired := fun p m row => by
    have left := source (agreesOnRows_lookup same row); have right := target row
    exact ⟨by simp [resolve, row], ⟨right.2.1, left.2.2.trans right.2.2.symm, left.1, right.1⟩, left.2.2⟩
  obtain ⟨objects, covered, rows, closed⟩ := (AddressedClosure.usable_iff_exists_closed_subset ..).mp
    (checkClosure_sound receiving.checked certified)
  refine ⟨objects, covered, fun _ hx => (rows hx).1, fun x hx => ⟨(rows hx).2.1, fun p req => ?_⟩⟩
  obtain ⟨y, hy, resolved⟩ := closed hx req; exact ⟨y, hy, resolve_path resolved ▸ (rows hy).2.2⟩

/-- A fresh confirmation of a named worker claim transfers its one exact
root. The caller authenticates the worker claim and identifies the two
observations. A later time requires its own coherent receiving evidence. -/
public theorem named_receipt_transfer {claim : NamedReceipt.Claim}
    (confirmation : NamedReceipt.Confirmed claim)
    {worker receiver : DestinationObservation Artifact String}
    (source : Coherent claim.table worker.references worker.resolve worker.accepted)
    (target : Coherent confirmation.retained.observation.table
      receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver {claim.root} := by
  convert transfer_of_receipt confirmation.retained.observation
    (agreesOnRows_of_sameMetadata confirmation.exactMetadata) source target using 1
  rw [confirmation.roots]; ext; simp

private theorem resolves_in_view {table : Table} {view : DestinationObservation Artifact String}
    {x : Artifact} (coherent : Coherent table view.references view.resolve view.accepted)
    (resolved : resolve table x.path = some x) : view.resolve x.path = some x := by
  obtain ⟨row, found, eq⟩ := Option.map_eq_some_iff.mp resolved
  exact (coherent found).1.trans (congrArg some eq)

/-- At one worker observation the selected output and a named receipt for
its path must designate the same exact artifact. At one receiving observation
the confirmations together transfer the selected answer. Both observations
and the attribution of each claim to a name are supplied by the caller. -/
public theorem Selected.named_transfer {request : Capabilities.Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin)
    {worker receiver : DestinationObservation Artifact String}
    (source : Coherent origin.table worker.references worker.resolve worker.accepted)
    (confirmed : ∀ i, ∃ (claim : NamedReceipt.Claim) (result : NamedReceipt.Confirmed claim),
      claim.root.path = (selected.result.output i).path ∧
      Coherent claim.table worker.references worker.resolve worker.accepted ∧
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
      (recordedView table).accepted := by
  intro path row found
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
  have matched (x : Artifact) (hx : x ∈ reachable) :
      receiver.resolve x.path = some x ∧ receiver.references x = recorded.references x := by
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
  intro roots
  rw [RetentionRelease.usable_after_collection_iff, RetentionRelease.protects_image, usable_iff]
  have joint : referenceClosure view.resolved.refersTo (roots.image active) =
      ⋃ i ∈ active, referenceClosure (recordedView (pins i).original).resolved.refersTo
        {a | a ∈ (pins i).observation.roots} := by
    rw [← RetentionRelease.protects_image, SetRel.image_eq_biUnion]
    refine Set.iUnion₂_congr fun i hold => ?_
    rw [← (retained_closure (pins i) (coherent i hold)).1]
    simpa [SetRel.image_eq_biUnion, roots] using RetentionRelease.protects_image view.resolved.refersTo roots {i}
  rw [joint, and_iff_right]
  exact Set.iUnion_subset fun i => Set.iUnion_subset fun hold => (retained_closure (pins i) (coherent i hold)).2

end Hydra.Store.PublicationRefinement

/-! ## Rechecking a receiving store after a lost reply -/

namespace Hydra.Store.PublicationRecovery

open Capabilities PublicationEvidence PublicationRefinement

/-- Compare a fresh observation with the expected operation and its receiving
capture. Compare the original receiving rows, since an origin may also
contain intermediate derivations. Check only the paths of the selected
roots here. The two closure checks determine their exact NAR identities. -/
public def checkRecovery (previous : Receipt) (key : String) (reference : ByteArray)
    (tag : String) (pin : Retention.Retained) : Bool :=
  decide (pin.handle.key = key ∧ pin.handle.reference = reference ∧
    pin.handle.destination = previous.scope.destination ∧
    pin.observation.scope.destination = previous.scope.destination ∧
    pin.observation.scope.observation = tag ∧
    pin.observation.scope.storeDir = previous.scope.storeDir ∧
    pin.observation.selector = previous.selector ∧
    pin.observation.roots.map Artifact.path = previous.roots.map Artifact.path ∧
    sameMetadata previous.table pin.original = true)

private theorem root_resolves (receipt : Receipt) {root : Artifact} (member : root ∈ receipt.roots) :
    resolve receipt.table root.path = some root := by
  have checked := receipt.checked
  simp only [checkClosure, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at checked
  exact of_decide_eq_true (checked.1.2 root member)

private theorem roots_eq (live previous : Receipt)
    (paths : live.roots.map Artifact.path = previous.roots.map Artifact.path)
    (rows : live.table.toList = previous.table.toList) :
    live.roots = previous.roots := by
  refine Array.ext (by simpa using congrArg Array.size paths) fun i left right => Option.some.inj ?_
  have path : live.roots[i].path = previous.roots[i].path := by
    simpa [Array.getElem?_eq_getElem left, Array.getElem?_eq_getElem right] using congrArg (fun a => a[i]?) paths
  rw [← root_resolves live (Array.getElem_mem left), ← root_resolves previous (Array.getElem_mem right), path]
  unfold resolve; rw [sameMetadata_lookup (first := live.table) (second := previous.table) (decide_eq_true rows)]

variable {request : Request String String} {transcript : Realization.ChainObservation}
  {origin previous : Receipt} {expected : Scope} {selector key tag : String}
  {reference : ByteArray} {pin : Retention.Retained}

/-- An exact recovered reference and matching receiving metadata suffice to
rerun the destination check on the original selection. Only the observation
label changes. The tag identifies the requested view, without asserting
when that observation occurred. -/
public theorem checkRecovery_destination (selected : Selected request transcript origin)
    (historical : checkDestination selected expected selector previous = true)
    (recovered : checkRecovery previous key reference tag pin = true) :
    pin.handle.key = key ∧ pin.handle.reference = reference ∧
    pin.handle.destination = expected.destination ∧
    checkDestination selected { expected with observation := tag } selector pin.observation = true := by
  obtain ⟨bound, exactRef, owner, destination, observation, directory, store, paths, metadata⟩ := of_decide_eq_true recovered
  have rows : pin.observation.table.toList = previous.table.toList :=
    ((of_decide_eq_true metadata).trans (of_decide_eq_true pin.exactMetadata)).symm
  have roots := roots_eq _ _ paths rows
  refine ⟨bound, exactRef, owner.trans (checkDestination_scope selected historical).1, ?_⟩
  simp only [checkDestination, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    agreesOnRows, roots, rows, destination, observation, directory, store] at historical ⊢
  obtain ⟨⟨⟨⟨⟨⟨dest, _⟩, dir⟩, namespaceEq⟩, sel⟩, outputs⟩, metadataEq⟩ := historical
  exact ⟨⟨⟨⟨⟨⟨dest, trivial⟩, dir⟩, namespaceEq⟩, sel⟩, outputs⟩, metadataEq⟩

/-- At a coherent observation of the recovered pin, the exact selected
roots survive a loss of availability precisely when the loss misses their
joint dependency closure. Declarations and resolutions stay fixed. Extra
rows in the receiving certificate need not survive. This criterion concerns
the receiver alone, independently of the origin's current availability. -/
public theorem usable_after_collection_iff (selected : Selected request transcript origin)
    (historical : checkDestination selected expected selector previous = true)
    (recovered : checkRecovery previous key reference tag pin = true)
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent pin.observation.table view.references view.resolve view.accepted)
    (collected : Set Artifact) :
    AddressedClosure.usable view.references view.resolve (view.accepted \ collected)
      (Set.range selected.result.output) ↔
    Disjoint (Availability.referenceClosure
      (fun source target => ∃ address ∈ view.references source, view.resolve address = some target)
      (Set.range selected.result.output)) collected := by
  have checked := (checkRecovery_destination selected historical recovered).2.2.2
  have usable := checkDestination_usable selected (observation := view) checked coherent
  let edges := fun source target => ∃ address ∈ view.references source, view.resolve address = some target
  have criterion := fun accepted => AddressedClosure.usable_iff_resolved_usable_and_total
    view.references view.resolve accepted (Set.range selected.result.output) edges (fun _ _ => Iff.rfl)
  obtain ⟨present, total⟩ := (criterion _).mp usable
  rw [criterion, Availability.usable_iff, Set.subset_sdiff]
  exact ⟨fun reached => reached.1.2,
    fun disjoint => ⟨⟨(Availability.usable_iff ..).mp present, disjoint⟩, total⟩⟩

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
  refine ⟨fun t => if t = 1 then ∅ else view.accepted, rfl, rfl, ?_, coherent, ?_⟩
  · intro path data found
    rw [sameMetadata_lookup metadata, pin.metadata_eq] at found
    exact coherent found
  · intro continuous
    obtain ⟨_, roots, accepted, _⟩ :=
      (AddressedClosure.usable_iff_exists_closed_subset ..).mp (continuous 1 ⟨by decide, by decide⟩)
    have nonempty : pin.observation.roots ≠ #[] := fun empty => by
      have checked := pin.observation.checked
      simp [checkClosure, empty] at checked
    obtain ⟨_, member⟩ := Array.exists_mem_of_ne_empty _ nonempty
    exact accepted (roots member)

end Hydra.Store.PublicationRecovery
