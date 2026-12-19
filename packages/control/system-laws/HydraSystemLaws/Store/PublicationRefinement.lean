module

public import HydraEvaluationLaws.Execution.JobPublication
public import HydraStore.PublicationSelection
public import HydraStoreNixLaws.RealizationRefinement
public import HydraStoreLaws.Capabilities
public import HydraStoreNixLaws.RealizationObservations
public import HydraStoreNixLaws.RealizationRefinement.GeneratedInvocation
import HydraNixLaws.Realization
import all HydraStoreNixLaws.RealizationRefinement.GeneratedInvocation
import HydraFoundationProof.WP
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraStore.PublicationSelection
import all HydraStoreApi.AdmissibleRealization
import Std.Data.TreeMap.Lemmas

namespace Hydra.Store.PublicationRefinement

open Capabilities PublicationEvidence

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
  obtain ⟨path, _, found⟩ := Option.bind_eq_some_iff.mp supplies
  rwa [resolve_path found]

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
    {receiving : Receipt} {observation : JobPublication.DestinationObservation Artifact String}
    (checked : checkDestination selected expected selector receiving = true)
    (coherent : Coherent receiving.table observation.references observation.resolve observation.accepted) :
    AddressedClosure.usable observation.references observation.resolve observation.accepted
      (Set.range selected.result.output) := by
  have roots : receiving.roots.toList.toFinset = selected.result.roots := by
    simp only [checkDestination, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact checked.1.2
  convert receiving.usable coherent using 1
  rw [← selected.result.coe_roots, ← roots]
  ext artifact
  simp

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
  obtain ⟨⟨⟨⟨⟨⟨destination, observation⟩, storeDir⟩, _⟩, selector⟩, _⟩, metadata⟩ := checked
  exact ⟨destination, observation, storeDir, selector, metadata⟩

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
    (source, selected.result.output) ∈ JobPublication.citedResults history invocation name
      (fun source job => Hydra.Realization.admissibleResults (allowed source job) classify
        (root job) request.chain request.names) facts := by
  obtain ⟨reach, supplied⟩ := Request.select_eq_some_iff.mp selected.checked
  have reached := (exactView transcript.observed origin.table).resolveChain_of_classified
    classify classified reach
  rw [requested] at reached
  exact ⟨job, member, _, admitted, selected.result.terminal, reached, supplied⟩

/-- A selected Nix transcript and a matching receiving capture establish a
published answer for a historical job. The caller supplies the resolution
of the reported job, the acceptance policy for the exact origin view, and
the correspondence of the receiving capture to one store observation. -/
public theorem Selected.cited_publication
    {expected : Scope} {selector : String} {receiving : Receipt}
    {observation : JobPublication.DestinationObservation Artifact String}
    (checked : checkDestination selected expected selector receiving = true)
    (coherent : Coherent receiving.table observation.references observation.resolve observation.accepted) :
    (source, selected.result.output) ∈ JobPublication.citedResults history invocation name
      (fun source job => JobPublication.directResults (allowed source job) classify (root job)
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
  intro name path
  have exactPath := selected.terminalOutputs name
  constructor
  · rintro ⟨worker, included, seen⟩
    exact Option.some.inj (((agree worker included).2.2.2.1 _ _ seen).2.symm.trans exactPath)
  · rintro rfl
    obtain ⟨worker, included, found⟩ := covered _ ((demand _).mpr name.property)
    obtain ⟨reported, read⟩ := Option.isSome_iff_exists.mp found
    have seen := Realization.Bundle.output_mem read
    have same := Option.some.inj (((agree worker included).2.2.2.1 _ _ seen).2.symm.trans exactPath)
    exact ⟨worker, included, same ▸ seen⟩

section

open Hydra.Agent.NixInvocation
open Hydra.Realization Hydra.Realization.Acceptance
open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : World}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {b : α} {s t : World}
    (h : IO.ofExcept x s = .ok b t) : x = .ok b ∧ s = t := by
  cases x with
  | error e =>
    exfalso
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen
    contradiction
  | ok a =>
    have ⟨h1, h2⟩ : a = b ∧ s = t := by
      apply Triple.of_ok h
      set_option experimental.vcgen true in vcgen
      · rename_i _ heq _ _; cases heq; assumption
      · assumption
    exact ⟨congrArg Except.ok h1, h2⟩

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
  unfold auditGenerated at audit
  simp only [root, client, store, output, requested] at audit
  obtain ⟨reply, u, queried, rest⟩ := eio_bind_ok audit
  split at rest
  case isFalse =>
    obtain ⟨_, _, thrown, _⟩ := eio_bind_ok rest
    exact (eio_throw_ok thrown).elim
  rename_i zero
  obtain ⟨parsed, v, decoded, rest⟩ := eio_bind_ok rest
  obtain ⟨read, rfl⟩ := io_ofExcept_ok decoded
  split at rest
  case isFalse =>
    obtain ⟨_, _, thrown, _⟩ := eio_bind_ok rest
    exact (eio_throw_ok thrown).elim
  rename_i accepted
  obtain ⟨rfl, rfl⟩ := eio_pure_ok rest
  unfold Selected.checkTrace at accepted
  split at accepted
  case isFalse => cases accepted
  obtain ⟨start, chain, matchesRows⟩ := of_decide_eq_true accepted
  exact ⟨start, chain, _, matchesRows, reply, queried, eq_of_beq zero, read⟩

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
  have extendsRoot := (Realization.observeGeneratedChain_sound accepted).1
  have reported := (Interpretation.extends_iff ..).mp extendsRoot _ _ _
    ((result.producer.interpretation_output_iff ..).mpr ⟨rfl, output⟩)
  rw [producer.selection.1, ← root, ← selected.terminal] at reported
  have reached := (Request.select_eq_some_iff.mp selected.checked).1
  rw [chain, Interpretation.resolveChain_cons] at reached
  obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.mp reached
  obtain ⟨child, produced, _⟩ := Option.bind_eq_some_iff.mp first
  have resolved := produced
  rw [exactView_output, reported, Option.bind_some] at resolved
  refine ⟨child, resolved, produced, ?_, ?_⟩
  · rw [resolve_path resolved, perm.mem_iff]
    exact List.mem_cons_self
  intro n
  refine ⟨selected.output_origin n, ?_⟩
  rw [resolve_path resolved, perm.mem_iff]
  have member : n.val ∈ terminal :: additional := List.mem_toFinset.mp (same.symm ▸ n.property)
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨(n.val, (selected.result.output n).path),
    List.mem_map.mpr ⟨⟨n.val, member⟩, List.mem_attach .., rfl⟩, rfl⟩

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
  have first := agrees _ _ _ link
  rw [root, resolve_path found, found] at first
  rw [answer_iff]
  constructor
  · rintro ⟨other, member, accepted, _⟩
    exact Set.mem_singleton_iff.mp member ▸ accepted
  · intro accepted
    refine ⟨e, rfl, accepted, selected.result.terminal, ?_, ?_⟩
    · simp only [chain, Interpretation.resolveChain_cons, first, Option.bind_some,
        generated child found, Interpretation.resolveChain_nil]
    · intro n
      obtain ⟨resolved, present⟩ := outputs n
      rw [resolve_path found] at present
      exact (agrees _ _ _ present).trans resolved

end

end Hydra.Store.PublicationRefinement
