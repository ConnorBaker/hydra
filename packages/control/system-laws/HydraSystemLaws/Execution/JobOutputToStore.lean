module

public import HydraSystemLaws.Store.PublicationRefinement
public import HydraSystemLaws.Store.PublicationRefinement.Joint

/-!
# Job output to store refinement

Composes audited generated realization acceptance
(`auditGenerated_accepted_iff`), cited joint receiving capture
(`Selected.cited_publication`, `Joint.transfer`) over one shared realization,
receipt, history, and receiver view.
-/

namespace Hydra.Execution.JobOutputToStore

open Hydra.Agent.NixInvocation
open Hydra.Evaluation
open Hydra.Evaluator
open Hydra.JobPublication
open Hydra.Realization
open Hydra.Realization.Acceptance
open Hydra.Store
open Hydra.Store.Capabilities
open Hydra.Store.PublicationEvidence
open Hydra.Store.PublicationRefinement
open Hydra.Store.Realization
open Hydra.WP

/-- End-to-end job-output-to-store refinement over one shared
`(genResult, selected, originReceipt, receiving, history, observation)` tuple,
uniting:
1. Audited one-step generated-derivation acceptance
   (`auditGenerated_accepted_iff`).
2. Historical citation of the exact selected outputs through
   `Selected.cited_publication`.
3. Exact receiving roots and single-view `Joint.transfer` of the entire named
   selection to a coherent receiver. -/
public theorem job_output_to_store
    {I P : Type*}
    {nix dir : System.FilePath} {originClient targetClient : Nix.Client}
    {genJob : Iets.Job} {genName genTerminal : String}
    {additional : List String} {s₂ t₂ a₂ b₂ : World}
    {genResult : GeneratedResult} {rows : List TraceRow}
    {request : Request String String} {originReceipt : Receipt}
    {selected : Selected request genResult.chain originReceipt}
    (genRun : Generated nix originClient targetClient dir genJob genName genTerminal s₂ t₂
      genResult additional)
    (auditOk : auditGenerated nix genResult selected a₂ = .ok rows b₂)
    (policy : Policy (Evidence I String String Artifact P)) (input : I)
    (evidence : Evidence I String String Artifact P)
    (agrees : ∀ drv output path, TraceRow.named drv output path ∈ rows →
      evidence.interpretation.output drv output =
        PublicationEvidence.resolve originReceipt.table path)
    (genClassify : Artifact → Option String)
    (generatedCls : ∀ child,
      PublicationEvidence.resolve originReceipt.table selected.result.terminal = some child →
        genClassify child = some selected.result.terminal)
    {Fact Invocation Id Key Provenance JobName Job Diagnostic : Type*}
    {history : MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic}
    {invocation : Invocation} {jobName : JobName}
    {source : InputObservation Id Key Provenance} {histJob : Job}
    (member : history.lookup invocation jobName = some (source, histJob))
    (root : Job → String) (requested : request.root = root histJob)
    (allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Interpretation String String Artifact))
    (facts : Set Fact)
    (admitted : (exactView genResult.chain.observed originReceipt.table).outputs ∈
      allowed source histJob facts)
    (exactCls : ∀ artifact drv,
      (exactView genResult.chain.observed originReceipt.table).asDerivation artifact = some drv →
        genClassify artifact = some drv)
    {expectedScope : PublicationEvidence.Scope} {selector : String} {receiving : Receipt}
    {observation : DestinationObservation Artifact String}
    (delivery : Protocol.JointObservation.Delivered Joint.check
      (Joint.Query.mk selected expectedScope selector) receiving)
    (sourceCoherent : Coherent originReceipt.table observation.references
      observation.resolve observation.accepted)
    (targetCoherent : Coherent receiving.table observation.references
      observation.resolve observation.accepted) :
    (selected.result.output ∈ admissibleResults
        (Hydra.Realization.Acceptance.allowed policy input genJob.drvPath)
        genClassify genJob.drvPath request.chain request.names {evidence} ↔
      Accepts policy input genJob.drvPath evidence) ∧
    (source, selected.result.output) ∈ citedResults history invocation jobName
        (fun src j => directResults (allowed src j) genClassify (root j)
          request.chain request.names observation) facts ∧
    {x | x ∈ receiving.roots} = Set.range selected.result.output ∧
    Transfer observation observation (Set.range selected.result.output) := by
  have accepted := auditGenerated_accepted_iff
    genRun auditOk policy input evidence agrees genClassify generatedCls
  have checked := Protocol.JointObservation.delivered_iff.mp delivery
  have cited := selected.cited_publication history member root requested allowed facts admitted
    genClassify exactCls (by simpa [Joint.check] using checked) targetCoherent
  exact ⟨accepted, cited, Joint.roots_eq delivery,
    Joint.transfer delivery sourceCoherent targetCoherent⟩

end Hydra.Execution.JobOutputToStore
