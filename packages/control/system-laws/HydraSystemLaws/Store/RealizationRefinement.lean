module

public import HydraSystemLaws.Store.PublicationRefinement
public import HydraNixExecutionLaws.NixExecutionBoundary.JointFence

/-!
# End-to-end Nix realization refinement

Composes direct `realizeFrom` provenance, joint per-output demand checking
(`Bundle.checkDemand`), audited one-step generated-derivation acceptance, and
local static named-demand completion across restarts.
-/

namespace Hydra.Store.RealizationRefinement

open Hydra.Store Hydra.Store.PublicationEvidence Hydra.Store.PublicationRefinement
open Hydra.Store.Realization Hydra.Store.Capabilities
open Hydra.Agent Hydra.Agent.NixInvocation
open Hydra.Agent.NixExecutionBoundary.NamedDemand
open Hydra.Realization Hydra.Realization.Acceptance
open Hydra.WP

/-- End-to-end refinement for Nix realization provenance and admissibility:
1. A direct `realizeFrom` call preserves the full `Built` command trace
   (staging when origin and target differ, target derivation query, and build),
   target client, store directory, derivation path, and declared output
   agreement with `job.outputs`.
2. Combining per-output worker bundles via `Bundle.checkDemand` establishes
   agreement on client, store directory, derivation path, selected outputs,
   demanded siblings, and complete coverage of every demanded name.
3. For an audited one-step generated build, under provider agreement on the
   named trace rows and classification of the generated NAR at the origin
   table, admissibility of the selected outputs equals acceptance of the
   evidence record for the original input and derivation root.
4. For a local static named demand, `session.complete` binds the expected
   reference, protected `Joined` records across reads, a fresh joint
   `PublicationEvidence.capture`, confirmation, guarded worker resolution
   (`.committed` or `.alreadyCommitted`), and the terminal ledger read. -/
public theorem nix_realization_refinement
    {I P : Type*}
    {nix dir : System.FilePath} {originClient targetClient : Nix.Client}
    {directJob : Hydra.Evaluator.Iets.Job} {directOutput : String}
    {trace : Option Hydra.Agent.NixActivities.Observer}
    {s₁ t₁ : World} {directResult : Bundle}
    (directOk : realizeFrom nix originClient targetClient dir directJob directOutput trace s₁ =
      .ok directResult t₁)
    {terminalBundle : Bundle} {names : List String} {calls : List Bundle}
    (demandOk : terminalBundle.checkDemand names calls = true)
    {genJob : Hydra.Evaluator.Iets.Job} {genName genTerminal : String}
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
    (classify : Artifact → Option String)
    (generatedCls : ∀ child,
      PublicationEvidence.resolve originReceipt.table selected.result.terminal = some child →
        classify child = some selected.result.terminal)
    {session : Session} {handle : Hydra.Agent.Control.DispatchHandle}
    {expected : ByteArray} {demandTerminal : Terminal} {s₃ t₃ : World}
    (completedOk : session.complete handle expected s₃ = .ok (some demandTerminal) t₃) :
    (Built nix originClient targetClient dir directJob directOutput trace s₁ t₁ directResult ∧
      directResult.derivationPath = directJob.drvPath ∧
      directResult.client = targetClient ∧ directResult.storeDir = dir ∧
      ∃ path, directResult.outputs = #[(directOutput, path)] ∧
        Hydra.Evaluator.Outputs.agrees directJob.outputs directOutput path = true) ∧
    ((∀ worker ∈ calls, worker.client = terminalBundle.client ∧
        worker.storeDir = terminalBundle.storeDir ∧
        worker.derivationPath = terminalBundle.derivationPath ∧
        (∀ name path, (name, path) ∈ worker.outputs →
          name ∈ names ∧ terminalBundle.output? name = some path) ∧
        (∀ name path, (name, path) ∈ worker.reportedOutputs →
          name ∈ names → terminalBundle.output? name = some path)) ∧
      ∀ name ∈ names, ∃ worker ∈ calls, (worker.output? name).isSome) ∧
    (selected.result.output ∈ admissibleResults (allowed policy input genJob.drvPath)
      classify genJob.drvPath request.chain request.names {evidence} ↔
      Accepts policy input genJob.drvPath evidence) ∧
    (expected = demandTerminal.reference ∧ Joined session handle demandTerminal ∧
      ∃ original fresh a b c result d e, Joined session handle original ∧
        original.rows = demandTerminal.rows ∧ original.reference = demandTerminal.reference ∧
        PublicationEvidence.capture session.target.config.nix session.target.client
          (scope (session.directory.identity (binding handle)) "completion")
          original.roots none a = .ok fresh b ∧
        Nonempty (Confirmed (subject session.origin session.directory.name handle)
          original session.target.client fresh) ∧
        session.worker.Guard handle (.succeeded demandTerminal.reference) result b c ∧
        (result = .committed ∨ result = .alreadyCommitted) ∧
        session.ledger.read handle.key d = .ok (.terminal (.succeeded demandTerminal.reference)) e) := by
  have built := realized directOk
  exact ⟨⟨built, built.selection⟩,
    Bundle.checkDemand_iff.mp demandOk,
    auditGenerated_accepted_iff genRun auditOk policy input evidence agrees classify generatedCls,
    completed completedOk⟩

end Hydra.Store.RealizationRefinement
