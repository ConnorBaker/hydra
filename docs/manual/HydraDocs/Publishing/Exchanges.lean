import HydraAuthoritySession.Execution.Protocol.CompletionRecovery
import HydraAuthoritySession.Execution.Protocol.CompletionSession
import HydraAuthoritySession.Execution.Protocol.Reconciliation
import HydraAuthoritySession.Protocol.CompletionSession
import HydraAuthoritySession.Protocol.ReservationGrant
import HydraDeliveryNixLaws.Protocol.NamedDelivery
import HydraDeliverySession.Protocol.NamedDelivery
import HydraDirectorySession.Protocol.ExecutorRegistration
import HydraDocs.Protocols
import HydraElasticitySession.Protocol.WarmPool
import HydraEvaluationSession.Protocol.AsyncEvaluationStart
import HydraEvaluationSession.Protocol.EvaluationPages
import HydraEvaluationSession.Protocol.EvaluationPrelaunch
import HydraEvaluationSession.Protocol.EvaluationShard
import HydraEvaluationSession.Protocol.EvaluationStart
import HydraEvaluationLaws.Protocol.EvaluationStartEdit
import HydraEvaluationSession.Protocol.EvaluationSweeps
import HydraEvaluationLaws.Protocol.EvaluationSweeps.Causality
import HydraEvaluationSession.Protocol.PagedReportDelivery
import HydraEvaluationSession.Protocol.RangeSession
import HydraEvaluationSession.Protocol.RangeSession.Global
import HydraJobsetLaws.Protocol.JobsetGateway.Handler
import HydraJobsetLaws.Protocol.JobsetGateway.Occurrence
import HydraJobsetSession.Protocol.JobsetGateway
import HydraJobsetSession.Protocol.JobsetGateway.Service
import HydraPlacementSession.Protocol.Placement
import HydraPlacementSession.Protocol.Placement.Service
import HydraPlacementSession.Protocol.PlacementUpload
import HydraRegistryLaws.Protocol.JobsetRegistryRead.Projection
import HydraSessions.AuthorityCall
import HydraSessions.AuthorityCall.Projection
import HydraSessions.AuthorityCall.Reply
import HydraSessions.Dialogue
import HydraSessions.Discovery
import HydraSessions.DiscoveryProjection
import HydraSessions.EndpointSteps
import HydraSessions.JointObservation
import HydraSessions.Progress
import HydraSessions.ReceiptHandoff
import HydraSessions.ReceiptHandoff.Retention
import HydraSessions.RequestReply
import HydraWorkerSession.Protocol.EvaluationSettlement
import HydraWorkerSession.Protocol.ManagedProgress
import HydraWorkerSession.Protocol.WorkerControl
import HydraWorkerSession.Protocol.WorkerControl.Exchange
import HydraWorkerSession.Protocol.WorkerControl.Joint
import HydraWorkerSession.Protocol.WorkerControl.Scoped
import VersoBlueprint.PreviewManifest
import HydraDirectoryLaws.Protocol.ExecutorRegistration
import HydraElasticityLaws.Protocol.WarmPool

namespace HydraDocs.Publishing.Exchanges

open Lean Meta Informal

/-- Public exchange definitions in the protocol namespace of Hydra's import closure.
Reduce abbreviations such as the global program type used by each protocol. -/
def producers : Array Name := by_elab
  let env ← getEnv
  let mut names := #[]
  for i in [:env.header.moduleNames.size] do
    unless env.header.moduleNames[i]!.getRoot.toString.startsWith "Hydra" do continue
    for name in env.header.moduleData[i]!.constNames do
      unless (`Hydra.Protocol).isPrefixOf name do continue
      if isPrivateName name || name.isInternal then continue
      let some info := env.find? name | continue
      unless info matches .defnInfo _ | .opaqueInfo _ do continue
      let head ← forallTelescopeReducing info.type fun _ result => do
        pure (← whnf result).getAppFn.constName?
      if head == some ``Cslib.LTS || head == some ``Cslib.Languages.Mech.Choreography then
        names := names.push name
  if names.isEmpty then throwError "No protocol definitions found in the Hydra import closure"
  return toExpr names

/-- Require a direct declaration link in the emitted manual. This checks
discoverability independently of any proof or correspondence status. -/
def check (manifest : PreviewManifest.File) : IO Unit := do
  let mut cited : NameSet := {}
  for preview in manifest.previews do
    for ref in (preview.codeData.map (·.externalDecls)).getD #[] do
      if ref.present then cited := cited.insert ref.canonical
  for name in producers do
    unless cited.contains name do
      throw <| IO.userError s!"Missing Blueprint declaration link for protocol {name}"

end HydraDocs.Publishing.Exchanges
