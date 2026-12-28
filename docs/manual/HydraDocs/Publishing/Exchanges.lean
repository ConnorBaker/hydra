import VersoBlueprint.PreviewManifest

namespace HydraDocs.Publishing.Exchanges

open Lean Meta Informal

/-- Explicit list of canonical protocol definitions required to have direct Blueprint
declaration links. Specialized instantiations and helper LTS wrappers are not forced
into separate Blueprint claims. -/
def canonicalProtocols : Array Name := #[
  `Hydra.Protocol.AuthorityCall.caller,
  `Hydra.Protocol.AuthorityCall.network,
  `Hydra.Protocol.AsyncAuthorityCall.Dispatch.transport,
  `Hydra.Protocol.AuthorityCall.exchange,
  `Hydra.Protocol.CompletionRecovery.exchange,
  `Hydra.Protocol.Dialogue.exchange,
  `Hydra.Protocol.Discovery.admitBeforeFinish,
  `Hydra.Protocol.EvaluationPages.exchange,
  `Hydra.Protocol.EvaluationPrelaunch.exchange_trace,
  `Hydra.Protocol.EvaluationShard.exchange,
  `Hydra.Protocol.EvaluationStart.retryable,
  `Hydra.Protocol.AsyncEvaluationStart.dispatch,
  `Hydra.Protocol.JobsetGateway.callerTraces,
  `Hydra.Protocol.JobsetGateway.checked_exchange,
  `Hydra.Protocol.JobsetRegistration.Service.exchange_iff,
  `Hydra.Protocol.JobsetRegistryRead.exchange_trace,
  `Hydra.Protocol.JointObservation.exchange_iff,
  `Hydra.Protocol.NamedAuthority.exchange_iff,
  `Hydra.Protocol.NamedDelivery.exchange_iff,
  `Hydra.Protocol.Placement.Service.exchange_iff,
  `Hydra.Protocol.Placement.Upload.Global.exchange,
  `Hydra.Protocol.Progress.exchange,
  `Hydra.Protocol.ReceiptHandoff.delivered_iff,
  `Hydra.Protocol.Reconciliation.Cycle.exchange,
  `Hydra.Protocol.ReportMaterialization.Batch.exchange_trace,
  `Hydra.Protocol.ReportMaterialization.exchange,
  `Hydra.Protocol.ReportMaterialization.Ordered.exchange_trace,
  `Hydra.Protocol.ReservationGrant.retryable,
  `Hydra.Protocol.WarmPool.exchange,
  `Hydra.Protocol.WorkerControl.Exchange.exchange
]

/-- Require a direct declaration link in the emitted manual for each canonical protocol.
This checks discoverability independently of any proof or correspondence status. -/
def check (manifest : PreviewManifest.File) : IO Unit := do
  let mut cited : NameSet := {}
  for preview in manifest.previews do
    for ref in (preview.codeData.map (·.externalDecls)).getD #[] do
      if ref.present then cited := cited.insert ref.canonical
  for name in canonicalProtocols do
    unless cited.contains name do
      throw <| IO.userError s!"Missing Blueprint declaration link for canonical protocol {name}"

end HydraDocs.Publishing.Exchanges
