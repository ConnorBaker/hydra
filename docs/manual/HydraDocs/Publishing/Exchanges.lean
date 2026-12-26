import VersoBlueprint.PreviewManifest

namespace HydraDocs.Publishing.Exchanges

open Lean Meta Informal

/-- Explicit list of canonical protocol definitions required to have direct Blueprint
declaration links. Specialized instantiations and helper LTS wrappers are not forced
into separate Blueprint claims. -/
def canonicalProtocols : Array Name := #[
  `Hydra.Protocol.AuthorityCall.Dep.exchange,
  `Hydra.Protocol.AuthorityCall.exchange,
  `Hydra.Protocol.CompletionRecovery.exchange,
  `Hydra.Protocol.Dialogue.exchange,
  `Hydra.Protocol.Discovery.admitBeforeFinish,
  `Hydra.Protocol.EvaluationPages.exchange,
  `Hydra.Protocol.EvaluationPrelaunch.exchange_trace,
  `Hydra.Protocol.EvaluationShard.exchange,
  `Hydra.Protocol.EvaluationStart.exchange,
  `Hydra.Protocol.JobsetGateway.exchange,
  `Hydra.Protocol.JobsetRegistration.Service.exchange_iff,
  `Hydra.Protocol.JobsetRegistryRead.exchange_trace,
  `Hydra.Protocol.JointObservation.exchange,
  `Hydra.Protocol.NamedAuthority.exchange_iff,
  `Hydra.Protocol.NamedDelivery.exchange_iff,
  `Hydra.Protocol.Placement.Service.exchange_iff,
  `Hydra.Protocol.Placement.Upload.Global.exchange,
  `Hydra.Protocol.Progress.exchange,
  `Hydra.Protocol.ReceiptHandoff.exchange,
  `Hydra.Protocol.Reconciliation.Cycle.exchange,
  `Hydra.Protocol.ReportMaterialization.Batch.exchange_trace,
  `Hydra.Protocol.ReportMaterialization.exchange,
  `Hydra.Protocol.ReportMaterialization.Ordered.exchange_trace,
  `Hydra.Protocol.ReservationGrant.exchange,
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
