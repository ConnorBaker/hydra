import VersoBlueprint.PreviewManifest

namespace HydraDocs.Publishing.Exchanges

open Lean Meta Informal

/-- Explicit list of canonical protocol definitions required to have direct Blueprint
declaration links. Specialized instantiations and helper LTS wrappers are not forced
into separate Blueprint claims. -/
def canonicalProtocols : Array Name := #[
  `Hydra.Protocol.AuthorityCall.exchange,
  `Hydra.Protocol.Discovery.admitBeforeFinish,
  `Hydra.Protocol.ReceiptHandoff.exchange,
  `Hydra.Protocol.JointObservation.exchange,
  `Hydra.Protocol.JobsetGateway.exchange,
  `Hydra.Protocol.WarmPool.exchange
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
