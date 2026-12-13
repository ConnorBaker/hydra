import Hydra
import VersoBlueprint.PreviewManifest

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
