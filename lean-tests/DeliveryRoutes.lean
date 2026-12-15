import HydraDelivery.Store.NamedReceipt.Receiver
import HydraCompletionApi.ResourceReservation.Json

/-! Hold the authenticated order and receiver fixed across isolated trials.
The fixture provisions the route locally. Only the receiver checks and pins. -/

open Hydra.Store Hydra.Controller.NamedDelivery

private def ident (digit : Char) := String.ofList (List.replicate 64 digit)

def main (args : List String) : IO Unit := do
  let [nix, store, target, directory, source, mode] := args |
    throw (IO.userError "expected NIX NIX-STORE TARGET DIRECTORY SOURCE MODE")
  let report ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
  let token ← IO.ofExcept (report.getObjValAs? String "reference")
  let claim ← IO.ofExcept (NamedReceipt.decode report token)
  let launch ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"worker", "/nix/store/fixture.drv", "out", some claim.root.path,
      some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨launch, #[]⟩)
  let order : Order := ⟨"receiver", directory, ident '0', ident 'f', "1", "0", "4", "2", "7",
    descriptor, token, report⟩
  let client : Nix.Client := ⟨store, target⟩
  let (registry, _) ← Retention.openLocal nix client directory claim.destination "/nix/store"
  let transfers ← IO.mkRef 0
  let call ← NamedReceipt.Receiver.openCallWith order registry fun scope root table => do
    transfers.modify (· + 1)
    unless scope.destination == token && root == claim.root &&
        PublicationEvidence.sameMetadata table claim.table do
      throw (IO.userError "changed transfer request")
    unless mode == "noop" do
      NamedReceipt.cacheTransfer nix ⟨store, source⟩ client scope root table
  let other ← IO.ofExcept (prepare { order with operation := "5" } none)
  let publish : Publish := fun _ => throw (IO.userError "unexpected publication")
  unless (← other.run call publish).isNone && (← transfers.get) == 0 do
    throw (IO.userError "changed order escaped refusal")
  let session ← IO.ofExcept (prepare order none)
  let .need ← session.send call .probe | throw (IO.userError "expected a cold receiver")
  let published ← IO.mkRef 0
  let result ← (session.run call (fun _ => published.modify (· + 1))).toBaseIO
  unless (← published.get) == 1 && (← transfers.get) == 1 do
    throw (IO.userError "expected one publication request and one transfer")
  match result with
  | .error e =>
    unless (← registry.lookupReference claim.key).isNone do
      throw (IO.userError "a failed delivery installed a binding")
    let .need ← session.send call .probe | throw (IO.userError "failed delivery claimed success")
    throw e
  | .ok none => throw (IO.userError "valid order was refused")
  | .ok (some ack) =>
    unless mode == "install" do throw (IO.userError "unexpected transfer success")
    let observed ← IO.ofExcept (prepare order (some ack.reference))
    let some fresh ← observed.run call publish | throw (IO.userError "pinned observation refused")
    unless fresh.reference == ack.reference && (← transfers.get) == 1 do
      throw (IO.userError "replay switched binding or transferred again")
    let handle ← IO.ofExcept (Retention.Handle.decodeReference fresh.reference.toUTF8)
    let some (live, attachments) ← registry.observeSelectedWithAttachments #[handle] "comparison" |
      throw (IO.userError "failed to verify the final receiving view")
    unless live.scope.destination == claim.destination && live.scope.observation == "comparison" &&
        live.scope.storeDir == registry.storeDir && live.selector == target &&
        live.roots == #[claim.root] && attachments == #[none] &&
        PublicationEvidence.sameObservation live.table claim.table do
      throw (IO.userError "different receiving observation")
    IO.println fresh.json.compress
