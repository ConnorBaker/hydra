import HydraDeliveryFiles.NamedDelivery.Files
import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraDeliveryRpc.NamedDelivery.Grpc

/-! Exercise the real receiver's Probe and Observe against its provisioned order.
Installation uses the separate protected issuer's configured-cache command. -/

open Lean Hydra.Controller.NamedDelivery Hydra.Store

def main (args : List String) : IO Unit := do
  let [host, portText, nix, nixStore, directory, orderFile, audit] := args
    | throw (IO.userError "expected listener address, local store tools, receiving registry, order and audit")
  let some port := portText.toNat? | throw (IO.userError "invalid receiver port")
  unless 0 < port && port < UInt16.size do throw (IO.userError "invalid receiver port")
  let order : Order ← Command.readExact orderFile
  let claim ← IO.ofExcept order.check
  let (registry, _) ← Retention.openLocal nix ⟨nixStore, "local"⟩ directory claim.destination "/nix/store"
  let call ← NamedReceipt.Receiver.openCallWith order registry fun _ _ _ =>
    throw (IO.userError "this listener serves only the independently installed cache receipt")
  Grpc.serve host port.toUInt16 1048576 fun request => do
    IO.FS.withFile audit .append fun file => file.putStrLn (toJson request.action).compress
    if let .install := request.action then return ⟨request, .refused⟩
    call request
