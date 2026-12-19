import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraDeliverySQLite.NamedDelivery.Registration
import HydraDeliveryFilesLaws.NamedDelivery.Command

/-! Consumer-side fixture. Recover the gateway's real SQLite selection and
registration. Supply synthetic retention metadata and a first confirmation
for this one winner. The gRPC peer accepts only a pinned observation. -/

open Lean Hydra.Store Hydra.Controller.NamedDelivery

private def reference (name dir dest : String) (id : Char) := (Json.mkObj [
  ("key", toJson name), ("destination", toJson dest), ("directory", toJson dir),
  ("identity", toJson (String.ofList (List.replicate 64 id)))]).compress

private def report (root ref tag : String) : Json :=
  let a : PublicationEvidence.Metadata := ⟨"root-hash", 17, #[]⟩
  let roots := #[Json.mkObj [("path", toJson root), ("narHash", toJson a.narHash),
    ("narSize", toJson a.narSize)]]
  Json.mkObj [("tag", toJson tag), ("reference", toJson ref), ("roots", toJson roots),
    ("closure", Json.mkObj [(root, toJson a)])]

def main (args : List String) : IO Unit := do
  let [sqlite, registrations, ledger, history, scope, ack, port] := args
    | throw (IO.userError "expected SQLite, registrations, ledger, history, scope, ACK and port")
  let some address := port.toNat? | throw (IO.userError "expected port")
  let limits := #[Hydra.Completion.ResourceReservation.Limit.mk "eval" 1, ⟨"build", 1⟩]
  let (citation, evidence, registration) ← SQLite.Registration.read sqlite registrations ledger
    history scope limits "demo" "native" "browser-token" 1 ["job"] "out"
  let some root := citation.path | throw (IO.userError "missing worker path")
  let [offer] := citation.offers.toList | throw (IO.userError "expected one offer")
  let key := "named-" ++ history ++ "-" ++ toString citation.request ++ "-0"
  let source := reference key "/work" "local" 'a'
  let received := reference ("received-" ++ key) "/dest" ("received:" ++ source) 'b'
  let worker := report root source "worker"
  let winner : Issue.Winner := ⟨history, scope, citation.request, 0, 0, offer,
    citation.derivation, "out", root, worker⟩
  let order ← IO.ofExcept (Issue.assemble ["job"] "out" citation winner ⟨"receiver", "/dest"⟩ source worker)
  let request : Issuance.Request := ⟨"receiver", "/dest", source, history, scope,
    ⟨registrations, "demo", "native", "browser-token", "1", ["job"], "out"⟩⟩
  let event : Issuance.Stored := ⟨⟨request, citation, evidence, order⟩, some winner, some registration⟩
  Command.save (ack ++ ".publication") event
  Command.save ack (Json.mkObj [("order", toJson order), ("report", report root received "first")])
  IO.FS.writeFile (ack ++ ".lock") ""
  unless (← Publication.loadAck ack).isSome do throw (IO.userError "invalid ACK")
  Grpc.serve "127.0.0.1" address.toUInt16 1048576 fun q => do
    IO.FS.withFile (ack ++ ".calls") .append fun h => h.putStrLn "call"
    unless q.order == order && q.action == .observe received do
      throw (IO.userError "unexpected receiving request")
    return ⟨q, .confirmed (report root received "fresh")⟩
