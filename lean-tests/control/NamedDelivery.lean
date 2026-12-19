import HydraStore.ArtifactTransfer
import HydraStore.NamedReceipt
import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliveryFiles.NamedDelivery.Issuance
import HydraCompletionApi.ResourceReservation.Json
import HydraDeliveryFilesLaws.NamedDelivery.Command

/- Exercise the production worker receipt and receiver against isolated local
stores. The driver controls the cache and daemon sockets and authenticates the fixture input. -/

open Hydra.Store

open Hydra.Controller.NamedDelivery NamedReceipt.Receiver Lean

-- Issuance uses fixture registration and dispatch readers. The worker reports,
-- receiver orders, sender ACKs and local Nix registrations are real.
private def scheduled (nix : System.FilePath) (client : Nix.Client) (dir : System.FilePath)
    (mode source token : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
  let #[left, right] ← IO.ofExcept json.getArr? | throw (IO.userError "expected worker reports")
  let history := String.ofList (List.replicate 64 '0')
  let scope := String.ofList (List.replicate 64 '1')
  let drv := "/nix/store/00000000000000000000000000000000-example.drv"
  let launch := toJson "fixture registration"
  let receiver := "scheduled"
  let some operator := dir.parent | throw (IO.userError "missing policy directory")
  let policy := operator / "family-policy.json"
  let (registry, release) ← Retention.openLocal nix client dir receiver "/nix/store"
  let prepare := fun (id : UInt64) (name ref : String) (worker : Json) => do
    let claim ← IO.ofExcept (NamedReceipt.decode worker ref)
    let (member, endUse) ← Retention.openLocal nix client dir claim.destination "/nix/store"
    let descriptor ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
      ⟨"worker", drv, name, some claim.root.path, some "/nix/store", some "local", some "local"⟩)
    let outer ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨descriptor, #[]⟩)
    let offer : Issue.Offer := ⟨4, 7, outer⟩
    let winner : Issue.Winner := ⟨history, scope, id, 0, 2, offer, drv, name, claim.root.path, worker⟩
    let trigger := if mode == "family-forged" then "copied" else "trigger"
    let selection : Issuance.Selection := ⟨"/registrations", "demo", "pkg", trigger, "1", ["job"], name⟩
    let citation : Issue.Citation := ⟨history, scope, id, 0, selection.job, name, drv,
      some claim.root.path, #[offer]⟩
    let request : Issuance.Request := ⟨receiver, dir.toString, ref, history, scope, selection⟩
    let query : Publication.Query := ⟨selection, 0, citation, toJson "evidence",
      Publication.handle winner, receiver, some claim.root.path, some launch⟩
    let authorized ← IO.ofExcept (Issue.assemble selection.job name citation winner
      ⟨receiver, dir.toString⟩ ref worker)
    let row : FamilyRow := ⟨query, authorized, operator / (name ++ ".ack"), member, none⟩
    if mode == "family-issue" then
      let path := operator / (name ++ ".order")
      Issuance.run path (some (request, worker)) fun _ _ => pure
        ⟨pure (citation, query.evidence, launch), fun _ => pure winner⟩
      let order : Order ← Command.readExact path
      let peer ← openCallWith order member (fun _ _ _ => pure ())
      let sender : Command.Sender := ⟨"localhost", 7101, 65536, 1000,
        receiver, claim.source.directory, some "/pre-staged", none⟩
      Command.save (operator / "sender") sender
      discard <| Command.runSender (operator / "sender") path row.ack false
        (fun _ => peer) (fun _ _ => pure ())
    return (row, claim, endUse)
  let (a, first, endA) ← prepare 1 "out" source left
  let (b, second, endB) ← prepare 2 "dev" token right
  let family : FamilySelection := ⟨a.query.selection, ["dev"], launch, drv, history, scope, receiver⟩
  let key := "scheduled-pair"
  if mode == "family-issue" then return
  if mode == "family-bad-key" then
    discard <| runFamily nix client policy "unexpected"
    throw (IO.userError "accepted different family key")
  if mode == "family-wrong" then
    discard <| retainScheduled registry key family [a, {b with authorized := a.authorized}] mode
    throw (IO.userError "wrong authorized command accepted")
  if mode == "family-retain" then
    unless (← retainScheduled registry key family [b, a] mode).isNone do
      throw (IO.userError "reversed output order")
    let report ← runFamily nix client policy key
    IO.println report.compress
    for (row, claim, retire) in [(a, first, endA), (b, second, endB)] do
      let some event ← Publication.loadAck row.ack | throw (IO.userError "missing ACK")
      let ref ← IO.ofExcept (event.issued.order.checkReport event.first)
      let handle ← IO.ofExcept (Retention.Handle.decodeReference ref.toUTF8)
      unless handle.key == claim.key && (← retire.release handle) do
        throw (IO.userError "missing member at retirement")
    return
  if mode == "family-forged" then
    for row in [a, b] do
      let some e ← Publication.loadAck row.ack | throw (IO.userError "missing copied entry")
      unless (Publication.bindEntry row.query e).isSome do throw (IO.userError "bad test copy")
    unless (← retainScheduled registry key family [a, b] mode).isNone do
      throw (IO.userError "copied ACKs changed the retained occurrence")
    return
  let report ← runFamily nix client policy key
  let receipt ← IO.ofExcept (report.getObjVal? "receipt")
  let ref ← IO.ofExcept (receipt.getObjValAs? String "reference")
  let handle ← IO.ofExcept (Retention.Handle.decodeReference ref.toUTF8)
  unless ← release.release handle do throw (IO.userError "missing group at release")
  IO.println report.compress

def main (args : List String) : IO Unit := do
  let nix :: store :: localStore :: directory :: mode :: source :: token :: extra := args
    | throw (IO.userError "expected NIX NIX-STORE STORE REGISTRY ACTION SOURCE TOKEN")
  let client : Nix.Client := ⟨store, localStore⟩
  if mode.startsWith "family-" then return ← scheduled nix client directory mode source token
  if mode == "joint" then
    let json ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
    let #[a, b] ← IO.ofExcept json.getArr? | throw (IO.userError "expected two claims")
    let first ← IO.ofExcept (NamedReceipt.decode a source)
    let second ← IO.ofExcept (NamedReceipt.decode b token)
    let roots := #[first.root, second.root]
    let receipt ← PublicationEvidence.capture nix client ⟨"receiver", "joint", "/nix/store"⟩ roots
    unless receipt.roots == roots && receipt.table.size == 3 do
      throw (IO.userError "expected two roots and one shared reference")
    for claim in [first, second] do
      for (path, metadata) in claim.table.toList do
        unless receipt.table[path]? == some metadata do
          throw (IO.userError "joint receipt differs from expected metadata")
    return
  let retained ← match mode with
    | "worker" => do
      let (registry, _) ← Retention.openLocal nix client directory "local" "/nix/store"
      let (_, observed) ← PublicationEvidence.captureAt nix client ⟨"local", "worker", "/nix/store"⟩ source
      let key := "named-" ++ String.ofList (List.replicate 64 '0') ++ "-" ++ token ++ "-0"
      registry.ensure key observed
    | _ => do
      let json ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
      let claim ← IO.ofExcept (NamedReceipt.decode json token)
      if mode == "stage" then
        let receipt ← VerifiedTransfer.copyArtifact nix ⟨store, source⟩ ⟨"local", "origin", "/nix/store"⟩
          client ⟨claim.destination, "stage", "/nix/store"⟩ claim.root
        unless PublicationEvidence.sameObservation claim.table receipt.destination.table do
          throw (IO.userError "staged closure differs from the worker claim")
        return
      let (registry, release) ← Retention.openLocal nix client directory claim.destination "/nix/store"
      if mode == "receiver" then
        pure (← NamedReceipt.receive claim registry ⟨store, source⟩).retained
      else
        let live := (← NamedReceipt.observe claim registry source).retained
        match mode, extra with
        | "observe", [] => pure live
        | "handoff", [workerStore, workerDirectory] =>
          let (_, authority) ← Retention.openLocal nix ⟨store, workerStore⟩ workerDirectory "local" "/nix/store"
          registry.withRetained claim.key live do
            unless ← authority.release claim.source do throw (IO.userError "missing worker binding")
          pure live
        | "release", [] =>
          unless ← release.release live.handle do throw (IO.userError "missing receiver binding")
          return
        | _, _ => throw (IO.userError "unexpected fixture action")
  IO.println (← IO.ofExcept (NamedReceipt.encode retained)).compress
