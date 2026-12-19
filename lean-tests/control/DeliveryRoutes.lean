import HydraDeliveryFiles.NamedDelivery.Publication
import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraDeliveryFiles.NamedDelivery.Issuance
import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraCompletionApi.ResourceReservation.Json
import HydraDeliveryFilesLaws.NamedDelivery.Command
import HydraStore.NamedReceipt.Handoff

/-! Hold the authenticated order and receiver fixed across isolated trials.
The fixture provisions the route locally. Only the receiver checks and pins. -/

open Hydra.Store Hydra.Controller.NamedDelivery

private def ident (digit : Char) := String.ofList (List.replicate 64 digit)

-- Run the actual unary payload handler locally. The same receipt and pin
-- cannot authorize a request naming a different receiver.
private def replay (call : Call) : Call := fun q => do
  let .observe _ := q.action | throw (IO.userError "expected pinned observation")
  let limit := 65536
  let wrong := { q with order := { q.order with receiver := "other" } }
  let (body, status) ← Grpc.handle limit call (Grpc.encodeRequest wrong)
  let some ⟨_, .refused⟩ := Grpc.decodeReply limit wrong body
    | throw (IO.userError "expected a correlated wrong-receiver refusal")
  unless status.code == .ok do throw (IO.userError "expected a successful refusal response")
  let (bytes, status) ← Grpc.handle limit call (Grpc.encodeRequest q)
  if status.code == .unavailable && bytes.isEmpty && status.message == "delivery unconfirmed" then
    throw (IO.userError "unconfirmed observation")
  unless status.code == .ok do throw (IO.userError "unexpected observation status")
  let some reply := Grpc.decodeReply limit q bytes | throw (IO.userError "uncorrelated observation")
  return reply

private def registration (epoch : String) : Lean.Json :=
  Lean.Json.mkObj [("producer", Lean.Json.mkObj [("historyEpoch", .str epoch)])]

-- The fixture supplies the registered occurrence and successful dispatch
-- independently of the protected publication entry.
private def expectedQuery (directory root : String) : IO Publication.Query := do
  let launch ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"worker", "/nix/store/fixture.drv", "out", some root,
      some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨launch, #[]⟩)
  let selection : Issuance.Selection := ⟨directory ++ ".db", "p", "j", "t", "1", ["a.b"], "out"⟩
  let citation : Issue.Citation := ⟨ident '0', ident 'f', 1, 0, selection.job, "out",
    "/nix/store/fixture.drv", some root, #[⟨4, 7, descriptor⟩]⟩
  return ⟨selection, 0, citation, .null, ⟨⟨1, 0⟩, 4, 7, 2, descriptor⟩, "receiver", some root, some (registration "21")⟩

private def checkPublication (directory : String) (file : System.FilePath) (order : Order)
    (claim : NamedReceipt.Claim) (call : Call) (active : Bool) : IO Unit := do
  let q ← expectedQuery directory claim.root.path
  let some entry ← Publication.loadAck file | throw (IO.userError "missing publication")
  let lookup := fun (_ : Publication.Query) => Publication.loadAck file
  let pin ← IO.ofExcept (order.checkReport entry.first)
  let sent ← IO.mkRef #[]
  let read := Publication.reader lookup fun request => do
    sent.modify (·.push request)
    call request
  for wrong in #[{q with selection.trigger := "other"}, {q with attempt := 1},
      {q with selection.job := ["a", "b"], citation.job := ["a", "b"]},
      {q with registration := some (registration "22")}, {q with registration := none},
      {q with evidence := .str "foreign"}, {q with winner.key.generation := 1},
      {q with winner.dispatch.assignment := 3}, {q with winner.dispatch.operation := 5},
      {q with workerPath := some "/nix/store/other"}, {q with receiver := "foreign"}] do
    unless (← read wrong) == .conflict do throw (IO.userError "accepted a different occurrence or grant")
  unless (← Publication.fromFile (directory ++ ".missing") call q) == .missing do
    throw (IO.userError "missing confirmation was hidden")
  Command.withLock file do
    unless (← read q) == .unavailable do throw (IO.userError "reader bypassed sender lock")
  unless (← Publication.reader lookup (fun request => pure ⟨request, .refused⟩) q) == .refused do
    throw (IO.userError "explicit refusal was hidden")
  let answer ← read q
  let #[request] ← sent.get | throw (IO.userError "expected exactly one publication read")
  unless request.order == order && request.action == .observe pin do
    throw (IO.userError "changed order or receiver reference")
  if active then
    unless answer == .observed claim.root do throw (IO.userError "no verified publication")
  else
    unless answer == .unavailable do throw (IO.userError "stale publication was not withheld")

-- The fixture owns both registries and authorizes release of this one issued
-- source. A restart never reissues, republishes or reinstalls the order.
private def recover (nix store target directory worker : String)
    (state : System.FilePath) (mode : String) : IO Unit := do
  let order : Order ← Command.readExact (directory ++ ".order")
  let issued : Issuance.Stored ← Command.readExact (directory ++ ".order.issuance")
  unless issued.order == order && order.directory == directory do
    throw (IO.userError "changed issued order")
  let claim ← IO.ofExcept order.check
  let (registry, _) ← Retention.openLocal nix ⟨store, target⟩ directory claim.destination "/nix/store"
  let call ← NamedReceipt.Receiver.openCallWith order registry fun _ _ _ =>
    throw (IO.userError "unexpected restart transfer")
  if mode == "current" || mode == "stale" then
    return ← checkPublication directory state order claim call (mode == "current")
  if mode == "sweep" then
    let calls ← IO.mkRef 0
    let summary ← Command.reconcile (directory ++ ".inventory") (fun _ request => do
      calls.modify (· + 1)
      unless request.order == order && request.action == .probe do
        throw (IO.userError "unexpected recovery request")
      call request) (fun _ _ => throw (IO.userError "unexpected recovery publication"))
    IO.println (Lean.toJson (summary, ← calls.get)).compress
    return
  if mode == "resume" then
    let report ← Command.runSender (directory ++ ".config") (directory ++ ".order") state false
      (fun _ => call) (fun _ _ => throw (IO.userError "unexpected retry publication"))
    IO.println report.compress
    return
  let route := if mode == "wire" then replay call else call
  let observe := Command.runSender (directory ++ ".config") (directory ++ ".order") state true
    (fun _ => route) (fun _ _ => throw (IO.userError "unexpected restart publication"))
  let report ← if mode == "handoff" || mode == "lost-handoff" then do
    let report ← observe
    let (_, authority) ← Retention.openLocal nix ⟨store, worker⟩ claim.source.directory "local" "/nix/store"
    let result ← NamedReceipt.Handoff.recheck claim registry report
    registry.withRetained claim.key result.retained do
      unless ← authority.release claim.source do throw (IO.userError "missing issued source")
    pure report
  else observe
  -- Both locks have been released, but the caller never receives a report.
  if mode == "lost-handoff" then IO.Process.exit 42
  IO.println report.compress

def main (args : List String) : IO Unit := do
  let nix :: store :: target :: directory :: source :: worker :: mode :: prior := args |
    throw (IO.userError "expected NIX NIX-STORE TARGET DIRECTORY SOURCE WORKER MODE [PRIOR]")
  let state := System.FilePath.mk (directory ++ ".sender")
  if mode == "pending" then
    unless (← Publication.loadAck state).isNone do throw (IO.userError "published before confirmation")
    return
  if mode == "current" || mode == "stale" || mode == "sweep" then
    return ← recover nix store target directory worker (prior.headD state.toString) mode
  if mode == "resume" || mode == "restart" || mode == "handoff" || mode == "lost-handoff" || mode == "wire" then
    return ← recover nix store target directory worker (prior.headD state.toString) mode
  let report ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
  let token ← IO.ofExcept (report.getObjValAs? String "reference")
  let claim ← IO.ofExcept (NamedReceipt.decode report token)
  let (origin, release) ← Retention.openLocal nix ⟨store, worker⟩ claim.source.directory "local" "/nix/store"
  if mode == "busy" then
    let .error (.userError "retention key is in use") ← (release.release claim.source).toBaseIO |
      throw (IO.userError "publisher did not exclude worker release")
    return
  if mode == "released" then
    let .released ← origin.observeReference claim.source.reference "observe" |
      throw (IO.userError "expected released worker observation")
    let .released ← origin.resumeReference claim.source.reference "retry" |
      throw (IO.userError "expected worker release marker")
    return
  if mode == "sibling" then
    let .retained live ← origin.observe claim.source "sibling" |
      throw (IO.userError "inactive sibling")
    IO.println (← IO.ofExcept (NamedReceipt.encode live)).compress
    return
  let launch ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"worker", "/nix/store/fixture.drv", "out", some claim.root.path,
      some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨launch, #[]⟩)
  -- Supply the registration and dispatch locally, but read the live worker registry.
  let offer : Issue.Offer := ⟨4, 7, descriptor⟩
  let selection : Issuance.Selection := ⟨directory ++ ".db", "p", "j", "t", "1", ["a.b"], "out"⟩
  let request : Issuance.Request := ⟨"receiver", directory, token, ident '0', ident 'f', selection⟩
  let citation : Issue.Citation := ⟨request.history, request.scope, 1, 0, selection.job, "out",
    "/nix/store/fixture.drv", some claim.root.path, #[offer]⟩
  let assignment := if mode == "reassigned" then 3 else 2
  let active ← IO.mkRef (none : Option Retention.Retained)
  let epoch := if mode == "epoch" then "22" else "21"
  let readers : Issuance.Request → UInt64 → IO Issuance.Readers := fun _ _ =>
    pure ⟨pure (citation, .null, registration epoch), fun key => do
      let .retained live ← origin.observe claim.source "issue" |
        throw (IO.userError "inactive worker retention")
      active.set (some live)
      return ⟨request.history, request.scope, key.request, key.generation, assignment, offer,
        citation.derivation, citation.output, claim.root.path, ← IO.ofExcept (NamedReceipt.encode live)⟩⟩
  let file := System.FilePath.mk (directory ++ ".order")
  Issuance.run file (some (request, report)) readers
  if mode == "issue" then return
  let order : Order ← Command.readExact file
  if mode == "substitute" then
    let job := ["a", "b"]
    let winner ← (← readers request 1).worker ⟨1, 0⟩
    let same ← IO.ofExcept (Issue.assemble job "out" {citation with job} winner
      ⟨request.receiver, directory⟩ token report)
    unless same == order do throw (IO.userError "expected identical orders")
    let changed := {request with selection := {selection with job}}
    return ← Issuance.run file (some (changed, report)) readers
  let config := System.FilePath.mk (directory ++ ".config")
  let send := fun (input ack : System.FilePath) (route : Call) (stage : Publish) =>
    Command.runSender config input ack false (fun _ => route) (fun _ => stage)
  if mode == "push-cut" then
    let calls ← IO.mkRef #[]
    let probe : Call := fun q => do
      calls.modify (·.push q.action)
      return ⟨q, .need⟩
    let result ← (Command.runSender config file state false (fun _ => probe)
      (fun sender => Command.publishFrom sender nix ⟨store, worker⟩)).toBaseIO
    let .error (.userError "named delivery cache publication failed") := result |
      throw (IO.userError "expected a failed cache push")
    unless (← calls.get) == #[.probe] && (← Publication.loadAck state).isNone do
      throw (IO.userError "failed push authorized installation or confirmation")
    let .retained _ ← origin.observe claim.source "retry" |
      throw (IO.userError "worker source retired during push")
    unless ← release.release claim.source do throw (IO.userError "missing source after failed push")
    return
  if mode == "preflight" then
    let [input, ack] := prior | throw (IO.userError "expected order and state")
    discard <| send input ack (fun _ => throw (IO.userError "unexpected preflight call"))
      (fun _ => throw (IO.userError "unexpected preflight publish"))
    return
  let client : Nix.Client := ⟨store, target⟩
  let (registry, _) ← Retention.openLocal nix client directory claim.destination "/nix/store"
  let (listener, provisioned) ← Command.listener (directory ++ ".listener") file
  unless provisioned == order do throw (IO.userError "changed receiver order")
  let configured ← listener.transfer nix client fun cache => do
    unless cache == source && source != "direct" do throw (IO.userError "unexpected cache")
    return ⟨store, cache⟩
  let transfers ← IO.mkRef 0
  let call ← NamedReceipt.Receiver.openCallWith order registry fun scope root table => do
    transfers.modify (· + 1)
    unless scope.destination == token && root == claim.root &&
        PublicationEvidence.sameMetadata table claim.table do
      throw (IO.userError "changed transfer request")
    if source == "direct" && (mode == "lost" || mode == "wrong-store") then
      return ← configured scope root table
    unless mode == "noop" do
      let some live ← active.get | throw (IO.userError "missing issued source")
      -- The receiving registry unlocks before staging. Do not nest the two locks here.
      origin.withRetained claim.source.key live do
        IO.FS.withFile (origin.directory / ".lock") .append fun lock => do
          if ← lock.tryLock then
            lock.unlock
            throw (IO.userError "source unlocked during transfer")
        IO.FS.withFile (registry.directory / ".lock") .append fun lock => do
          unless ← lock.tryLock do throw (IO.userError "receiver locked during transfer")
          lock.unlock
        let sender : Nix.Client := ⟨store, if source == "direct" then worker else source⟩
        if mode == "interrupt" || mode == "partial" then
          let some (dependency, _) := table.toList.find? (·.1 != root.path) |
            throw (IO.userError "expected a dependency")
          sender.copyTo nix client dependency
          -- Crash between closure members, or return as though staging completed.
          if mode == "interrupt" then IO.Process.exit 42
        else
          configured scope root table
  let other ← IO.ofExcept (prepare { order with operation := "5" } none)
  let publish : Publish := fun _ => throw (IO.userError "unexpected publication")
  unless (← other.run call publish).isNone && (← transfers.get) == 0 do
    throw (IO.userError "changed order escaped refusal")
  let session ← IO.ofExcept (prepare order none)
  let .need ← session.send call .probe | throw (IO.userError "expected a cold receiver")
  let published ← IO.mkRef 0
  let route : Call := fun request => do
    let reply ← call request
    if mode == "lost" then
      if let .confirmed _ := reply.outcome then throw (IO.userError "lost first confirmation")
    return reply
  let stage := fun (sender : Command.Sender) (selected : Order) => do
    published.modify (· + 1)
    if source == "direct" && (mode == "lost" || mode == "wrong-store") then
      Command.publishFrom sender nix ⟨store, worker⟩ selected
  let result ← (Command.runSender config file state false (fun _ => route) stage).toBaseIO
  if mode == "cut" then
    unless (← published.get) == 0 && (← transfers.get) == 0 do
      throw (IO.userError "transferred before pending ACK")
    let .error e := result | throw (IO.userError "pending ACK write was not interrupted")
    throw e
  unless (← published.get) == 1 && (← transfers.get) == 1 do
    throw (IO.userError "expected one publication request and one transfer")
  match result with
  | .error e =>
    if mode == "lost" then throw e
    unless (← registry.lookupReference claim.key).isNone do
      throw (IO.userError "a failed delivery installed a binding")
    let .need ← session.send call .probe | throw (IO.userError "failed delivery claimed success")
    throw e
  | .ok ack =>
    unless mode == "install" do throw (IO.userError "unexpected transfer success")
    let reference ← IO.ofExcept (order.checkReport ack)
    let some entry ← Publication.loadAck state | throw (IO.userError "lost production confirmation")
    unless entry.first == ack do throw (IO.userError "did not preserve first confirmation")
    let again ← send file state call publish
    unless (← IO.ofExcept (order.checkReport again)) == reference && again != ack do
      throw (IO.userError "replay failed to observe the same reference afresh")
    let some saved ← Publication.loadAck state | throw (IO.userError "lost confirmed entry")
    unless saved.first == ack do throw (IO.userError "replaced first confirmation")
    let observed ← IO.ofExcept (prepare order (some reference))
    let some fresh ← observed.run call publish | throw (IO.userError "pinned observation refused")
    unless fresh.reference == reference && (← transfers.get) == 1 do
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
