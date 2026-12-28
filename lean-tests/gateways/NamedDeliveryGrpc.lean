import HydraDeliveryApi.NamedDelivery.Core
import HydraWeb.Jobsets.NamedPublication
import HydraDeliveryFiles.NamedDelivery.Publication.Subscriber
import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliveryFiles.NamedDelivery.Issuance
import HydraDeliveryFiles.NamedDelivery.Direct.Command
import HydraDeliveryRpc.NamedDelivery.Archive
import HydraCompletionApi.ResourceReservation.Json

/-! Exercise the controller, protobuf adapter and unary handler without a
network or Nix store. The synthetic receiver remembers an installation. -/

open Lean Hydra.Store Hydra.Controller.NamedDelivery
open Hydra.Controller.NamedDelivery.Grpc

private def ident (c : Char) := String.ofList (List.replicate 64 c)
private def path (name : String) := "/nix/store/00000000000000000000000000000000-" ++ name
private def key := "named-" ++ ident 'e' ++ "-17-0"

private def reference (name dir dest : String) (id : Char) := (Json.mkObj [
  ("key", toJson name), ("destination", toJson dest),
  ("directory", toJson dir), ("identity", toJson (ident id))]).compress

private def source := reference key "/work" "local" 'a'
private def received := reference ("received-" ++ key) "/dest" ("received:" ++ source)

private def report (ref tag : String) (depSize : Nat := 3) (name := "pkg") : Json :=
  let root := path name
  let dep := path "dep"
  let a : PublicationEvidence.Metadata := ⟨"root-hash", 17, #[dep]⟩
  let b : PublicationEvidence.Metadata := ⟨"dep-hash", depSize, #[]⟩
  let roots := #[Json.mkObj [("path", toJson root), ("narHash", toJson a.narHash),
    ("narSize", toJson a.narSize)]]
  Json.mkObj [("tag", toJson tag), ("reference", toJson ref), ("roots", toJson roots),
    ("closure", Json.mkObj [(root, toJson a), (dep, toJson b)])]

private def order (name : String) (expected : Option String := none) : IO Order := do
  let launch ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"worker", path "pkg.drv", name, expected, some "/nix/store", some "local", some "local"⟩)
  let desc ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨launch, #[]⟩)
  return ⟨"receiver", "/dest", ident 'e', ident 'f', "17", "0", "4", "2", "7",
    desc, source, report source "worker"⟩

private def wire (limit : Nat) (server : Call) : Call := fun q => do
  let (bytes, status) ← handle limit server (encodeRequest q)
  if status.code == .resourceExhausted && bytes.isEmpty then
    throw (IO.userError "resource limit")
  unless status.code == .ok do throw (IO.userError "delivery unconfirmed")
  let some r := decodeReply limit q bytes | throw (IO.userError "reply not correlated")
  return r

-- Tree shape witnesses a difference that JSON equality deliberately ignores.
private def objectRoot : Json → String
  | .obj m => match m.inner.inner with
    | .inner _ key _ _ _ => key
    | .leaf => ""
  | _ => ""

private def checks (q : Request) : IO Unit := do
  let limit := 65536
  let good := report (received 'b') "live"
  let reply := encodeReply ⟨q, .confirmed good⟩
  -- Equal artifact and nonce, different selection. Each is legal on its own.
  let other := {q with order := ← order "dev"}
  unless (decodeReply limit other (encodeReply ⟨other, .confirmed good⟩)).isSome &&
      (decodeReply limit other reply).isNone &&
      (decodeReply limit {q with nonce := ident '1'} reply).isNone do
    throw (IO.userError "stale delivery confirmation")
  let install := { q with action := .install }
  unless (decodeReply limit install (encodeReply ⟨install, .need⟩)).isNone do
    throw (IO.userError "unexpected second publication")
  let obs := {q with action := .observe (received 'b')}
  let accepts := fun outcome => (decodeReply limit obs (encodeReply ⟨obs, outcome⟩)).isSome
  unless accepts (.confirmed good) && !accepts .need &&
      !accepts (.confirmed (report (received 'c') "live")) &&
      !accepts (.confirmed (report (received 'b') "live" 4)) do
    throw (IO.userError "pinned observation accepted changed evidence or requested upload")
  -- The handler sees the decoded order, including the rebuilt JSON tree.
  let invoked ← IO.mkRef (none : Option Request)
  let observer : Call := fun request => do
    invoked.set (some request)
    return ⟨request, .confirmed good⟩
  let (answer, status) ← handle limit observer (encodeRequest obs)
  let some actual ← invoked.get | throw (IO.userError "missing Observe callback")
  unless status.code == .ok && actual.order == obs.order &&
      objectRoot actual.order.receipt != objectRoot obs.order.receipt &&
      actual.nonce == obs.nonce && actual.action == obs.action &&
      encodeRequest actual == encodeRequest obs &&
      decodeReply limit obs answer == some ⟨obs, .confirmed good⟩ &&
      (decodeReply limit {obs with nonce := ident '1'} answer).isNone &&
      (decodeReply limit {obs with action := .observe (received 'c')} answer).isNone do
    throw (IO.userError "Observe reply lost its challenge or pinned reference")
  let bytes := encodeRequest q
  let some seen := decodeRequest limit bytes | throw (IO.userError "request refused")
  unless seen == q && encodeRequest seen == bytes &&
      objectRoot seen.order.receipt != objectRoot q.order.receipt do
    throw (IO.userError "expected the same worker receipt with a different object tree")
  -- These refusals all follow the action. A crossed echo that also exceeds
  -- the limit must be refused for size before trying to validate it.
  let calls ← IO.mkRef 0
  let crossed : Call := fun req => do
    calls.modify (· + 1)
    return ⟨{req with nonce := ident '1'}, .confirmed good⟩
  let (bad, wrong) ← handle limit crossed bytes
  let (large, over) ← handle bytes.size crossed bytes
  let (lost, failed) ← handle limit (fun _ => do
    calls.modify (· + 1)
    throw (IO.userError "lost after installation")) bytes
  unless (← calls.get) == 3 && bad.isEmpty && large.isEmpty && lost.isEmpty &&
      wrong == .unavailable "inconsistent delivery reply" &&
      over == .resourceExhausted "delivery reply exceeds limit" && failed == .unavailable "delivery unconfirmed" do
    throw (IO.userError "delivery retry or wrong refusal after the action")
  let hits ← IO.mkRef 0
  let dispatch := handler limit fun req => do
    hits.modify (· + 1)
    return ⟨req, .need⟩
  let headers := #[_root_.Grpc.Metadata.methodPost,
    _root_.Grpc.Metadata.path "hydra.delivery.v1.Receiver" "Reconcile",
    _root_.Grpc.Metadata.contentTypeGrpc]
  let frame := _root_.Grpc.Message.encodeId bytes
  for bad in [frame ++ frame, frame.extract 0 (frame.size - 1),
      _root_.Grpc.Message.encodeId (Proto.Wire.encodeString bytes 2 q.nonce)] do
    discard <| dispatch 1 headers bad true false
  unless (← hits.get) == 0 do throw (IO.userError "malformed call dispatched")
  let sent ← dispatch 1 headers frame true false
  unless (← hits.get) == 1 && !sent.body.isEmpty do throw (IO.userError "valid probe rejected")

open Hydra.Controller.NamedDelivery.Command in
private def recovery (first : Order) : IO Unit := IO.FS.withTempDir fun dir => do
  let second := { first with receiver := "other" }
  let file := dir / "inventory"
  let a := dir / "a"
  let b := dir / "b"
  let sender : Sender := ⟨"localhost", 7101, 65536, 1000, first.receiver, "/work", some "/push", none⟩
  save (dir / "one") sender
  save (dir / "two") { sender with receiver := second.receiver, port := 7102 }
  let row := fun (cfg : String) (path : System.FilePath) =>
    (⟨(dir / cfg).toString, path.toString⟩ : Entry)
  let offline : Publish := fun _ => throw (IO.userError "unexpected publication")
  for (o, ack) in [(first, a), (second, b)] do
    let .error _ ← (run o ack false (fun _ => throw (IO.userError "lost probe")) offline).toBaseIO
      | throw (IO.userError "cut produced confirmation")
  let pending ← IO.FS.readFile a
  let calls ← IO.mkRef (#[] : Array Nat)
  let contact := fun (cfg : Sender) => wire cfg.maxBytes fun q => do
    unless q.action == .probe && q.order == (if cfg.port == 7101 then first else second) do
      throw (IO.userError "wrong reconciliation route or phase")
    calls.modify (·.push cfg.port)
    return ⟨q, .confirmed (report (received 'b') "fresh")⟩
  let sweep := reconcile file contact (fun _ => offline)
  save file (Inventory.mk #[row "one" a, row "two" (dir / "a.new")])
  let .error _ ← sweep.toBaseIO | throw (IO.userError "staging path doubled as state")
  unless (← calls.get).isEmpty do throw (IO.userError "overlapping inventory attempted delivery")
  -- Block only the local save after the receiver's successful reply.
  IO.FS.createDir (dir / "a.new")
  let .error (.userError "expected a regular named delivery file") ←
      (run first a false (contact sender) offline).toBaseIO
    | throw (IO.userError "expected blocked confirmation write")
  unless (← calls.get) == #[7101] && (← IO.FS.readFile a) == pending do
    throw (IO.userError "blocked save lost the pending order")
  save file (Inventory.mk #[row "one" a, row "two" b])
  unless (← sweep) == ⟨1, 0, 1⟩ && (← IO.FS.readFile a) == pending do
    throw (IO.userError "one blocked write stopped an independent delivery")
  IO.FS.removeDir (dir / "a.new")
  withLock a do
    unless (← sweep) == ⟨0, 1, 1⟩ do throw (IO.userError "busy sender was not isolated")
  unless (← sweep) == ⟨1, 1, 0⟩ && (← sweep) == ⟨0, 2, 0⟩ &&
      (← calls.get) == #[7101, 7101, 7102, 7101] do
    throw (IO.userError "recovery retried a confirmed delivery or omitted pending work")

-- A direct registration and an independent worker read select one known path.
-- The charge may change while the receiving reference stays pinned.
private def direct : IO Unit := do
  let o ← order "out" (some (path "pkg"))
  let q : Hydra.Controller.BuildIngress.CheckedExpectation :=
    ⟨⟨⟨"ci", o.history, o.scope⟩, "run-1"⟩, ⟨17, 0⟩,
      ⟨"source", ident 'a', "/nix/store", path "pkg.drv", "out", some (path "pkg"), "local", none⟩,
      ⟨4, 2, true⟩, path "pkg"⟩
  let offer : Issue.Offer := ⟨4, 7, o.descriptor⟩
  let winner : Issue.Winner := ⟨o.history, o.scope, 17, 0, 2, offer, path "pkg.drv", "out",
    path "pkg", report source "live worker"⟩
  let target : Issue.Target := ⟨o.receiver, o.directory⟩
  let saved : Direct.Selection := ⟨q.identity, q.key, q.build, #[offer], winner, target, source, o.receipt⟩
  let issued ← IO.ofExcept (Direct.issue q target saved)
  unless issued == o do throw (IO.userError "unexpected direct order")
  IO.FS.withTempDir fun dir => do
    let file := dir / "order.json"
    let request : Direct.Request := ⟨"ci", o.history, o.scope, "run-1", 17, 0, 4, "2",
      toJson "approved build", source, o.receiver, o.directory⟩
    let readers : Direct.Readers := {
      registration := fun _ => pure (q, #[offer], toJson "frozen")
      worker := fun _ => pure winner }
    let run := Direct.run file request o.receipt
    run readers
    let exported ← IO.FS.readFile file
    IO.FS.removeFile file
    -- A cut after binding leaves the path owned even without an export.
    let scheduled := Issuance.run file none fun _ _ => throw (IO.userError "unexpected scheduled read")
    let .error (.userError "order path belongs to a direct submission") ← scheduled.toBaseIO
      | throw (IO.userError "scheduled issuer ignored a direct binding")
    let changed := {request with token := "other"}
    -- Synthetic registration histories can export identical orders for
    -- different tokens. Only the original history justifies attribution.
    let sibling := dir / "sibling"
    let second := {q with identity := {q.identity with token := changed.token}}
    let alternate := {readers with registration := fun _ => pure (second, #[offer], toJson "frozen")}
    Direct.run sibling changed o.receipt alternate
    let original ← IO.FS.readBinFile (file.toString ++ ".direct")
    unless (← IO.FS.readFile sibling) == exported &&
        (← IO.FS.readBinFile (sibling.toString ++ ".direct")) != original do
      throw (IO.userError "expected identical exports with different direct bindings")
    let .error _ ← (Direct.run file changed o.receipt alternate).toBaseIO
      | throw (IO.userError "second registration replaced the direct binding")
    let .error _ ← (Direct.run file changed o.receipt readers).toBaseIO
      | throw (IO.userError "changed token recovered a direct order")
    let .error _ ← (run {readers with registration := fun _ => pure (q, #[offer], toJson "changed")}).toBaseIO
      | throw (IO.userError "changed registration recovered a direct order")
    let altered := {winner with retained := report source "retry" 4}
    let .error _ ← (run {readers with worker := fun _ => pure altered}).toBaseIO
      | throw (IO.userError "changed worker closure recovered a direct order")
    if ← Command.regular file then throw (IO.userError "invalid direct retry exported an order")
    run {readers with worker := fun _ => pure {winner with retained := report source "retry"}}
    unless (← IO.FS.readFile file) == exported do throw (IO.userError "wrong restored direct export")
    let cfg := dir / "sender"
    let sender : Command.Sender := ⟨"localhost", 7101, 65536, 1000, o.receiver, "/work", some "/push", none⟩
    Command.save cfg sender
    let actions ← IO.mkRef (#[] : Array Action)
    let peer : Call := fun req => do
      actions.modify (·.push req.action)
      let tag := if req.action == .probe then "first" else "fresh"
      return ⟨req, .confirmed (report (received 'b') tag)⟩
    let send := fun order ack => Command.runSender cfg order ack false (fun _ => wire 65536 peer)
      (fun _ _ => throw (IO.userError "unexpected direct upload"))
    let ack := dir / "ack"
    let otherAck := dir / "other-ack"
    let first ← send file ack
    let bytes ← IO.FS.readBinFile ack
    unless first == report (received 'b') "first" && (← send sibling otherAck) == first &&
        (← IO.FS.readBinFile otherAck) == bytes &&
        (← send file ack) == report (received 'b') "fresh" && (← IO.FS.readBinFile ack) == bytes &&
        (← IO.FS.readBinFile (file.toString ++ ".direct")) == original &&
        !(← Command.regular (file.toString ++ ".issuance")) &&
        !(← Command.regular (ack.toString ++ ".publication")) &&
        (← actions.get) == #[.probe, .probe, .observe (received 'b')] do
      throw (IO.userError "wrong direct sender confirmation or attribution")
    let other := dir / "scheduled"
    Command.save (other.toString ++ ".issuance") Json.null
    let .error (.userError "order path belongs to a scheduled submission") ←
        (Direct.run other request o.receipt readers).toBaseIO
      | throw (IO.userError "direct issuer ignored a scheduled binding")
  let entry : Direct.Entry := ⟨saved, issued, report (received 'b') "first"⟩
  let calls ← IO.mkRef 0
  let answer := fun (outcome : Outcome) => wire 65536 fun req => do
    calls.modify (· + 1)
    unless req.order == o && req.action == .observe (received 'b') do
      throw (IO.userError "wrong direct observation")
    return ⟨req, outcome⟩
  let good := answer (.confirmed (report (received 'b') "fresh"))
  for changed in [{q with identity := {q.identity with token := "run-2"}},
      {q with build := {q.build with policy := "other"}}, {q with grant := ⟨4, 3, true⟩},
      {q with key := ⟨17, 1⟩}, {q with expectedPath := path "other"}] do
    unless (← Direct.observe changed target entry good) == .conflict do
      throw (IO.userError "accepted a different direct submission")
  unless (← Direct.observe q {target with directory := "/other"} entry good) == .conflict &&
      (← Direct.observe q target {entry with selection := {saved with offers := #[]}} good) == .conflict &&
      (← Direct.observe q target {entry with first := report (received 'b') "first" 4} good) == .conflict &&
      (← calls.get) == 0 do throw (IO.userError "contacted receiver before validating direct evidence")
  let released := {q with grant := ⟨4, 2, false⟩}
  let missing : Call := fun _ => throw (IO.userError "lost reply")
  unless (← Direct.observe q target entry missing) == .unavailable &&
      (← Direct.observe q target entry (answer .refused)) == .refused &&
      (← Direct.observe q target entry (answer (.confirmed (report (received 'c') "fresh")))) == .unavailable &&
      (← Direct.observe q target entry (answer (.confirmed (report (received 'b') "fresh" 4)))) == .unavailable &&
      (← Direct.observe released target entry good) == .observed ⟨path "pkg", "root-hash", 17⟩ do
    throw (IO.userError "direct publication did not require current matching evidence")

private def archiveRead (path : System.FilePath) (q : Publication.Query) :
    IO (Option Publication.Entry) := do
  let req : Archive.Request := ⟨q.selection, q.receiver, ← IO.getRandomBytes 32⟩
  let (bytes, status) ← Archive.handle 65536 (fun _ _ => some path) (Archive.encodeRequest req)
  unless status.code == .ok do throw (IO.userError "archive unavailable")
  let some result := Archive.decodeReply 65536 req bytes
    | throw (IO.userError "invalid archive reply")
  return result

private def archiveChecks (one two : System.FilePath) (q wrong : Publication.Query) : IO Unit := do
  let req : Archive.Request := ⟨q.selection, q.receiver, ← IO.getRandomBytes 32⟩
  let bytes := Archive.encodeRequest req
  let resolve := fun (_ : Issuance.Selection) (_ : String) => some one
  let (reply, status) ← Archive.handle 65536 resolve bytes
  let some (some entry) := Archive.decodeReply 65536 req reply
    | throw (IO.userError "missing archive reply")
  unless status.code == .ok && (Publication.bindEntry q entry).isSome &&
      (Archive.decodeReply 65536 {req with challenge := ← IO.getRandomBytes 32} reply).isNone &&
      (Archive.decodeReply 65536 {req with receiver := "other"} reply).isNone &&
      (Archive.decodeReply (reply.size - 1) req reply).isNone &&
      (Archive.decodeReply 65536 req (reply ++ reply)).isNone &&
      (Archive.decodeRequest 65536 (bytes ++ bytes)).isNone &&
      (Archive.decodeRequest 65536 (Archive.encodeRequest {req with challenge := .empty})).isNone do
    throw (IO.userError "unbound archive payload")
  let (crossed, denied) ← Archive.handle 65536 (fun _ _ => some two) bytes
  let (foreign, refused) ← Archive.handle 65536 resolve (Archive.encodeRequest {req with receiver := "other"})
  let (oversized, limited) ← Archive.handle bytes.size resolve bytes
  let (privateBody, changed) ← Archive.handle bytes.size (fun _ _ => some two) bytes
  let (missing, unknown) ← Archive.handle 65536 (fun _ _ => none) bytes
  unless privateBody.isEmpty && changed == .unavailable "changed publication" &&
      missing.isEmpty && unknown == .permissionDenied "unconfigured publication" do
    throw (IO.userError "archive encoded a foreign entry or disclosed a lookup for an unknown path")
  unless denied.code == .unavailable && crossed.isEmpty && refused.code == .unavailable &&
      foreign.isEmpty && limited.code == .resourceExhausted && oversized.isEmpty do
    throw (IO.userError "archive leaked a crossed or oversized entry")
  let some other ← Publication.loadAck two | throw (IO.userError "missing sibling")
  unless (Archive.decodeReply 65536 req (Archive.encodeReply req (some other))).isNone do
    throw (IO.userError "archive echo hid another occurrence")
  let visits ← IO.mkRef 0
  let read := Publication.reader (archiveRead one) fun r => do
    unless r.action == .observe (received 'b') do throw (IO.userError "changed receiving reference")
    visits.modify (· + 1)
    if (← visits.get) == 1 then return ⟨r, .confirmed (report (received 'b') "still retained")⟩
    return ⟨r, .refused⟩
  let .conflict ← read wrong | throw (IO.userError "archive substituted another assignment")
  let .observed _ ← read q | throw (IO.userError "missing fresh receiving observation")
  let .refused ← read q | throw (IO.userError "archive replaced a current observation")
  unless (← visits.get) == 2 do throw (IO.userError "unexpected receiving call count")

open Hydra.Controller.SharedSubscribers Publication.Subscriber in
private def subscriberRecovery (o : Order) : IO Unit := IO.FS.withTempDir fun dir => do
  let sender : Command.Sender := ⟨"localhost", 7101, 65536, 1000, o.receiver, "/work", some "/push", none⟩
  let cfg := dir / "sender"
  Command.save cfg sender
  let offer : Issue.Offer := ⟨4, 7, o.descriptor⟩
  let winner : Issue.Winner := ⟨o.history, o.scope, 17, 0, 2, offer, path "pkg.drv", "out",
    path "pkg", report source "live worker"⟩
  let citation : Issue.Citation := ⟨o.history, o.scope, 17, 0, ["job"], "out",
    path "pkg.drv", none, #[offer]⟩
  let left : Hydra.Completion.Key := ⟨20, 1⟩
  let right : Hydra.Completion.Key := ⟨20, 2⟩
  let scope : Scope := ⟨"subscriber history", ⟨⟨21, 1⟩, 0, ⟨0, none, "shared work"⟩⟩,
    [⟨left, "owner", "out"⟩, ⟨right, "owner", "out"⟩]⟩
  -- Different synthetic issuances can export the same order and ACK.
  let issue := fun (trigger invocation : String) (job : List String) key => do
    let citation := {citation with job}
    let issued ← IO.ofExcept (Issue.assemble job "out" citation winner
      ⟨o.receiver, o.directory⟩ source o.receipt)
    unless issued == o do throw (IO.userError "unexpected exported order")
    let request : Issuance.Request := ⟨o.receiver, o.directory, source, o.history, o.scope,
      ⟨"/registrations", "demo", "pkg", trigger, invocation, job, "out"⟩⟩
    let event : Issuance.Stored := ⟨⟨request, citation, toJson "report", issued⟩, some winner, some (toJson "launch")⟩
    let file := dir / trigger
    Command.save file o
    Command.save (file.toString ++ ".issuance") event
    let query : Publication.Query := ⟨request.selection, 0, citation, event.evidence,
      winner.handle, o.receiver, some winner.path, event.registration?⟩
    let target : Target := ⟨scope, key, "out", query, source, o.directory, received 'b',
      ⟨path "pkg", "root-hash", 17⟩⟩
    return (file, target)
  let (a, first) ← issue "first" "1" ["job.b"] left
  let (b, second) ← issue "second" "2" ["job", "b"] right
  let one := dir / "one"
  let two := dir / "two"
  let send := fun file ack (call : Call) =>
    Command.runSender cfg file ack false (fun _ => wire 65536 call)
      (fun _ _ => throw (IO.userError "unexpected upload"))
  let good : Call := fun req => pure ⟨req, .confirmed (report (received 'b') "live")⟩
  -- Ordinary delivery can return the same confirmation without an issuance.
  let bare := dir / "bare"
  let plain := dir / "plain"
  Command.save bare o
  unless (← send bare plain good) == report (received 'b') "live" &&
      !(← Command.regular (plain.toString ++ ".publication")) do
    throw (IO.userError "unissued delivery acquired a publication")
  let .error _ ← (send a plain good).toBaseIO
    | throw (IO.userError "retroactively attached an issuance")
  -- Use the issuing command twice, including the initial install path.
  let fresh := dir / "fresh"
  let actions ← IO.mkRef (#[] : Array Action)
  let stages ← IO.mkRef 0
  let peer : Call := fun req => do
    actions.modify (·.push req.action)
    if req.action == .probe then return ⟨req, .need⟩
    let tag := if req.action == .install then "installed" else "observed"
    return ⟨req, .confirmed (report (received 'b') tag)⟩
  let issueAgain := Command.runSender cfg a fresh false (fun _ => wire 65536 peer)
    (fun _ _ => stages.modify (· + 1))
  unless (← issueAgain) == report (received 'b') "installed" do
    throw (IO.userError "missing installation report")
  let saved ← IO.FS.readBinFile fresh
  let binding ← IO.FS.readBinFile (fresh.toString ++ ".publication")
  unless binding == (← IO.FS.readBinFile (a.toString ++ ".issuance")) &&
      (← issueAgain) == report (received 'b') "observed" &&
      (← IO.FS.readBinFile fresh) == saved &&
      (← IO.FS.readBinFile (fresh.toString ++ ".publication")) == binding &&
      (← actions.get) == #[.probe, .install, .observe (received 'b')] && (← stages.get) == 1 do
    throw (IO.userError "repeated delivery changed the first confirmation or reinstalled")
  let partialReply : Call := fun req =>
    pure ⟨req, .confirmed (report (received 'b') "partial" 4)⟩
  let .error _ ← (send a one partialReply).toBaseIO | throw (IO.userError "partial reply succeeded")
  unless (← recover first one good).isNone do throw (IO.userError "partial reply paid")
  discard <| send b two good
  let .error _ ← (send b one good).toBaseIO | throw (IO.userError "sibling recovered pending issuance")
  discard <| send a one good
  unless (← IO.FS.readFile one) == (← IO.FS.readFile two) do throw (IO.userError "ACK bytes differ")
  let some paid ← recover first one (wire 65536 good) | throw (IO.userError "missing first receipt")
  let some sibling ← recover second two (wire 65536 good) | throw (IO.userError "missing sibling receipt")
  let badWinner := {winner with assignment := 3}
  let wrong := {first with query := {first.query with winner := badWinner.handle}}
  let lost : Call := fun _ => throw (IO.userError "offline")
  archiveChecks one two first.query wrong.query
  let trigger := {first.query.selection with trigger := "second"}
  for crossed in [second, wrong, {first with query := {first.query with selection := trigger}},
      {first with reference := received 'c'},
      {first with query := {first.query with registration := none}}] do
    unless (← recover crossed one lost).isNone do throw (IO.userError "crossed issuance")
  let .error _ ← (recover first one lost).toBaseIO | throw (IO.userError "replayed stale observation")
  let .error _ ← (recover first one (wire 65536 partialReply)).toBaseIO
    | throw (IO.userError "changed dependency accepted")
  let resolve := fun (_ : Scope) key (_ : String) => some (if key == left then first else second)
  let policy : Policy Unit Receipt := {
    authenticate := fun _ => some "receiver"
    admit := fun _ _ => false
    interruptUnused := fun _ => false
    delivered := delivered resolve "receiver" }
  let accepts := fun key evidence => (authorize policy scope ⟨scope, (), .acknowledge key "out" evidence⟩).isSome
  unless accepts left paid && accepts right sibling && !(accepts left sibling) && !(accepts right paid) &&
      !(delivered (fun _ _ _ => some {second with key := left}) "receiver" scope "receiver" left "out" paid) &&
      !(delivered (fun _ _ _ => some wrong) "receiver" scope "receiver" left "out" paid) do
    throw (IO.userError "publication payment crossed protected identities")
  let paths : Hydra.Web.Jobsets.NamedPublication.AckPaths :=
    ({} : Hydra.Web.Jobsets.NamedPublication.AckPaths).insert ("demo", "pkg", "1", ["job.b"], "out") one
  let live ← IO.mkRef true
  let visits ← IO.mkRef 0
  let peer : Call := fun req => do
    unless req.action == .observe (received 'b') do throw (IO.userError "wrong pinned operation")
    visits.modify (· + 1)
    unless ← live.get do return ⟨req, .refused⟩
    return ⟨req, .confirmed (report (received 'b') "fresh")⟩
  let read := Hydra.Web.Jobsets.NamedPublication.indexedReader paths 65536
    (fun _ => wire 65536 peer) 65536
  let restart := Command.runSender cfg a one true (fun _ => wire 65536 peer)
    (fun _ _ => throw (IO.userError "restart uploaded"))
  unless (← restart) == report (received 'b') "fresh" do throw (IO.userError "stale restart")
  -- An alternate assignment can carry exactly the same worker receipt.
  -- Its own ACK works, but the original ACK must fail before contacting the peer.
  let changed ← IO.ofExcept (Issue.assemble citation.job "out" citation badWinner
    ⟨o.receiver, o.directory⟩ source o.receipt)
  let alternate := dir / "alternate"
  Command.save alternate changed
  discard <| send alternate (dir / "alternate-ack") good
  let called ← IO.mkRef false
  let echo : Call := fun req => do
    called.set true
    good req
  let replay := fun file => Command.runSender cfg file one true (fun _ => wire 65536 echo)
    (fun _ _ => throw (IO.userError "restart uploaded"))
  let .error _ ← (replay alternate).toBaseIO | throw (IO.userError "crossed assignment")
  if ← called.get then throw (IO.userError "contacted peer for mismatched assignment")
  -- A responder echoing the new challenge with the saved report can still
  -- succeed without consulting any receiving registry.
  unless (← replay a) == report (received 'b') "live" && (← called.get) do
    throw (IO.userError "unexpected authentication of synthetic peer")
  -- The indexed reader additionally checks the exact occurrence beside the ACK.
  let companion := one.toString ++ ".publication"
  let original ← IO.FS.readBinFile companion
  let siblingEvent ← IO.FS.readBinFile (two.toString ++ ".publication")
  let ack ← IO.FS.readBinFile one
  -- The standalone check reads neither occurrence record.
  IO.FS.removeFile (b.toString ++ ".issuance")
  IO.FS.removeFile companion
  unless (← replay b) == report (received 'b') "live" do throw (IO.userError "missing index")
  unless (← archiveRead one first.query).isNone do throw (IO.userError "missing publication supplied an archive entry")
  let .missing ← read first.query | throw (IO.userError "orphan ACK accepted")
  IO.FS.writeBinFile companion siblingEvent
  unless (← replay b) == report (received 'b') "live" do throw (IO.userError "crossed index")
  let .conflict ← read first.query | throw (IO.userError "identical ACK hid crossed issuance")
  IO.FS.writeBinFile companion original
  let .observed root ← read first.query | throw (IO.userError "restored read failed")
  let .conflict ← read wrong.query | throw (IO.userError "wrong assignment reached receiver")
  let .conflict ← read {first.query with selection := trigger} | throw (IO.userError "wrong trigger reached receiver")
  unless some root.path == first.query.workerPath && (← visits.get) == 2 do
    throw (IO.userError "unexpected receiver call")
  live.set false
  let .refused ← read first.query | throw (IO.userError "stale read after release")
  let .error _ ← restart.toBaseIO | throw (IO.userError "restart succeeded after refusal")
  unless (← visits.get) == 4 && accepts left paid && (← IO.FS.readBinFile one) == ack &&
      (← IO.FS.readBinFile companion) == original do
    throw (IO.userError "changed first confirmation or historical payment")

open Hydra.Web.Jobsets.NamedPublication in
private def separateCaptures : IO Unit := IO.FS.withTempDir fun dir => do
  -- One invocation and destination, two distinct dispatches and roots.
  let issue := fun (name : String) (id : UInt64) (srcId dstId : Char) => do
    let o ← order name
    let key := s!"named-{o.history}-{id}-0"
    let src := reference key "/work" "local" srcId
    let dst := reference ("received-" ++ key) "/dest" ("received:" ++ src) dstId
    let worker := report src "worker" 3 name
    let offer : Issue.Offer := ⟨4, 7, o.descriptor⟩
    let winner : Issue.Winner := ⟨o.history, o.scope, id, 0, 2, offer, path "pkg.drv", name,
      path name, worker⟩
    let citation : Issue.Citation := ⟨o.history, o.scope, id, 0, ["job"], name,
      path "pkg.drv", none, #[offer]⟩
    let issued ← IO.ofExcept (Issue.assemble ["job"] name citation winner
      ⟨o.receiver, o.directory⟩ src worker)
    let request : Issuance.Request := ⟨o.receiver, o.directory, src, o.history, o.scope,
      ⟨"/registrations", "demo", "pkg", "trigger", "1", ["job"], name⟩⟩
    let event : Issuance.Stored := ⟨⟨request, citation, toJson "report", issued⟩, some winner, some (toJson "launch")⟩
    let ack := dir / name
    Command.save (ack.toString ++ ".publication") event
    Command.save ack (Json.mkObj [("order", toJson issued), ("report", report dst "first" 3 name)])
    IO.FS.writeFile (ack.toString ++ ".lock") ""
    let query : Publication.Query := ⟨request.selection, 0, citation, event.evidence,
      winner.handle, o.receiver, some winner.path, event.registration?⟩
    return (issued, dst, query)
  let (out, first, q) ← issue "out" 17 'a' 'b'
  let (dev, second, r) ← issue "dev" 18 'c' 'd'
  let paths := (({} : AckPaths).insert ("demo", "pkg", "1", ["job"], "out") (dir / "out")).insert
    ("demo", "pkg", "1", ["job"], "dev") (dir / "dev")
  let left ← IO.ofExcept out.check
  let right ← IO.ofExcept dev.check
  unless out.receiver == dev.receiver && out.directory == dev.directory &&
      left.destination != right.destination && first != second do
    throw (IO.userError "expected separate receiving claims for one logical receiver")
  -- In the first history each hold ends before the other can be used.
  let live ← IO.mkRef #[first]
  let visits ← IO.mkRef (#[] : Array String)
  let peer : Call := fun request => do
    let .observe ref := request.action | throw (IO.userError "unexpected publication")
    visits.modify (·.push ref)
    let held ← live.get
    unless held.contains ref do return ⟨request, .refused⟩
    if request.order == out && ref == first then
      if held.size == 1 then live.set #[second]
      return ⟨request, .confirmed (report ref "fresh" 3 "out")⟩
    unless request.order == dev && ref == second do throw (IO.userError "crossed capture")
    if held.size == 1 then live.set #[]
    return ⟨request, .confirmed (report ref "fresh" 3 "dev")⟩
  let reader := indexedReader paths 65536 (fun _ => wire 65536 peer)
  let queries := #[q, r]
  let rows : Array Hydra.Jobset.Build := queries.map fun query =>
    { selection := ⟨["job"], query.selection.output⟩, status := .succeeded,
      derivationPath := path "pkg.drv", outputPath := query.workerPath, message := some "worker only" }
  let pending : Array Pending := (queries.zip rows).map fun (query, row) =>
    { finish := fun _ => pure row, observe := some fun deadline => do
        let .observed root ← reader (deadline - (← IO.monoMsNow)) query | return none
        unless some root.path == query.workerPath do return none
        return some ⟨query.receiver, true, none⟩ }
  let expired ← enrich 0 pending rows
  unless toJson expired == toJson rows && (← visits.get).isEmpty do
    throw (IO.userError "expired page contacted the receiver or changed worker history")
  let page ← enrich 65536 pending rows
  let expected := rows.map fun row => { row with
    publication := some ⟨"receiver", true, none⟩, message := none }
  unless toJson page == toJson expected &&
      (← visits.get) == #[first, second] && (← live.get).isEmpty do
    throw (IO.userError "missing separate captures")
  let later ← enrich 65536 pending rows
  unless (← visits.get) == #[first, second, first, second] && toJson later == toJson rows do
    throw (IO.userError "refusal changed worker history or reused a past capture")
  -- Both holds now overlap. The page still gives the same observations.
  live.set #[first, second]
  visits.set #[]
  let together ← enrich 65536 pending rows
  unless (toJson together).compress == (toJson page).compress &&
      (← visits.get) == #[first, second] && (← live.get) == #[first, second] do
    throw (IO.userError "joint availability changed an individual publication row")

def main : IO Unit := do
  separateCaptures
  direct
  let o ← order "out"
  let q : Request := ⟨o, ident '0', .probe⟩
  checks q
  recovery o
  subscriberRecovery o
  let actions ← IO.mkRef (#[] : Array Action)
  let installed ← IO.mkRef false
  let receive : Call := fun req => do
    actions.modify (·.push req.action)
    if req.action == .install then installed.set true
    if !(← installed.get) then return ⟨req, .need⟩
    let tag := if req.action == .probe then "retry" else "live"
    return ⟨req, .confirmed (report (received 'b') tag)⟩
  -- The probe and install fit. The full confirmation exceeds the limit
  -- after the effect. The client cannot classify the cut as a refusal.
  let small := (encodeReply ⟨q, .need⟩).size
  let published ← IO.mkRef 0
  let first ← (deliver o none (wire small receive) fun _ => published.modify (· + 1)).toBaseIO
  let .error (.userError "resource limit") := first
    | throw (IO.userError "expected a size error after installation")
  unless (← installed.get) && (← published.get) == 1 &&
      (← actions.get) == #[.probe, .install] do throw (IO.userError "wrong cut or implicit retry")
  let offline : Publish := fun _ => throw (IO.userError "publisher unavailable")
  let call := wire 65536 receive
  let retry ← deliver o none call offline
  let pinned ← deliver o (some (← IO.ofExcept (o.checkReport retry))) call offline
  unless retry == report (received 'b') "retry" && pinned == report (received 'b') "live" &&
      (← actions.get) == #[.probe, .install, .probe, .observe (received 'b')] do
    throw (IO.userError "expected fresh evidence without staging")
