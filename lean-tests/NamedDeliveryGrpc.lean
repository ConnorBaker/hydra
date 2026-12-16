import HydraDelivery.NamedDelivery.Command
import HydraDelivery.NamedDelivery.Direct.Command
import HydraDeliveryRpc.NamedDelivery.Grpc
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

private def report (ref tag : String) (depSize : Nat := 3) : Json :=
  let root := path "pkg"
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
  let bytes := encodeRequest q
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

def main : IO Unit := do
  direct
  let o ← order "out"
  let q : Request := ⟨o, ident '0', .probe⟩
  checks q
  recovery o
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
