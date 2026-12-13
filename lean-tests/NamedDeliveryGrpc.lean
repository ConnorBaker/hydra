import Hydra.Controller.NamedDelivery.Grpc
import Hydra.Completion.ResourceReservation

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

private def order (name : String) : IO Order := do
  let launch ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"worker", path "pkg.drv", name, none, some "/nix/store", some "local", some "local"⟩)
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

def main : IO Unit := do
  let o ← order "out"
  let q : Request := ⟨o, ident '0', .probe⟩
  checks q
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
