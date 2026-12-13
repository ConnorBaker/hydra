import HydraWorkerRpc.NamedAuthority.Grpc

/-! Reuse the same dispatch across invocations, including the ambiguous
case in which the first claim committed and the worker retries. -/

open Hydra.Agent.NamedAuthority
open Hydra.Agent.NamedAuthority.Grpc
open Hydra.Agent.Control (DispatchHandle)

private def held : DispatchHandle := ⟨⟨2, 3⟩, ⟨4, 5, 2 ^ 80, "profile"⟩⟩
private def route : Route :=
  ⟨String.ofList (List.replicate 64 'a'), String.ofList (List.replicate 64 'b'), 5⟩
private def token (n : UInt8) := ByteArray.mk (Array.replicate 32 n)

private def casesByTag : List (Command × Reply) := [
  (.verify, .verified), (.permission held, .permission .unknown),
  (.permission held, .permission .unrecorded), (.permission held, .permission .claimed),
  (.permission held, .permission .retiredUnused), (.permission held, .permission .retiredClaimed),
  (.current held, .current true), (.current held, .current false),
  (.claim held, .claim .acquired), (.claim held, .claim .alreadyClaimed), (.claim held, .claim .refused),
  (.retire held, .retire .unused), (.retire held, .retire .claimed), (.retire held, .retire .unavailable),
  (.resolve held .succeeded, .resolve .committed), (.resolve held .failed, .resolve .alreadyCommitted),
  (.resolve held .cancelled, .resolve .conflict), (.resolve held .failed, .resolve .unknown),
  (.resolve held .succeeded, .resolve .stale), (.release held, .release true), (.release held, .release false)]

private def checkResult (cmd : Command) (expected : Reply) (tag : Nat) : IO ByteArray := do
  let request := encodeRequest (token 0) route cmd
  let (bytes, status) ← handle (fun observed command => do
    unless (observed, command) = (route, cmd) do throw (IO.userError "changed request")
    return expected) request
  let decoded ← IO.ofExcept (decodeReply request bytes)
  let reply ← IO.ofExcept (hydra_authority_v1.AuthorityReply.decode bytes)
  unless status.code == .ok && decoded == expected && reply.result.toNat == tag do
    throw (IO.userError s!"changed authority result {tag}")
  for other in [encodeRequest (token 1) route cmd,
      encodeRequest (token 0) { route with scope := route.history } cmd,
      encodeRequest (token 0) { route with history := route.scope } cmd] do
    if let .ok _ := decodeReply other bytes then throw (IO.userError "replayed receipt")
  -- Keep the invocation and all other coordinates fixed, including the decision.
  let crossed := { held with dispatch := { held.dispatch with descriptor := "other" } }
  let changed : Option Command := match cmd with
    | .claim _ => some (.claim crossed)
    | .resolve _ decision => some (.resolve crossed decision)
    | .release _ => some (.release crossed)
    | _ => none
  if let some command := changed then
    let other := encodeRequest (token 0) route command
    unless (← IO.ofExcept (decodeRequest other)) = (route, command) do
      throw (IO.userError "changed descriptor did not round-trip")
    if let .ok _ := decodeReply other bytes then
      throw (IO.userError s!"authority receipt {tag} crossed descriptors")
  return bytes

private def checkInterrupted (cmd : Command) : IO Unit := do
  let claim := encodeRequest (token 0) route cmd
  let claimed ← IO.mkRef false
  let interrupted : Call := fun _ _ => do
    let prior ← claimed.modifyGet fun before => (before, true)
    unless prior do throw (IO.userError "reply lost after claim")
    return .claim .alreadyClaimed
  let (empty, lost) ← handle interrupted claim
  unless lost.code == .unavailable && empty.isEmpty do throw (IO.userError "ambiguous claim acknowledged")
  let retry := encodeRequest (token 1) route cmd
  let (receipt, status) ← handle interrupted retry
  let .claim .alreadyClaimed ← IO.ofExcept (decodeReply retry receipt)
    | throw (IO.userError "lost reply enabled a second launch")
  unless status.code == .ok do throw (IO.userError "retry unconfirmed")

private def checkBound : IO Unit := do
  let i ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse "Pod-A")
  let j ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse "pod-A")
  let cmd := Command.claimAt held i
  let request := encodeRequest (token 0) route cmd
  let wire ← IO.ofExcept (hydra_authority_v1.AuthorityRequest.decode request)
  unless wire.operation == 8 && wire.instance == i.text do
    throw (IO.userError "changed bound claim encoding")
  let bare := encodeRequest (token 0) route (.claim held)
  let other := encodeRequest (token 0) route (.claimAt held j)
  for outcome in [Reply.claim .acquired, .claim .alreadyClaimed, .claim .refused], tag in [9:12] do
    let bytes ← checkResult cmd outcome tag
    for wrong in [bare, other] do
      if let .ok _ := decodeReply wrong bytes then throw (IO.userError "bound receipt replayed")
      if let .ok _ := decodeReply request (encodeReply wrong outcome) then
        throw (IO.userError "foreign receipt accepted for bound claim")
  if let .ok _ := decodeReply request (encodeReply request (.permission .claimed)) then
    throw (IO.userError "wrong operation accepted for bound claim")
  let encode := hydra_authority_v1.AuthorityRequest.encode
  let invalid := ["", " Pod-A", "Pod/A", "Pöd-A", String.ofList (List.replicate 129 'a')]
  let badInstances := invalid.map fun text => encode {wire with «instance» := text}
  let badOperations := [1, 2, 3, 4, 5, 6, 7, 9].map fun op => encode {wire with operation := op}
  let duplicate := Proto.Wire.encodeString request 8 i.text
  for bad in badInstances ++ badOperations ++ [duplicate, encode {wire with decision := 1},
      bare ++ ByteArray.mk #[66, 0]] do
    let called ← IO.mkRef false
    let (body, status) ← handle (fun _ _ => do called.set true; return .claim .acquired) bad
    if (← called.get) || status.code != .invalidArgument || !body.isEmpty then
      throw (IO.userError "malformed instance reached authority")
  checkInterrupted cmd

def main : IO Unit := do
  for (cmd, expected) in casesByTag, tag in [1:22] do
    discard <| checkResult cmd expected tag
  checkBound
  let claim := encodeRequest (token 0) route (.claim held)
  for bad in [claim ++ ByteArray.mk #[40, 4], encodeRequest (token 0) {route with claimant := 6} (.claim held)] do
    let called ← IO.mkRef false
    let (_, status) ← handle (fun _ _ => do called.set true; return .claim .acquired) bad
    if (← called.get) || status.code == .ok then throw (IO.userError "malformed claim admitted")
  checkInterrupted (.claim held)
  let release := encodeRequest (token 0) route (.release held)
  for call in ([(fun _ _ => pure (.claim .acquired)), (fun _ _ => throw (IO.userError "lost"))] : List Call) do
    let (bytes, status) ← handle call release
    if status.code == .ok || !bytes.isEmpty then throw (IO.userError "unconfirmed release acknowledged")
  if let .ok _ := decodeReply release (encodeReply release (.claim .acquired)) then
    throw (IO.userError "wrong operation accepted")
  IO.println "Named authority checked all 21 result tags and rejected replay and ambiguous release"
