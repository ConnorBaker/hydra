import HydraWorkerRpc.NamedAuthority.Grpc
import HydraWorkerRpc.NamedAuthority.Managed.Codec
import HydraWorkerRpcLaws.NamedAuthority.Resolve

/-! Reuse the same dispatch across invocations, including the ambiguous
case in which the first claim committed and the worker retries. -/

open Hydra.Agent.NamedAuthority
open Hydra.Agent.NamedAuthority.Grpc
open Hydra.Agent.Control (DispatchHandle)

private def held : DispatchHandle := ⟨⟨2, 3⟩, ⟨4, 5, 2 ^ 80, "profile"⟩⟩
private def route : Route :=
  ⟨String.ofList (List.replicate 64 'a'), String.ofList (List.replicate 64 'b'), 5⟩
private def token (n : UInt8) := ByteArray.mk (Array.replicate 32 n)

deriving instance DecidableEq for Hydra.Agent.Recovery.ManagedPermission
private instance (cmd : Managed.Command) : DecidableEq (Managed.Response cmd) := by
  cases cmd <;> try infer_instance
  letI : DecidableEq (Array (UInt64 × UInt64 × String)) := inferInstance
  rename_i q; cases q <;> infer_instance

private def casesByTag : List (Σ c, Response c) := [
  ⟨.verify, ()⟩, ⟨.permission held, .unknown⟩,
  ⟨.permission held, .unrecorded⟩, ⟨.permission held, .claimed⟩,
  ⟨.permission held, .retiredUnused⟩, ⟨.permission held, .retiredClaimed⟩,
  ⟨.current held, true⟩, ⟨.current held, false⟩,
  ⟨.claim held .direct, .acquired⟩, ⟨.claim held .direct, .alreadyClaimed⟩, ⟨.claim held .direct, .refused⟩,
  ⟨.retire held, .unused⟩, ⟨.retire held, .claimed⟩, ⟨.retire held, .unavailable⟩,
  ⟨.resolve held .succeeded, .committed⟩, ⟨.resolve held .failed, .alreadyCommitted⟩,
  ⟨.resolve held .cancelled, .conflict⟩, ⟨.resolve held .failed, .unknown⟩,
  ⟨.resolve held .succeeded, .stale⟩, ⟨.release held, true⟩, ⟨.release held, false⟩]

private def checkResult (cmd : Command) (expected : Response cmd) (tag : Nat) : IO ByteArray := do
  let request := encodeRequest (token 0) route cmd
  let (bytes, status) ← handle (fun observed command => do
    unless observed = route do throw (IO.userError "changed route")
    if same : cmd = command then return same ▸ expected
    throw (IO.userError "changed request")) request
  let decoded ← IO.ofExcept (decodeReply request bytes)
  let reply ← IO.ofExcept (hydra_authority_v1.AuthorityReply.decode bytes)
  unless status.code == .ok && decoded == ⟨cmd, expected⟩ && reply.result.toNat == tag do
    throw (IO.userError s!"changed authority result {tag}")
  for other in [encodeRequest (token 1) route cmd,
      encodeRequest (token 0) { route with scope := route.history } cmd,
      encodeRequest (token 0) { route with history := route.scope } cmd] do
    if let .ok _ := decodeReply other bytes then throw (IO.userError "replayed receipt")
  -- Keep the invocation and all other coordinates fixed, including the decision.
  let crossed := { held with dispatch := { held.dispatch with descriptor := "other" } }
  let changed : Option Command := match cmd with
    | .claim _ source => some (.claim crossed source)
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
  let interrupted : Call := fun _ command => do
    let prior ← claimed.modifyGet fun before => (before, true)
    unless prior do throw (IO.userError "reply lost after claim")
    match (dependent := true) command with
    | .claim .. => return .alreadyClaimed
    | _ => throw (IO.userError "expected claim")
  let (empty, lost) ← handle interrupted claim
  unless lost.code == .unavailable && empty.isEmpty do throw (IO.userError "ambiguous claim acknowledged")
  let retry := encodeRequest (token 1) route cmd
  let (receipt, status) ← handle interrupted retry
  let ⟨.claim .., .alreadyClaimed⟩ ← IO.ofExcept (decodeReply retry receipt)
    | throw (IO.userError "lost reply enabled a second launch")
  unless status.code == .ok do throw (IO.userError "retry unconfirmed")

-- Repeating the same bytes admits both answers. A new challenge excludes
-- the prior bytes, but decoding alone cannot identify a real callback.
private def checkResolve : IO Unit := do
  let command := Command.resolve held .succeeded
  let request := encodeRequest (token 0) route command
  let committed ← IO.mkRef false
  let callback : Call := fun submitted cmd => do
    unless (submitted, cmd) = (route, command) do throw (IO.userError "wrong resolution")
    match (dependent := true) cmd with
    | .resolve .. => return if ← committed.swap true then .alreadyCommitted else .committed
    | _ => throw (IO.userError "expected resolution")
  let (first, firstStatus) ← handle callback request
  let (second, secondStatus) ← handle callback request
  unless firstStatus.code == .ok && secondStatus.code == .ok do throw (IO.userError "resolution failed")
  let ⟨.resolve .., .alreadyCommitted⟩ ← IO.ofExcept (decodeReply request second)
    | throw (IO.userError "wrong repeated resolution")
  let ⟨.resolve .., .committed⟩ ← IO.ofExcept (decodeReply request first)
    | throw (IO.userError "lost first resolution")
  let fresh := encodeRequest (token 1) route command
  if let .ok _ := decodeReply fresh first then throw (IO.userError "resolution crossed challenges")
  let ⟨.resolve .., .committed⟩ ← IO.ofExcept (decodeReply fresh (encodeReply fresh command .committed))
    | throw (IO.userError "missing canonical resolution encoding")

private def checkBound : IO Unit := do
  let i ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse "Pod-A")
  let j ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse "pod-A")
  let cmd := Command.claim held (.bound i)
  let request := encodeRequest (token 0) route cmd
  let wire ← IO.ofExcept (hydra_authority_v1.AuthorityRequest.decode request)
  unless wire.operation == 8 && wire.instance == i.text do
    throw (IO.userError "changed bound claim encoding")
  let bare := encodeRequest (token 0) route (.claim held .direct)
  let other := encodeRequest (token 0) route (.claim held (.bound j))
  for outcome in [Hydra.Agent.Recovery.Claim.acquired, .alreadyClaimed, .refused], tag in [9:12] do
    let bytes ← checkResult cmd outcome tag
    for wrong in [bare, other] do
      if let .ok _ := decodeReply wrong bytes then throw (IO.userError "bound receipt replayed")
      if let .ok _ := decodeReply request (encodeReply wrong cmd outcome) then
        throw (IO.userError "foreign receipt accepted for bound claim")
  if let .ok _ := decodeReply request (encodeReply request (.permission held) .claimed) then
    throw (IO.userError "wrong operation accepted for bound claim")
  let encode := hydra_authority_v1.AuthorityRequest.encode
  let invalid := ["", " Pod-A", "Pod/A", "Pöd-A", String.ofList (List.replicate 129 'a')]
  let badInstances := invalid.map fun text => encode {wire with «instance» := text}
  let badOperations := [1, 2, 3, 4, 5, 6, 7, 9].map fun op => encode {wire with operation := op}
  let duplicate := Proto.Wire.encodeString request 8 i.text
  for bad in badInstances ++ badOperations ++ [duplicate, encode {wire with decision := 1},
      bare ++ ByteArray.mk #[66, 0]] do
    let called ← IO.mkRef false
    let (body, status) ← handle (fun _ _ => do called.set true; throw (IO.userError "malformed request reached callback")) bad
    if (← called.get) || status.code != .invalidArgument || !body.isEmpty then
      throw (IO.userError "malformed instance reached authority")
  checkInterrupted cmd

private def checkManaged : IO Unit := do
  let d := held
  let grant : Managed.Grant := ⟨2, 3, 4, toString d.assignment⟩
  let approved : Managed.Command :=
    .winner (.approved grant "authority" "token" "{}" "receiver" "/registry")
  let scan : Managed.Command := .scan "scope" (some ⟨⟨1, 3⟩, 1⟩) 2
  -- The SQLite inventory compares numerically. 9 precedes 10.
  let ten : Hydra.Agent.Recovery.ManagedBinding UInt64 UInt64 String := ⟨{d with request := 10}, "second"⟩
  let nine : Hydra.Agent.Recovery.ManagedBinding UInt64 UInt64 String := ⟨{d with request := 9}, "first"⟩
  let claim : Managed.Command := .claim d "scope" "occurrence"
  let exchanges : List (Σ c, Managed.Response c) := [
    ⟨.read d, none⟩, ⟨.read d, some ⟨⟨"scope", "occurrence"⟩, none⟩⟩,
    ⟨.read d, some ⟨⟨"scope", "occurrence"⟩, some "evidence"⟩⟩,
    ⟨claim, .acquired⟩, ⟨claim, .alreadyClaimed⟩, ⟨claim, .refused⟩,
    ⟨.quiet d "scope" "occurrence" "evidence", true⟩,
    ⟨.retire d "scope" "occurrence", false⟩, ⟨scan, #[nine, ten]⟩,
    ⟨.winner (.dispatch 2 3), none⟩,
    ⟨.winner (.dispatch 2 3), some (4, d.assignment, d.descriptor)⟩,
    ⟨.winner (.retired grant), (d.descriptor, d.assignment, ⟨⟨"scope", "occurrence"⟩, "evidence"⟩)⟩,
    ⟨approved, (d.assignment, false, #[(4, 5, d.descriptor)], "{}")⟩]
  let encode := Managed.encodeRequest (token 0) route
  for ⟨cmd, result⟩ in exchanges, tag in [1:14] do
    let request := encode cmd
    let bytes := Managed.encodeReply request cmd result
    let decoded ← IO.ofExcept (Managed.decodeRequest route request)
    let reply ← IO.ofExcept (Managed.decodeReply route request bytes)
    let wire ← IO.ofExcept (hydra_authority_v1.ManagedReply.decode bytes)
    unless decoded = cmd ∧ reply = ⟨cmd, result⟩ ∧ wire.outcome.toNat = tag do
      throw (IO.userError s!"changed managed exchange {tag}")
    for (actual, invocation) in [(route, Managed.encodeRequest (token 1) route cmd),
        ({route with scope := route.history}, request), ({route with claimant := 6}, request)] do
      if let .ok _ := Managed.decodeReply actual invocation bytes then
        throw (IO.userError "managed receipt replayed across invocation or route")
  let crossed := encode (.claim {d with descriptor := "other"} "scope" "occurrence")
  if let .ok _ := Managed.decodeReply route crossed (Managed.encodeReply (encode claim) claim .acquired) then
    throw (IO.userError "managed receipt crossed dispatches")
  let quiet := Managed.Command.quiet d "scope" "occurrence" "evidence"
  if let .ok _ := Managed.decodeReply route (encode claim) (Managed.encodeReply (encode claim) quiet true) then
    throw (IO.userError "quiet result accepted for claim")
  let bad : List (Σ c, Managed.Response c) := [
    ⟨approved, (d.assignment, false, #[(4, 6, d.descriptor)], "{}")⟩,
    ⟨approved, (1, false, #[(4, 5, d.descriptor)], "{}")⟩,
    ⟨approved, (d.assignment, false, #[(4, 5, d.descriptor), (4, 5, d.descriptor)], "{}")⟩,
    ⟨scan, #[ten, nine]⟩, ⟨scan, #[ten, ten]⟩, ⟨.scan "scope" none 1, #[nine, ten]⟩,
    ⟨scan, #[⟨{d with request := 1, assignment := 1}, "cursor"⟩]⟩,
    ⟨scan, #[⟨{d with claimant := 6}, "other"⟩]⟩]
  for ⟨cmd, result⟩ in bad do
    let request := encode cmd
    if let .ok _ := Managed.decodeReply route request (Managed.encodeReply request cmd result) then
      throw (IO.userError "managed result disagreed with its request")
  let wrong := Managed.encodeReply (encode approved) (.winner (.dispatch 2 3)) (some (4, d.assignment, d.descriptor))
  if let .ok _ := Managed.decodeReply route (encode approved) wrong then
    throw (IO.userError "dispatch accepted for approval")
  for malformed in [encode (.read {d with claimant := 6}), encode (.claim d "" "occurrence"),
      encode (.scan "scope" none (2 ^ 32 + 1)), encode claim ++ ByteArray.mk #[40, 2]] do
    if let .ok _ := Managed.decodeRequest route malformed then
      throw (IO.userError "malformed managed request admitted")

def main : IO Unit := do
  checkManaged
  for ⟨cmd, expected⟩ in casesByTag, tag in [1:22] do
    discard <| checkResult cmd expected tag
  checkBound
  checkResolve
  let claim := encodeRequest (token 0) route (.claim held .direct)
  for bad in [claim ++ ByteArray.mk #[40, 4], encodeRequest (token 0) {route with claimant := 6} (.claim held .direct)] do
    let called ← IO.mkRef false
    let (_, status) ← handle (fun _ _ => do called.set true; throw (IO.userError "malformed request reached callback")) bad
    if (← called.get) || status.code == .ok then throw (IO.userError "malformed claim admitted")
  checkInterrupted (.claim held .direct)
  let release := encodeRequest (token 0) route (.release held)
  let wrong := encodeReply release (.claim held .direct) .acquired
  let crossed : Call := fun _ c => IO.ofExcept (decodeReplyFor c release wrong)
  for call in [crossed, fun _ _ => throw (IO.userError "lost")] do
    let (bytes, status) ← handle call release
    if status.code == .ok || !bytes.isEmpty then throw (IO.userError "unconfirmed release acknowledged")
  if let .ok _ := decodeReply release wrong then
    throw (IO.userError "wrong operation accepted")
  IO.println "Named authority checked 21 common and 13 managed result tags, replay and ambiguous release"
