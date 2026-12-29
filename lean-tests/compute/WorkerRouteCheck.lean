import Lean.Meta.Basic
import HydraWorkerRpc.Grpc.RouteCheck

/- Native completion reads and captures NAR receipts. RPC invokes the worker
interface without importing the implementation of launch or staging. -/
open Lean in
run_meta do
  let loaded := (← getEnv).header.moduleNames
  let forbidden := [`HydraNix.Direct, `HydraStore.DerivationReplica, `HydraNixExecution.Agent,
    `HydraNixExecution.ExecutionAuthority, `HydraNixExecution.LaunchDescriptor,
    `HydraNixExecution.LaunchScope, `HydraNixExecution.NixExecutionBoundary]
  let found := loaded.filter fun name => forbidden.any (·.isPrefixOf name)
  unless found.isEmpty do
    throwError "Worker RPC imported Nix launch adapters: {found}"

open Hydra.Agent Hydra.Agent.Grpc.RouteCheck

private def pin (c : Char) := String.ofList (List.replicate 64 c)
private def token (n : UInt8) := ByteArray.mk (Array.replicate 32 n)

def main : IO Unit := do
  let route : NamedAuthority.Route := ⟨pin 'a', pin 'b', 18446744073709551615⟩
  let request := NamedAuthority.Grpc.encodeRequest (token 1) route .verify
  let next := NamedAuthority.Grpc.encodeRequest (token 2) route .verify
  let seen := (route.history, some route.scope)
  let reads ← IO.mkRef 0
  let authority : Hydra.Agent.Grpc.RouteAuthority :=
    ⟨reads.modify (· + 1) *> pure seen, route.claimant⟩
  let server := register Grpc.Server.empty (some route.history) authority
  let headers := #[Grpc.Metadata.contentTypeGrpc, Grpc.Metadata.path service method]
  let send := fun body => server.handlerFor none false 1 headers body true false
  let frame := Grpc.Message.encodeId request
  let good ← send frame
  let reply ← Hydra.Transport.Grpc.unaryBody method 256 ⟨good.headers, good.trailers, good.body, none⟩
  unless accepts request reply && !accepts next reply && !accepts ByteArray.empty ByteArray.empty &&
      !accepts request (NamedAuthority.Grpc.encodeReply request .verify ()) &&
      !accepts request (ByteArray.mk #[8, 1]) && !accepts request (reply ++ reply) do
    throw (IO.userError "worker receipt did not distinguish the invocation and service")
  let dispatch : Control.DispatchHandle := ⟨⟨1, 0⟩, ⟨29, route.claimant, 0, "builder"⟩⟩
  let claim := NamedAuthority.Grpc.encodeRequest (token 3) route (.claim dispatch .direct)
  let .ok (_, .claim _ .direct) := NamedAuthority.Grpc.decodeRequest claim
    | throw (IO.userError "invalid claim control")
  if accepts claim (receipt claim) then throw (IO.userError "accepted a claim as a route check")
  for bad in [frame ++ frame, Grpc.Message.encodeId claim, Grpc.Message.encodeId (request ++ request),
      Grpc.Message.encodeId (NamedAuthority.Grpc.encodeRequest ByteArray.empty route .verify)] do
    let result ← send bad
    unless (Grpc.Client.statusFromHeaders result.headers result.trailers).code == .invalidArgument &&
        result.body.isEmpty do
      throw (IO.userError "accepted multiple messages, a command or a malformed challenge")
  let reject := fun pinned source => do
    let (body, status) ← handle pinned source request
    unless body.isEmpty && status.code == .unavailable do
      throw (IO.userError "accepted missing or mismatched worker identity")
  reject none authority
  reject (some (pin 'c')) authority
  reject (some route.history) { authority with claimant := 0 }
  unless (← reads.get) == 1 do throw (IO.userError "queried the ledger before validating the request")
  for changed in [(pin 'c', some route.scope), (route.history, some (pin 'c')), (route.history, none)] do
    reject (some route.history) { authority with read := pure changed }
  reject (some route.history) { authority with read := throw (IO.userError "unavailable") }
  let actor ← IO.ofExcept (WorkerInstance.parse (pin 'x' ++ pin 'y'))
  let other ← IO.ofExcept (WorkerInstance.parse "old")
  let extended := instanceRequest (token 1) route actor
  let answer := handleInstance (some route.history) authority actor
  for challenge in [request, extended] do
    let (body, status) ← answer challenge
    unless status.code == .ok && body == receipt challenge do
      throw (IO.userError "instance listener dropped a valid challenge")
  let before ← reads.get
  for bad in [instanceRequest (token 1) route other, extended ++ extended, claim] do
    let (body, status) ← answer bad
    unless status.code == .invalidArgument && body.isEmpty && (← reads.get) == before do
      throw (IO.userError "invalid instance check reached the authority")
