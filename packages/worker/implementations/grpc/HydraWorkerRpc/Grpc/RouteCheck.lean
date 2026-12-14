import HydraWorkerRpc.Grpc
import HydraWorkerRpc.NamedAuthority.Grpc

/-! A named worker checks its own route without dispatching a worker command.
A reply concerns one read on a trusted listener. It does not authenticate the
worker or promise that it can accept work. -/

namespace Hydra.Agent.Grpc.RouteCheck

open hydra_authority_v1 (WorkerRouteReceipt)

def service := "hydra.authority.v1.WorkerRoute"
def method := "Check"

-- Two 64-byte pins, a 32-byte invocation, a decimal UInt64 and framing.
private def maxMessage := 256
private def maxReceived := 32768

/-- The worker's cache, configured claimant and current route must all agree. -/
def matchesRoute (route : NamedAuthority.Route) (pinned : Option String) (allowed : UInt64)
    (seen : String × Option String) : Bool :=
  pinned == some route.history && allowed == route.claimant && seen == (route.history, some route.scope)

theorem matchesRoute_iff {route pinned allowed seen} :
    matchesRoute route pinned allowed seen = true ↔
      pinned = some route.history ∧ allowed = route.claimant ∧ seen = (route.history, some route.scope) := by
  simp [matchesRoute, and_assoc]

def receipt (request : ByteArray) : ByteArray :=
  WorkerRouteReceipt.encode ⟨request⟩

def validCheck (request : ByteArray) : Bool :=
  match NamedAuthority.Grpc.decodeRequest request with
  | .ok (_, .verify) => true
  | _ => false

/-- A worker receipt must echo the whole challenge. An authority VERIFY reply
also contains the result tag and cannot pass the canonical byte comparison. -/
def accepts (request bytes : ByteArray) : Bool :=
  bytes.size ≤ maxMessage && (WorkerRouteReceipt.decode bytes).toOption.map (·.echo) == some request &&
    bytes == receipt request && validCheck request

def handle (pinned : Option String) (authority : RouteAuthority) (request : ByteArray) :
    IO (ByteArray × _root_.Grpc.Status) := do
  unless request.size ≤ maxMessage do
    return (ByteArray.empty, .invalidArgument "oversized worker route check")
  let .ok (route, .verify) := NamedAuthority.Grpc.decodeRequest request
    | return (ByteArray.empty, .invalidArgument "expected a named route check")
  let unavailable := (ByteArray.empty, _root_.Grpc.Status.unavailable "worker route unconfirmed")
  unless pinned == some route.history && authority.claimant == route.claimant do return unavailable
  let .ok seen ← authority.read.toBaseIO | return unavailable
  unless matchesRoute route pinned authority.claimant seen do return unavailable
  return (receipt request, .ok)

def register (server : _root_.Grpc.Server) (pinned : Option String)
    (authority : RouteAuthority) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary server service method (handle pinned authority)

/-- Use a fresh challenge for each physical call. A missing, malformed or
late reply yields no positive observation. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) (route : NamedAuthority.Route) : IO Bool := do
  try
    let deadline ← endpoint.deadline
    let request := NamedAuthority.Grpc.encodeRequest (← IO.getRandomBytes 32) route .verify
    let .ok (decoded, .verify) := NamedAuthority.Grpc.decodeRequest request | return false
    unless decoded = route do return false
    let bytes ← endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some maxReceived)
        fun connection => do
      let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceived
        service method endpoint.authority request
      Hydra.Transport.Grpc.unaryBody "worker route" maxMessage response
    unless accepts request bytes do return false
    return (← IO.monoMsNow) < deadline
  catch _ => return false

end Hydra.Agent.Grpc.RouteCheck
