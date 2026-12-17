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

open hydra_authority_v1 (AuthorityRequest)

-- A 128-byte actor, ordinary challenge and echoed envelope.
private def instanceLimit := 400

/-- An opt-in VERIFY at WorkerRoute.Check. NamedAuthority.Invoke never
accepts this form. Bind the actor to the same fresh invocation and route. -/
def instanceRequest (nonce : ByteArray) (route : NamedAuthority.Route) (actor : WorkerInstance) :
    ByteArray :=
  AuthorityRequest.encode {
    invocation := nonce, history := route.history, scope := route.scope,
    claimant := toString route.claimant, operation := 1, «instance» := actor.text }

/-- Check canonical bytes against the listener's own immutable identity
before handing the ordinary verification to its route authority. -/
def instanceCheck (actor : WorkerInstance) (request : ByteArray) : Option ByteArray := do
  guard (request.size ≤ instanceLimit)
  let wire ← (AuthorityRequest.decode request).toOption
  guard (wire.instance = actor.text ∧ AuthorityRequest.encode wire = request)
  let plain := AuthorityRequest.encode {wire with «instance» := ""}
  guard (validCheck plain)
  return plain

theorem instanceCheck_bound {actor request plain}
    (ok : instanceCheck actor request = some plain) :
    ∃ wire, AuthorityRequest.decode request = .ok wire ∧ wire.instance = actor.text ∧
      AuthorityRequest.encode wire = request ∧
      plain = AuthorityRequest.encode {wire with «instance» := ""} ∧ validCheck plain = true := by
  unfold instanceCheck at ok
  simp only [Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, w, decoded, _, same, _, checked, eq⟩ := ok
  cases h : AuthorityRequest.decode request <;> simp [h, Except.toOption] at decoded
  subst w
  simp [guard] at same checked
  cases eq
  exact ⟨_, rfl, same.1, same.2, rfl, checked⟩

/-- Keep ordinary Check unchanged. A positive actor-specific reply must
echo the entire extended request, never just the ordinary verification. -/
def handleInstance (pinned : Option String) (authority : RouteAuthority)
    (actor : WorkerInstance) (request : ByteArray) : IO (ByteArray × _root_.Grpc.Status) := do
  if request.size ≤ maxMessage && validCheck request then return ← handle pinned authority request
  let some plain := instanceCheck actor request
    | return (ByteArray.empty, .invalidArgument "expected a check for this worker instance")
  let (_, status) ← handle pinned authority plain
  return (if status.code == .ok then receipt request else ByteArray.empty, status)

def registerInstance (server : _root_.Grpc.Server) (pinned : Option String)
    (authority : RouteAuthority) (actor : WorkerInstance) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary server service method (handleInstance pinned authority actor)

/-- Require the actor-aware receipt. An ordinary listener, unsupported
method or late response supplies no evidence for automatic advertisement. -/
def clientInstance (endpoint : Hydra.Transport.Grpc.Endpoint) (route : NamedAuthority.Route)
    (actor : WorkerInstance) : IO Bool := do
  try
    let deadline ← endpoint.deadline
    let nonce ← IO.getRandomBytes 32
    let request := instanceRequest nonce route actor
    let plain := NamedAuthority.Grpc.encodeRequest nonce route .verify
    unless validCheck request = false ∧ instanceCheck actor request = some plain ∧
        NamedAuthority.Grpc.decodeRequest plain = .ok (route, .verify) do return false
    let bytes ← endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some maxReceived)
        fun connection => do
      let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceived
        service method endpoint.authority request
      Hydra.Transport.Grpc.unaryBody "worker instance" instanceLimit response
    return bytes == receipt request && (← IO.monoMsNow) < deadline
  catch _ => return false

end Hydra.Agent.Grpc.RouteCheck
