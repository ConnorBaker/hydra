module

public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.NamedAuthority.Grpc

/-! A named worker checks its own route without dispatching a worker command.
A reply concerns one read on a trusted listener. It does not authenticate the
worker or promise that it can accept work. -/

public section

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

private def handleAuthorized (pinned : Option String) (authority : RouteAuthority)
    (route : NamedAuthority.Route) (request : ByteArray) : OptionT IO ByteArray := do
  guard (pinned == some route.history && authority.claimant == route.claimant)
  let .ok seen ← OptionT.lift authority.read.toBaseIO | failure
  guard (matchesRoute route pinned authority.claimant seen)
  return receipt request

def handle (pinned : Option String) (authority : RouteAuthority) (request : ByteArray) :
    IO (ByteArray × _root_.Grpc.Status) := do
  unless request.size ≤ maxMessage do
    return (ByteArray.empty, .invalidArgument "oversized worker route check")
  let .ok (route, .verify) := NamedAuthority.Grpc.decodeRequest request
    | return (ByteArray.empty, .invalidArgument "expected a named route check")
  match ← (handleAuthorized pinned authority route request).run with
  | some bytes => return (bytes, .ok)
  | none => return (ByteArray.empty, _root_.Grpc.Status.unavailable "worker route unconfirmed")

def register (server : _root_.Grpc.Server) (pinned : Option String)
    (authority : RouteAuthority) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary server service method (handle pinned authority)

private def callUnary (endpoint : Hydra.Transport.Grpc.Endpoint) (deadline : Nat)
    (label : String) (limit : Nat) (request : ByteArray) : IO ByteArray :=
  endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some maxReceived)
      fun connection => do
    let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceived
      service method endpoint.authority request
    Hydra.Transport.Grpc.unaryBody label limit response

private def runBoolCheck (action : OptionT IO Unit) : IO Bool :=
  tryCatch (do return (← action.run).isSome) (fun _ => pure false)

private def checkChallenge (endpoint : Hydra.Transport.Grpc.Endpoint) (deadline : Nat)
    (route : NamedAuthority.Route) (request : ByteArray) : OptionT IO Unit := do
  let .ok (decoded, .verify) := NamedAuthority.Grpc.decodeRequest request | failure
  guard (decoded = route)
  let bytes ← OptionT.lift (callUnary endpoint deadline "worker route" maxMessage request)
  guard (accepts request bytes)
  guard ((← OptionT.lift IO.monoMsNow) < deadline)

/-- Use a fresh challenge for each physical call. A missing, malformed or
late reply yields no positive observation. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) (route : NamedAuthority.Route) : IO Bool :=
  runBoolCheck do
    let deadline ← OptionT.lift endpoint.deadline
    let nonce ← OptionT.lift (IO.getRandomBytes 32)
    checkChallenge endpoint deadline route (NamedAuthority.Grpc.encodeRequest nonce route .verify)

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

local instance {ε α : Type _} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse nofun
  | .error _, .ok _ => .isFalse nofun

/-- Require the actor-aware receipt. An ordinary listener, unsupported
method or late response supplies no evidence for automatic advertisement. -/
def clientInstance (endpoint : Hydra.Transport.Grpc.Endpoint) (route : NamedAuthority.Route)
    (actor : WorkerInstance) : IO Bool :=
  runBoolCheck do
    let deadline ← OptionT.lift endpoint.deadline
    let nonce ← OptionT.lift (IO.getRandomBytes 32)
    let request := instanceRequest nonce route actor
    let plain := NamedAuthority.Grpc.encodeRequest nonce route .verify
    guard (validCheck request = false ∧ instanceCheck actor request = some plain)
    let .ok (decoded, .verify) := NamedAuthority.Grpc.decodeRequest plain | failure
    guard (decoded = route)
    let bytes ← OptionT.lift (callUnary endpoint deadline "worker instance" instanceLimit request)
    guard (bytes == receipt request)
    guard ((← OptionT.lift IO.monoMsNow) < deadline)

end Hydra.Agent.Grpc.RouteCheck
