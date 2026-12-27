module

public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec

/-! A listener for instance-bound admission. Only the protected authority
port consumes permission. Legacy claim and historical lookup use a
different method. -/

public section

namespace Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc

open Hydra.Transport.Grpc

def service := "hydra.authority.v1.ManagedAdmission"

def method := "Invoke"

/-- Invoke precisely the port operation selected by this command. -/
def dispatch {route : Route} (authority : At route) :
    (command : RoutedCommand route) → IO (Response command.val)
  | ⟨⟨.claim, actor, handle, occurrence⟩, assigned⟩ =>
    authority.claim actor ⟨handle, assigned⟩ occurrence
  | ⟨⟨.readLaunchable, actor, handle, occurrence⟩, assigned⟩ =>
    authority.readLaunchable actor ⟨handle, assigned⟩ occurrence

private def handlerSpec {route : Route} (authority : At route) :
    UnaryHandlerSpec (ByteArray × RoutedCommand route) ByteArray where
  decode request :=
    ((decodeAt route request).mapError fun _ => "invalid managed admission request").map
      fun (_, command) => (request, command)
  action | (request, command) => do
    let .ok reply ← (dispatch authority command).toBaseIO
      | return .error (.unavailable "managed admission outcome unobserved")
    let bytes := encodeReply request command.val reply
    unless bytes.size ≤ maxReply do
      return .error (.unavailable "oversized managed admission reply")
    return .ok bytes
  encode := id

/-- Interpret the complete canonical request against the selected
protected authority port. An IO error leaves the outcome unobserved. -/
def handle {route : Route} (authority : At route) : _root_.Grpc.UnaryHandler :=
  (handlerSpec authority).handler

/-- Register only the managed admission method on the supplied listener. -/
def register (server : _root_.Grpc.Server) {route : Route} (authority : At route) : _root_.Grpc.Server :=
  (handlerSpec authority).register server service method

private def invoke (endpoint : Endpoint) (route : Route) (command : Command) : IO (Response command) :=
  ChallengeEchoSpec.call
    { endpoint := ⟨service, method, "managed admission", maxReply, 2 * maxReply⟩
      maxRequestBytes := maxRequest
      encodeRequest := fun nonce => encodeRequest nonce route command
      validRequest := fun _ => validRequest route command
      decodeReply := fun request payload => decodeReplyFor request command payload }
    endpoint

/-- Connect to a single configured listener for this route. -/
def clientAt (endpoint : Endpoint) (route : Route) : At route where
  claim actor handle occurrence :=
    invoke endpoint route ⟨.claim, actor, handle.val, occurrence⟩
  readLaunchable actor handle occurrence :=
    invoke endpoint route ⟨.readLaunchable, actor, handle.val, occurrence⟩

/-- Select the route from each invocation when the caller receives it dynamically.
Every call sends a fresh invocation. A missing reply raises an IO error
without a retry through either managed or ordinary claims. -/
def client (endpoint : Endpoint) : ManagedAdmission where
  claimAt route actor handle occurrence := do
    if assigned : handle.dispatch.claimant = route.claimant then
      (clientAt endpoint route).claim actor ⟨handle, assigned⟩ occurrence
    else throw (IO.userError "unexpected managed admission claimant")
  readLaunchableAt route actor handle occurrence := do
    if assigned : handle.dispatch.claimant = route.claimant then
      (clientAt endpoint route).readLaunchable actor ⟨handle, assigned⟩ occurrence
    else throw (IO.userError "unexpected managed admission claimant")

end Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc
