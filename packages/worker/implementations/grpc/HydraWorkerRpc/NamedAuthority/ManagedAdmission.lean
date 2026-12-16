import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec

/-! A listener for instance-bound admission. Only the protected authority
port consumes permission. Legacy claim and historical lookup use a
different method. -/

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

/-- Interpret the complete canonical request against the selected
protected authority port. An IO error leaves the outcome unobserved. -/
def handle {route : Route} (authority : At route) (request : ByteArray) :
    IO (ByteArray × _root_.Grpc.Status) := do
  let .ok (_, command) := decodeAt route request
    | return (ByteArray.empty, .invalidArgument "invalid managed admission request")
  let .ok reply ← (dispatch authority command).toBaseIO
    | return (ByteArray.empty, .unavailable "managed admission outcome unobserved")
  let bytes := encodeReply request command.val reply
  if bytes.size ≤ maxReply then return (bytes, .ok)
  return (ByteArray.empty, .unavailable "oversized managed admission reply")

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem caught_bind {α β : Type} (action : IO α) (next : Except IO.Error α → IO β) (s : Token) :
    ((liftM action.toBaseIO : IO _) >>= next) s = match action s with
      | .ok value u => next (.ok value) u
      | .error cause u => next (.error cause) u := by
  change EST.bind (BaseIO.toEIO action.toBaseIO) next s = _
  unfold EST.bind BaseIO.toEIO EIO.toBaseIO
  cases action s <;> rfl

/-- An invalid request returns before the protected authority port runs. -/
theorem handle_invalid {route request cause} (invalid : decodeAt route request = .error cause)
    (authority : At route) :
    handle authority request = pure (ByteArray.empty, .invalidArgument "invalid managed admission request") := by
  unfold handle
  rw [invalid]

/-- A decoded invocation whose port raises an IO error emits an unobserved
reply at that exact final world. The error does not rule out a prior effect. -/
theorem handle_unobserved {route authority request nonce command cause} {s t : Token}
    (decoded : decodeAt route request = .ok (nonce, command))
    (failed : dispatch authority command s = .error cause t) :
    handle authority request s =
      .ok (ByteArray.empty, .unavailable "managed admission outcome unobserved") t := by
  unfold handle
  rw [decoded]
  dsimp only
  rw [caught_bind, failed]
  rfl

/-- A successful handler emission accounts for the exact port operation
and its answer. Losing the emitted reply does not undo that invocation. -/
theorem handle_emitted {route : Route} {authority : At route} {request response} {s t : Token}
    (served : handle authority request s = .ok (response, .ok) t) :
    ∃ (nonce : ByteArray) (command : RoutedCommand route) (result : Response command.val),
      decodeAt route request = .ok (nonce, command) ∧
      dispatch authority command s = .ok result t ∧
      response = encodeReply request command.val result := by
  unfold handle at served
  cases requestRead : decodeAt route request with
  | error => rw [requestRead] at served; cases served
  | ok invocation =>
    obtain ⟨nonce, command⟩ := invocation
    rw [requestRead] at served
    dsimp only at served
    rw [caught_bind] at served
    cases ran : dispatch authority command s with
    | error => rw [ran] at served; cases served
    | ok result u =>
      rw [ran] at served
      dsimp only at served
      split at served
      · cases served
        exact ⟨nonce, command, result, rfl, ran, rfl⟩
      · cases served

/-- Register only the managed admission method on the supplied listener. -/
def register (server : _root_.Grpc.Server) {route : Route} (authority : At route) : _root_.Grpc.Server :=
  registerUnary server service method (handle authority)

private def invoke (endpoint : Endpoint) (route : Route) (command : Command) : IO (Response command) := do
  let nonce ← IO.getRandomBytes 32
  let request := encodeRequest nonce route command
  unless (← IO.ofExcept (decodeRequest route request)) = (nonce, command) do
    throw (IO.userError "managed admission command did not round-trip")
  let budget := 2 * maxReply
  let payload ← endpoint.withConnectionBefore (← endpoint.deadline) (maxReceivedWireBytes := some budget)
      fun connection => do
    let response ← boundedUnaryResponse connection budget service method endpoint.authority request
    unaryBody "managed admission" maxReply response
  IO.ofExcept (decodeReply nonce route command payload)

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
