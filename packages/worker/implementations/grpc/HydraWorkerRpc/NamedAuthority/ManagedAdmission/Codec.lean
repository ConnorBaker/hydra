import HydraWorker.NamedAuthority.ManagedAdmission
import HydraWorkerRpc.Grpc
import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated
import HydraTransport.Grpc.Reply

/-! The RPC adapter keeps managed claims apart from launchable reads.
A fresh invocation binds the configured route and exact admission tuple. -/

namespace Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (Claim ExecutionIdentity)
open hydra_authority_v1 (ManagedAdmissionRequest ManagedAdmissionReply)

inductive Operation where
  | claim
  | readLaunchable
  deriving DecidableEq

structure Command where
  operation : Operation
  worker : WorkerInstance
  handle : DispatchHandle
  occurrence : ExecutionIdentity
  deriving DecidableEq

/-- The decoder checks the route and exposes the command's claimant match. -/
structure RoutedCommand (route : Route) where
  val : Command
  assigned : val.handle.dispatch.claimant = route.claimant

/-- A claim carries a comparison receipt. A positive read carries the
exact occurrence, indexed by the submitted command. -/
def Response (command : Command) : Type :=
  match command.operation with
  | .claim => Claim
  | .readLaunchable => Option { observed : ExecutionIdentity // observed = command.occurrence }

def maxRequest := 131072
def maxReply := 262144

private def identityPart (value : String) : Except String String := do
  unless !value.isEmpty && value.utf8ByteSize ≤ 4096 do
    throw "invalid managed admission identity"
  return value

def encodeRequest (nonce : ByteArray) (route : Route) (command : Command) : ByteArray :=
  ManagedAdmissionRequest.encode {
    invocation := nonce
    history := route.history
    scope := route.scope
    claimant := toString route.claimant
    kind := match command.operation with | .claim => 1 | .readLaunchable => 2
    dispatch := Hydra.Agent.Grpc.encodeHandle command.handle
    worker_instance := command.worker.text
    boundary := command.occurrence.boundary
    occurrence := command.occurrence.occurrence
  }

private def parseCommand (bytes : ByteArray) : Except String (ByteArray × Command) := do
  let wire ← ManagedAdmissionRequest.decode bytes
  let operation ← match wire.kind with
    | 1 => pure Operation.claim
    | 2 => pure Operation.readLaunchable
    | _ => throw "unknown managed admission operation"
  let worker ← WorkerInstance.parse wire.worker_instance
  let handle ← Hydra.Agent.Grpc.decodeHandle wire.dispatch
  let occurrence : ExecutionIdentity := ⟨← identityPart wire.boundary, ← identityPart wire.occurrence⟩
  return (wire.invocation, ⟨operation, worker, handle, occurrence⟩)

def decodeAt (route : Route) (bytes : ByteArray) : Except String (ByteArray × RoutedCommand route) :=
  if bytes.size ≤ maxRequest && ReservationScope.valid route.history && ReservationScope.valid route.scope then
    match parseCommand bytes with
    | .error cause => .error cause
    | .ok (nonce, command) =>
      if assigned : command.handle.dispatch.claimant = route.claimant then
        if nonce.size = 32 ∧ bytes = encodeRequest nonce route command then
          .ok (nonce, ⟨command, assigned⟩)
        else .error "noncanonical managed admission request"
      else .error "unexpected managed admission claimant"
  else .error "invalid managed admission request or route"

/-- A decoded command carries the claimant match and the original request
encodes this exact route, invocation and command. -/
theorem decodeAt_exact {route bytes nonce command}
    (decoded : decodeAt route bytes = .ok (nonce, command)) :
    nonce.size = 32 ∧ bytes = encodeRequest nonce route command.val := by
  unfold decodeAt at decoded
  split at decoded <;> try contradiction
  split at decoded <;> try contradiction
  split at decoded <;> try contradiction
  split at decoded <;> try contradiction
  cases decoded
  assumption

def decodeRequest (route : Route) (bytes : ByteArray) : Except String (ByteArray × Command) :=
  (decodeAt route bytes).map fun (nonce, command) => (nonce, command.val)

def encodeReply (request : ByteArray) : (command : Command) → Response command → ByteArray
  | ⟨.claim, _, _, _⟩, receipt =>
    ManagedAdmissionReply.encode { echo := request, outcome := match receipt with
      | .acquired => 1
      | .alreadyClaimed => 2
      | .refused => 3 }
  | ⟨.readLaunchable, _, _, _⟩, none =>
    ManagedAdmissionReply.encode { echo := request, outcome := 4 }
  | ⟨.readLaunchable, _, _, _⟩, some entry =>
    ManagedAdmissionReply.encode {
      echo := request, outcome := 5
      boundary := entry.val.boundary, occurrence := entry.val.occurrence
    }

private def parseReply (wire : ManagedAdmissionReply) : (command : Command) → Except String (Response command)
  | ⟨.claim, _, _, _⟩ =>
    match wire.outcome with
    | 1 => .ok .acquired
    | 2 => .ok .alreadyClaimed
    | 3 => .ok .refused
    | _ => .error "expected a managed claim receipt"
  | ⟨.readLaunchable, _, _, expected⟩ => do
    match wire.outcome with
    | 4 => return none
    | 5 =>
      let observed : ExecutionIdentity := ⟨← identityPart wire.boundary, ← identityPart wire.occurrence⟩
      if same : observed = expected then return some ⟨observed, same⟩
      throw "managed launchable reply changed occurrence"
    | _ => throw "expected a managed launchable read"

def decodeReply (nonce : ByteArray) (route : Route) (command : Command)
    (bytes : ByteArray) : Except String (Response command) :=
  let request := encodeRequest nonce route command
  if decodeRequest route request = .ok (nonce, command) ∧ bytes.size ≤ maxReply then
    match (ManagedAdmissionReply.decode bytes).bind (parseReply · command) with
    | .ok result =>
      if bytes = encodeReply request command result then .ok result
      else .error "managed admission reply did not match invocation"
    | .error cause => .error cause
  else .error "invalid managed admission request or oversized reply"

open Hydra.Protocol.AuthorityCall

/-- A decoded reply ends both projected roles at the exact invocation
and supplies the answer indexed by the original command. -/
theorem decodeReply_answered {nonce route command bytes} {result : Response command}
    (decoded : decodeReply nonce route command bytes = .ok result) (old : Value ByteArray ByteArray) :
    Answered (fun request reply => decodeRequest route request = .ok (nonce, command) ∧
      reply = encodeReply request command result)
      (encodeRequest nonce route command) old [bytes] bytes := by
  unfold decodeReply at decoded
  dsimp only at decoded
  by_cases checked : decodeRequest route (encodeRequest nonce route command) = .ok (nonce, command) ∧
      bytes.size ≤ maxReply
  · rw [ite_eq_left checked] at decoded
    cases parsed : (ManagedAdmissionReply.decode bytes).bind (parseReply · command) with
    | error => rw [parsed] at decoded; cases decoded
    | ok observed =>
      rw [parsed] at decoded
      dsimp only at decoded
      by_cases canonical : bytes = encodeReply (encodeRequest nonce route command) command observed
      · rw [ite_eq_left canonical] at decoded
        cases decoded
        exact answered_iff.mpr ⟨rfl, checked.1, canonical⟩
      · rw [ite_eq_right canonical] at decoded; cases decoded
  · rw [ite_eq_right checked] at decoded; cases decoded

end Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc
