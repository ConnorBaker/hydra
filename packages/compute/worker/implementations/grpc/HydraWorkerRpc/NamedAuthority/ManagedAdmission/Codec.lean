module

public import HydraWorker.NamedAuthority.ManagedAdmission
public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated

/-! The RPC adapter keeps managed claims apart from launchable reads.
A fresh invocation binds the configured route and exact admission tuple. -/

public section

namespace Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc

open Hydra.Agent.Control (DispatchHandle)

open Hydra.Agent.Recovery (Claim ExecutionIdentity)

open hydra_authority_v1 (ManagedAdmissionRequest ManagedAdmissionReply)

/-- Operation kind for managed admission calls. -/
inductive Operation where
  /-- Claim execution permission for an instance-bound dispatch. -/
  | claim
  /-- Read whether a launchable claim already exists for the dispatch. -/
  | readLaunchable
  deriving DecidableEq

/-- Typed request command for managed admission. -/
structure Command where
  /-- Admission operation to perform. -/
  operation : Operation
  /-- Worker instance identity bound to the claim. -/
  worker : WorkerInstance
  /-- Exact held dispatch handle. -/
  handle : DispatchHandle
  /-- Execution boundary and occurrence identity. -/
  occurrence : ExecutionIdentity
  deriving DecidableEq

/-- The decoder checks the route and exposes the command's claimant match. -/
structure RoutedCommand (route : Route) where
  /-- Decoded admission command. -/
  val : Command
  /-- Proof that the dispatch claimant matches the configured route claimant. -/
  assigned : val.handle.dispatch.claimant = route.claimant

/-- A claim carries a comparison receipt. A positive read carries the
exact occurrence, indexed by the submitted command. -/
@[expose] def Response (command : Command) : Type :=
  match command.operation with
  | .claim => Claim
  | .readLaunchable => Option { observed : ExecutionIdentity // observed = command.occurrence }

def maxRequest := 131072

def maxReply := 262144

private def identityPart (value : String) : Except String String :=
  Hydra.Agent.Grpc.nonEmptyBounded Hydra.Agent.Grpc.maxIdentityBytes "managed admission identity" value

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

def parseReply (wire : ManagedAdmissionReply) : (command : Command) → Except String (Response command)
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

private def validIdentity (value : String) : Bool :=
  !value.isEmpty && value.utf8ByteSize ≤ Hydra.Agent.Grpc.maxIdentityBytes

/-- Pure domain check guaranteeing `decodeRequest route (encodeRequest nonce route command) = .ok (nonce, command)`
whenever `nonce.size = 32` and the encoded request fits in `maxRequest`. -/
def validRequest (route : Route) (command : Command) : Bool :=
  ReservationScope.valid route.history && ReservationScope.valid route.scope &&
    command.handle.dispatch.claimant == route.claimant &&
    Hydra.Agent.Grpc.validHandle command.handle &&
    validIdentity command.occurrence.boundary && validIdentity command.occurrence.occurrence

/-- Validate a reply against the caller's exact encoded request bytes and
command without re-decoding or re-encoding the request. -/
def decodeReplyFor (request : ByteArray) (command : Command)
    (bytes : ByteArray) : Except String (Response command) :=
  if bytes.size ≤ maxReply then
    match (ManagedAdmissionReply.decode bytes).bind (parseReply · command) with
    | .ok result =>
      if bytes = encodeReply request command result then .ok result
      else .error "managed admission reply did not match invocation"
    | .error cause => .error cause
  else .error "invalid managed admission request or oversized reply"

def decodeReply (nonce : ByteArray) (route : Route) (command : Command)
    (bytes : ByteArray) : Except String (Response command) :=
  let request := encodeRequest nonce route command
  if nonce.size = 32 ∧ validRequest route command = true ∧ request.size ≤ maxRequest then
    decodeReplyFor request command bytes
  else .error "invalid managed admission request or oversized reply"

end Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc
