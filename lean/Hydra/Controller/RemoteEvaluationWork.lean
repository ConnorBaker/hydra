module

public import Hydra.Controller.EvaluationWork
public import Hydra.Completion.Reserved
public import Hydra.Denotation.GrantProposal
public import Hydra.Evaluator.Profiles

/-!
An evaluator placement carries the original attempt and journal binding into
the shared reservation history. Starting and settling the attempt are separate
operations. Reading accepted reports requires neither operation's reply.
-/

namespace Hydra.Controller.RemoteEvaluationWork

open Hydra.Completion Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader Terminal)
open Lean (FromJson Json ToJson fromJson? toJson)

/-- Immutable work to present to the assigned journal authority. -/
public structure Descriptor where
  private mk ::
  /-- The attempt registered for this logical evaluator invocation. -/
  attempt : Attempt
  /-- The configured logical journal authority, stable across reconnects. -/
  authority : String
  /-- The profile selected at registration. -/
  profile : String
  /-- The exact configured profile binding, encoded in UTF-8. -/
  profileBinding : String
  /-- The operation token recorded with the invocation. -/
  operation : ByteArray
  deriving DecidableEq

/-- Validate an original producer binding before offering it to the planner. -/
public def Descriptor.create (attempt : Attempt) (authority profile : String)
    (binding operation : ByteArray) : Except String Descriptor := do
  unless !authority.trimAscii.isEmpty && Profiles.validKey profile do
    throw "evaluation placement requires a journal authority and valid profile"
  let some profileBinding := String.fromUTF8? binding
    | throw "evaluation profile binding is not UTF-8"
  unless !profileBinding.isEmpty && Profiles.validOperation operation do
    throw "evaluation placement requires a profile binding and operation token"
  let mode ← IetsInventoryProfile.ofBinding profileBinding
  unless mode.all (·.authority == authority) do
    throw "mixed evaluation profile belongs to a different journal authority"
  return ⟨attempt, authority, profile, profileBinding, operation⟩

/-- The expected report source incorporates the exact immutable operation. -/
public def Descriptor.source (descriptor : Descriptor) : ByteArray :=
  Profiles.journalBinding descriptor.profileBinding.toUTF8 (some descriptor.operation)

private structure Encoded where
  invocation : UInt64
  attempt : UInt64
  authority : String
  profile : String
  profileBinding : String
  operation : Array Nat
  deriving FromJson, ToJson

/-- The exact string committed by the existing grant stores. -/
public def Descriptor.encode (descriptor : Descriptor) : String :=
  (toJson (⟨descriptor.attempt.invocation, descriptor.attempt.number, descriptor.authority,
    descriptor.profile, descriptor.profileBinding, descriptor.operation.data.map UInt8.toNat⟩ : Encoded)).compress

/-- Interpret one canonical retained work descriptor. -/
public def Descriptor.decode (encoded : String) : Except String Descriptor := do
  let fields : Encoded ← Json.parse encoded >>= fromJson?
  unless fields.operation.all (· < 256) do throw "invalid evaluation operation byte"
  let descriptor ← create ⟨fields.invocation, fields.attempt⟩ fields.authority fields.profile
    fields.profileBinding.toUTF8 ⟨fields.operation.map UInt8.ofNat⟩
  unless descriptor.encode == encoded do throw "noncanonical evaluation work descriptor"
  return descriptor

/-- Interpret an exact grant descriptor at the evaluator boundary. The
decoded work supplies the journal address and Start arguments. Authority
comparisons use the original descriptor in the call. -/
public abbrev DescriptorInterpreter := String → Except String Descriptor

/-- Both operations address one provisioned journal authority. An exact Start
retry for a previously bound attempt cannot start another producer. The
deployment must route every label to the same logical journal and preserve
the binding through the lifetime of any outstanding operation. -/
public structure Endpoint (StartFailure : Type) where
  /-- The stable journal authority represented by these operations. -/
  authority : String
  /-- The authenticated principal that can launch this grant. -/
  claimant : UInt64
  /-- Submit the exact attempt, profile binding, and operation token. -/
  start : Profiles.Request → ByteArray → ByteArray → IO (Except StartFailure Profiles.Admission)
  /-- Read committed reports and terminal markers at the same authority. -/
  reader : Reader ByteArray ByteArray ByteArray

/-- The exact durable call prepared by the existing placement machinery. -/
public abbrev GrantCall := Hydra.GrantProposal.Call UInt64 UInt64 String

/-- A refusal supplies no dispatch or terminal decision. -/
public inductive Error (StartFailure : Type) where
  /-- The stored descriptor cannot be interpreted as evaluator work. -/
  | invalidDescriptor (message : String)
  /-- The grant names a different journal authority or claimant. -/
  | wrongEndpoint
  /-- This authority supplies no matching granted receipt. -/
  | unconfirmedGrant
  /-- The exact receipt is historical and does not currently dispatch this work. -/
  | notDispatched
  /-- No successful Start reply was observed. The attempt can already be bound. -/
  | start (cause : StartFailure)
  /-- The journal supplied no usable observation for the exact attempt. -/
  | journal (cause : Remote.Error)

private def checkGrant (interpret : DescriptorInterpreter) (store : ReservedStore UInt64 UInt64 String)
    (endpoint : Endpoint StartFailure) (call : GrantCall) :
    IO (Except (Error StartFailure) (Descriptor × Authorized.Assignment)) := do
  let descriptor ← match interpret call.request.descriptor with
    | .ok decoded => pure decoded
    | .error message => return .error (.invalidDescriptor message)
  unless descriptor.authority == endpoint.authority && call.request.claimant == endpoint.claimant do
    return .error .wrongEndpoint
  match ← store.lookupGrantReceipt call.key call.operation call.request with
  | some (.recorded (.granted assignment)) => return .ok (descriptor, assignment)
  | _ => return .error .unconfirmedGrant

/-- Present Start only after observing the original grant and its pending held
dispatch. The assignment can change after this read. A superseded dispatch
keeps its original hold until separately settled, and exact journal replay
prevents a delayed Start from launching after that attempt has sealed. A
lost reply supplies no outcome and releases no capacity. -/
public def beginUsing (interpret : DescriptorInterpreter)
    (store : ReservedStore UInt64 UInt64 String) (endpoint : Endpoint StartFailure)
    (call : GrantCall) : IO (Except (Error StartFailure) Profiles.Admission) := do
  let (descriptor, assignment) ← match ← checkGrant interpret store endpoint call with
    | .ok checked => pure checked
    | .error error => return .error error
  let some dispatch ← store.dispatch call.key | return .error .notDispatched
  unless dispatch.operation == call.operation && dispatch.claimant == endpoint.claimant &&
      dispatch.assignment == assignment && dispatch.descriptor == call.request.descriptor do
    return .error .notDispatched
  return (← endpoint.start ⟨descriptor.attempt, descriptor.profile⟩
    descriptor.profileBinding.toUTF8 descriptor.operation).mapError Error.start

/-- Start work whose grant carries the ordinary evaluator descriptor. -/
public def begin (store : ReservedStore UInt64 UInt64 String) (endpoint : Endpoint StartFailure)
    (call : GrantCall) : IO (Except (Error StartFailure) Profiles.Admission) :=
  beginUsing Descriptor.decode store endpoint call

/-- Evidence presented to the trusted execution boundary. The journal's
terminal marker accounts for its producer report sequence. The boundary
must still establish that the exact grant can do no later physical work. -/
public structure Seal where
  /-- The original call authorizing physical work. -/
  call : GrantCall
  /-- The exact assignment bound by the grant receipt. -/
  assignment : Authorized.Assignment
  /-- The original evaluator attempt and profile. -/
  descriptor : Descriptor
  /-- The producer's recorded terminal observation. -/
  terminal : Terminal IetsJournal.TerminalOutcome
  /-- The exact local execution joined under its trusted manager. -/
  joined : Option IetsJournal.ExecutionJoin := none

/-- The outcome of one attempt to observe and settle the original grant. -/
public inductive Settlement where
  /-- No terminal observation was obtained. -/
  | open
  /-- The marker was verified, but whole-attempt quiescence remains unknown. -/
  | awaitingQuiescence (evidence : Seal)
  /-- An exact decision was proposed and the original hold was settled or already free. -/
  | settled (evidence : Seal) (decision : Authorized.ResolveResult) (released : Bool)

/-- Observe the exact attributed seal and request independent whole-attempt
evidence. A genuine absence of evidence, malformed reply, or I/O error
before release cannot release capacity. Resolution uses the original claim
and assignment. Even when a newer assignment owns the logical decision, the
quiescent attempt can settle its own hold. The outcome policy treats a verified
preparation refusal or unsuccessful exit as failure of the designated attempt.
Discovery, coverage and realization each use their own observations. -/
public def settleUsing (interpret : DescriptorInterpreter)
    (store : ReservedStore UInt64 UInt64 String) (endpoint : Endpoint StartFailure)
    (call : GrantCall) (quiescent : Seal → IO Bool) : IO (Except (Error StartFailure) Settlement) := do
  let (descriptor, assignment) ← match ← checkGrant interpret store endpoint call with
    | .ok checked => pure checked
    | .error error => return .error error
  let mode ← match IetsInventoryProfile.ofBinding descriptor.profileBinding with
    | .ok mode => pure mode
    | .error cause => return .error (.invalidDescriptor cause)
  let original := (⟨descriptor.attempt, descriptor.source⟩ : EvaluationWork.Descriptor ByteArray)
  let observed ← match mode with
    | none => EvaluationWork.observe (IetsJournal.executionReader endpoint.reader) original
    | some mode =>
      EvaluationWork.observe (mode.executionReader descriptor.attempt descriptor.source endpoint.reader) original
  match observed with
  | .error .unknownAttempt | .ok .pending => return .ok .open
  | .error error => return .error (.journal error)
  | .ok (.sealed observed) =>
    let terminal := observed.terminal
    let evidence : Seal := ⟨call, assignment, descriptor,
      ⟨terminal.reportCount, terminal.outcome.outcome⟩, terminal.outcome.joined⟩
    unless ← quiescent evidence do return .ok (.awaitingQuiescence evidence)
    let outcome : Outcome := match evidence.terminal.outcome with
      | .completed => .succeeded
      | .commandFailed .. | .prelaunchRejected .. => .failed
    let decision ← store.resolve call.key call.request.claimant assignment outcome
    return .ok (.settled evidence decision (← store.release call.key assignment))

/-- Recover terminal evidence and settle work whose grant carries the
ordinary evaluator descriptor. -/
public def settle (store : ReservedStore UInt64 UInt64 String) (endpoint : Endpoint StartFailure)
    (call : GrantCall) (quiescent : Seal → IO Bool) : IO (Except (Error StartFailure) Settlement) :=
  settleUsing Descriptor.decode store endpoint call quiescent

end Hydra.Controller.RemoteEvaluationWork
