module

public import Hydra.Controller.EvaluationWork
public import Hydra.Completion.Reserved
public import Hydra.Denotation.GrantProposal
public import Hydra.Evaluator.Prelaunch
public import Hydra.Evaluator.JournalAuthority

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
  /-- This grant requires an authority-qualified endpoint even after restart. -/
  requiresAuthority : Bool
  deriving DecidableEq

/-- Validate an original producer binding before offering it to the planner. -/
public def Descriptor.create (attempt : Attempt) (authority profile : String)
    (binding operation : ByteArray) (requiresAuthority := false) : Except String Descriptor := do
  unless !authority.trimAscii.isEmpty && Profiles.validKey profile do
    throw "evaluation placement requires a journal authority and valid profile"
  let requiresAuthority := requiresAuthority || authority.startsWith JournalAuthority.marker
  if requiresAuthority && !JournalAuthority.valid authority then
    throw "protected evaluation requires a provisioned journal authority"
  let some profileBinding := String.fromUTF8? binding
    | throw "evaluation profile binding is not UTF-8"
  unless !profileBinding.isEmpty && Profiles.validOperation operation do
    throw "evaluation placement requires a profile binding and operation token"
  let mode ← IetsInventoryProfile.ofBinding profileBinding
  unless mode.all (·.authority == authority) do
    throw "mixed evaluation profile belongs to a different journal authority"
  return ⟨attempt, authority, profile, profileBinding, operation, requiresAuthority⟩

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
  let fields := toJson (⟨descriptor.attempt.invocation, descriptor.attempt.number, descriptor.authority,
    descriptor.profile, descriptor.profileBinding, descriptor.operation.data.map UInt8.toNat⟩ : Encoded)
  -- Preserve the original bytes for ordinary grants. Older canonical
  -- decoders reject the extra field on any protected attempt.
  if descriptor.requiresAuthority then (fields.setObjVal! "requiresAuthority" (toJson true)).compress
  else fields.compress

/-- Interpret one canonical retained work descriptor. -/
public def Descriptor.decode (encoded : String) : Except String Descriptor := do
  let json ← Json.parse encoded
  let fields : Encoded ← fromJson? json
  let requiresAuthority := (json.getObjValAs? Bool "requiresAuthority").toOption.getD false
  unless fields.operation.all (· < 256) do throw "invalid evaluation operation byte"
  let descriptor ← create ⟨fields.invocation, fields.attempt⟩ fields.authority fields.profile
    fields.profileBinding.toUTF8 ⟨fields.operation.map UInt8.ofNat⟩ requiresAuthority
  unless descriptor.encode == encoded do throw "noncanonical evaluation work descriptor"
  return descriptor

/-- Interpret an exact grant descriptor at the evaluator boundary. The
decoded work supplies the journal address and Start arguments. Authority
comparisons use the original descriptor in the call. -/
public abbrev DescriptorInterpreter := String → Except String Descriptor

/-- An ordinary route carries no proof of a protected journal identity. -/
public structure Legacy (StartFailure : Type) where
  /-- A configured ordinary journal label. -/
  authority : String
  /-- The claimant admitted to this evaluator. -/
  claimant : UInt64
  /-- Start one attributed attempt. -/
  start : Profiles.Request → ByteArray → ByteArray → IO (Except StartFailure Profiles.Admission)
  /-- Observe ordinary report pages. -/
  reader : Reader ByteArray ByteArray ByteArray

/-- A protected adapter validates one identity for every Start, read and
prelaunch receipt. The indices exclude results from a different journal.
The adapter must also correlate each receipt with the exact request. -/
public structure Protected (StartFailure : Type) (id : JournalAuthority.Id) where
  /-- The claimant admitted to this evaluator. -/
  claimant : UInt64
  /-- Start after checking the designated identity at the serving evaluator. -/
  start : Profiles.Request → ByteArray → ByteArray →
    IO (Except StartFailure (JournalAuthority.Receipt id Profiles.Admission))
  /-- Every page comes from this same protected authority. -/
  reader : JournalAuthority.Reader id
  /-- Atomically arbitrate an unused attempt against Start. -/
  prelaunch : Prelaunch.Request → IO (Except StartFailure (JournalAuthority.Receipt id Journal.PrelaunchResult))

/-- Routes selected from configuration. Protected routes retain the identity
witness across selection. There is no conversion to a legacy route. -/
public inductive Endpoint (StartFailure : Type) where
  /-- A plain route cannot serve a protected descriptor. -/
  | legacy (route : Legacy StartFailure)
  /-- All effects are bound to the same validated authority. -/
  | bound {authority : JournalAuthority.Id} (route : Protected StartFailure authority)

/-- The label for comparing against the retained work. -/
public def Endpoint.authority : Endpoint e → String
  | .legacy route => route.authority
  | .bound (authority := id) _ => id.val

/-- The configured claimant for this route. -/
public def Endpoint.claimant : Endpoint e → UInt64
  | .legacy route => route.claimant
  | .bound route => route.claimant

/-- Use the selected adapter's own reader for report consumption. -/
public def Endpoint.reader : Endpoint e → Reader ByteArray ByteArray ByteArray
  | .legacy route => route.reader
  | .bound route => route.reader.reader

/-- Submit through the selected adapter and observe admission. -/
public def Endpoint.start (endpoint : Endpoint e) (request : Profiles.Request) (binding token : ByteArray) :
    IO (Except e Profiles.Admission) := do
  match endpoint with
  | .legacy route => route.start request binding token
  | .bound route => return (← route.start request binding token).map JournalAuthority.Receipt.value

/-- Observe a protected prelaunch receipt through its original adapter. -/
public def Endpoint.prelaunch : Endpoint e → Option (Prelaunch.Request → IO (Except e Journal.PrelaunchResult))
  | .legacy _ => none
  | .bound route => some fun request => do
    return (← route.prelaunch request).map JournalAuthority.Receipt.value

/-- Route evidence after the descriptor's authority check. A legacy route
requires a plain descriptor outside the protected namespace. -/
public inductive Checked (e : Type) (work : Descriptor) where
  /-- Plain work on its configured non-reserved route. -/
  | legacy (route : Legacy e) (matchesLabel : work.authority = route.authority)
      (plain : work.requiresAuthority = false) (ordinary : work.authority.startsWith JournalAuthority.marker = false)
  /-- The retained work names the very identity used by all three operations. -/
  | bound {id : JournalAuthority.Id} (route : Protected e id) (exact : work.authority = id.val)

/-- A protected descriptor can only select operations indexed by its
own provisioned journal. This excludes a legacy branch independently
of whether the reservation still authorizes a launch. -/
public theorem Checked.bound_of_protected {work : Descriptor} (checked : Checked e work)
    (required : work.requiresAuthority = true ∨ work.authority.startsWith JournalAuthority.marker = true) :
    ∃ (id : JournalAuthority.Id) (route : Protected e id) (same : work.authority = id.val),
      checked = .bound route same := by
  cases checked with
  | legacy _ _ plain ordinary => simp [plain, ordinary] at required
  | bound route same => exact ⟨_, route, same, rfl⟩

private def Endpoint.check (endpoint : Endpoint e) (work : Descriptor) : Option (Checked e work) := do
  match endpoint with
  | .legacy route =>
    if h : work.authority = route.authority ∧ work.requiresAuthority = false ∧
        work.authority.startsWith JournalAuthority.marker = false then
      return .legacy route h.1 h.2.1 h.2.2
    else none
  | .bound (authority := id) route =>
    if h : work.authority = id.val then return .bound route h
    else none

private def Checked.reader {work : Descriptor} : Checked e work → Reader ByteArray ByteArray ByteArray
  | .legacy route .. => route.reader
  | .bound route _ => route.reader.reader

-- Derive all Start arguments from the very descriptor checked against
-- the selected route. The bound branch receives an indexed reply.
private def Checked.start {work : Descriptor} (checked : Checked e work) :
    IO (Except e Profiles.Admission) := do
  let request : Profiles.Request := ⟨work.attempt, work.profile⟩
  match checked with
  | .legacy route .. => route.start request work.profileBinding.toUTF8 work.operation
  | .bound route _ =>
    let result ← route.start request work.profileBinding.toUTF8 work.operation
    return result.map JournalAuthority.Receipt.value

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
  /-- No correlated answer was obtained from the journal fence. -/
  | prelaunch (cause : StartFailure)
  /-- The journal attempt is shared with a successor or bound to another source. -/
  | sharedAttempt
  /-- A positive fence receipt lacked the matching durable marker. -/
  | unconfirmedSeal

/-- Confirm the immutable evaluator work and original winning receipt from
the supplied authority. Its assignment may have become historical. -/
private def checkedUsing (interpret : DescriptorInterpreter) (store : ReservedStore UInt64 UInt64 String)
    (endpoint : Endpoint StartFailure) (call : GrantCall) :
    IO (Except (Error StartFailure) ((work : Descriptor) × Checked StartFailure work × Authorized.Assignment)) := do
  let descriptor ← match interpret call.request.descriptor with
    | .ok decoded => pure decoded
    | .error message => return .error (.invalidDescriptor message)
  let some checked := endpoint.check descriptor | return .error .wrongEndpoint
  unless call.request.claimant == endpoint.claimant do return .error .wrongEndpoint
  match ← store.lookupGrantReceipt call.key call.operation call.request with
  | some (.recorded (.granted assignment)) => return .ok ⟨descriptor, checked, assignment⟩
  | _ => return .error .unconfirmedGrant

/-- Confirm the original assignment while keeping the indexed route internal. -/
private def confirmUsing (interpret : DescriptorInterpreter) (store : ReservedStore UInt64 UInt64 String)
    (endpoint : Endpoint StartFailure) (call : GrantCall) :
    IO (Except (Error StartFailure) (Descriptor × Authorized.Assignment)) := do
  return (← checkedUsing interpret store endpoint call).map fun ⟨work, _, assignment⟩ => (work, assignment)

/-- Present Start only after observing the original grant and its pending held
dispatch. The assignment can change after this read. A superseded dispatch
keeps its original hold until separately settled, and exact journal replay
prevents a delayed Start from launching after that attempt has sealed. A
lost reply supplies no outcome and releases no capacity. -/
private def beginUsing (interpret : DescriptorInterpreter)
    (store : ReservedStore UInt64 UInt64 String) (endpoint : Endpoint StartFailure)
    (call : GrantCall) : IO (Except (Error StartFailure) Profiles.Admission) := do
  let ⟨_, checked, assignment⟩ ← match ← checkedUsing interpret store endpoint call with
    | .ok checked => pure checked
    | .error error => return .error error
  let some dispatch ← store.dispatch call.key | return .error .notDispatched
  unless dispatch.operation == call.operation && dispatch.claimant == endpoint.claimant &&
      dispatch.assignment == assignment && dispatch.descriptor == call.request.descriptor do
    return .error .notDispatched
  return (← checked.start).mapError Error.start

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

/-- Read one attributed marker after confirming the exact receipt.
An unknown attempt is different from an existing open producer. Neither
observation establishes quiescence. -/
private def observeSeal {descriptor : Descriptor} (checked : Checked StartFailure descriptor) (call : GrantCall)
    (assignment : Authorized.Assignment) :
    IO (Except (Error StartFailure) (Option Seal)) := do
  let mode ← match IetsInventoryProfile.ofBinding descriptor.profileBinding with
    | .ok mode => pure mode
    | .error cause => return .error (.invalidDescriptor cause)
  let original := (⟨descriptor.attempt, descriptor.source⟩ : EvaluationWork.Descriptor ByteArray)
  let observed ← match mode with
    | none => EvaluationWork.observe (IetsJournal.executionReader checked.reader) original
    | some mode =>
      EvaluationWork.observe (mode.executionReader descriptor.attempt descriptor.source checked.reader) original
  match observed with
  | .error error => return .error (.journal error)
  | .ok .pending => return .ok none
  | .ok (.sealed observed) =>
    let terminal := observed.terminal
    return .ok (some ⟨call, assignment, descriptor,
      ⟨terminal.reportCount, terminal.outcome.outcome⟩, terminal.outcome.joined⟩)

/-- Advance a confirmed seal under the caller's physical evidence policy.
Only the original claimant and assignment can propose its outcome. -/
private def settleSeal (store : ReservedStore) (evidence : Seal)
    (quiescent : Seal → IO Bool) : IO Settlement := do
  unless ← quiescent evidence do return .awaitingQuiescence evidence
  let outcome : Outcome := match evidence.terminal.outcome with
    | .completed => .succeeded
    | .commandFailed .. | .prelaunchRejected .. => .failed
  let call := evidence.call
  let decision ← store.resolve call.key call.request.claimant evidence.assignment outcome
  return .settled evidence decision (← store.release call.key evidence.assignment)

/-- Observe the exact attributed seal and request independent whole-attempt
evidence. A genuine absence of evidence, malformed reply, or I/O error
before release cannot release capacity. Resolution uses the original claim
and assignment. Even when a newer assignment owns the logical decision, the
quiescent attempt can settle its own hold. The outcome policy treats a verified
preparation refusal or unsuccessful exit as failure of the designated attempt.
Discovery, coverage and realization each use their own observations. -/
private def settleUsing (interpret : DescriptorInterpreter)
    (store : ReservedStore UInt64 UInt64 String) (endpoint : Endpoint StartFailure)
    (call : GrantCall) (quiescent : Seal → IO Bool) : IO (Except (Error StartFailure) Settlement) := do
  let ⟨_, checked, assignment⟩ ← match ← checkedUsing interpret store endpoint call with
    | .ok checked => pure checked
    | .error error => return .error error
  match ← observeSeal checked call assignment with
  | .error (.journal .unknownAttempt) | .ok none => return .ok .open
  | .error error => return .error error
  | .ok (some evidence) => return .ok (← settleSeal store evidence quiescent)

/-- Recover terminal evidence and settle work whose grant carries the
ordinary evaluator descriptor. -/
public def settle (store : ReservedStore UInt64 UInt64 String) (endpoint : Endpoint StartFailure)
    (call : GrantCall) (quiescent : Seal → IO Bool) : IO (Except (Error StartFailure) Settlement) :=
  settleUsing Descriptor.decode store endpoint call quiescent

end Hydra.Controller.RemoteEvaluationWork
