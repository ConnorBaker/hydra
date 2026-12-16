module

public import HydraRegistry.EvaluationWork
public import HydraCompletionApi.Reserved
public import HydraAdmission.RemoteEvaluationWork.Descriptor
public import HydraEvaluationApi.Prelaunch
public import HydraEvaluationApi.ExecutionEvidence

/-!
An evaluator placement carries the original attempt and journal binding into
the shared reservation history. Starting and settling the attempt are separate
operations. Reading accepted reports requires neither operation's reply.
-/

namespace Hydra.Controller.RemoteEvaluationWork

open Hydra.Completion Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader Terminal)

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
public structure SealOf (Result Join : Type) where
  /-- The original call authorizing physical work. -/
  call : GrantCall
  /-- The exact assignment bound by the grant receipt. -/
  assignment : Authorized.Assignment
  /-- The original evaluator attempt and profile. -/
  descriptor : Descriptor
  /-- The producer's recorded terminal observation. -/
  terminal : Terminal Result
  /-- Optional evidence of a provider joining the entire execution. -/
  joined : Option Join := none

/-- The outcome of one attempt to observe and settle the original grant. -/
public inductive SettlementOf (Result Join : Type) where
  /-- No terminal observation was obtained. -/
  | open
  /-- The marker was verified, but whole-attempt quiescence remains unknown. -/
  | awaitingQuiescence (evidence : SealOf Result Join)
  /-- The accepted policy abstains before either completion or release. -/
  | withheldDecision (evidence : SealOf Result Join)
  /-- An exact decision was proposed and the original hold was settled or already free. -/
  | settled (evidence : SealOf Result Join) (decision : Authorized.ResolveResult) (released : Bool)

/-- Interpret only the payloads of the exact journal selected for this grant.
The trusted adapter must validate its own marker and execution evidence.
It cannot change the page's origin, attribution, or ordinal bounds. -/
public structure TerminalAdapter (Recorded Result Join : Type) where
  /-- The retained profile chooses the physical report decoder. -/
  decoder : Descriptor → Except String ((Event : Type) × Remote.PayloadDecoder ByteArray Event Recorded)
  /-- Distinguish producer outcome from optional whole-execution evidence. -/
  split : Recorded → Result × Option Join
  /-- Propose a decision only after independent quiescence confirmation. -/
  proposal : Result → Outcome

/-- The existing journal's typed execution evidence. -/
public abbrev Seal := SealOf IetsJournal.TerminalOutcome IetsJournal.ExecutionJoin

/-- The result of settling an existing evaluator journal. -/
public abbrev Settlement := SettlementOf IetsJournal.TerminalOutcome IetsJournal.ExecutionJoin

private def executionAdapter (decode : ExecutionDecoder) :
    TerminalAdapter IetsJournal.ObservedTerminal IetsJournal.TerminalOutcome
    IetsJournal.ExecutionJoin where
  decoder := fun d => decode d.profileBinding d.attempt d.source
  split := fun marker => (marker.outcome, marker.joined)
  proposal := fun
    | .completed => .succeeded
    | .commandFailed .. | .prelaunchRejected .. => .failed

/-- Read one attributed marker after confirming the exact receipt.
An unknown attempt is different from an existing open producer. Neither
observation establishes quiescence. -/
private def observeWith [DecidableEq Recorded] (adapter : TerminalAdapter Recorded Result Join)
    {descriptor : Descriptor} (checked : Checked StartFailure descriptor) (call : GrantCall)
    (assignment : Authorized.Assignment) :
    IO (Except (Error StartFailure) (Option (SealOf Result Join))) := do
  match adapter.decoder descriptor with
  | .error cause => return .error (.invalidDescriptor cause)
  | .ok ⟨_, decoder⟩ =>
    let original := (⟨descriptor.attempt, descriptor.source⟩ : EvaluationWork.Descriptor ByteArray)
    match ← EvaluationWork.observe (decoder.reader checked.reader) original with
    | .error error => return .error (.journal error)
    | .ok .pending => return .ok none
    | .ok (.sealed observed) =>
      let terminal := observed.terminal
      let (result, joined) := adapter.split terminal.outcome
      return .ok (some ⟨call, assignment, descriptor, ⟨terminal.reportCount, result⟩, joined⟩)

/-- Probe the attributed journal of an already checked route. Only an
existing open attempt returns `ok none`. An unknown attempt is a journal error.
This read supplies journal evidence only. The caller must independently
confirm the grant receipt and assignment before using that evidence. -/
public def observeSeal (decode : ExecutionDecoder) {descriptor : Descriptor}
    (checked : Checked StartFailure descriptor) (call : GrantCall)
    (assignment : Authorized.Assignment) : IO (Except (Error StartFailure) (Option Seal)) :=
  observeWith (executionAdapter decode) checked call assignment

/-- Advance a confirmed seal under the caller's physical evidence policy.
Only the original claimant and assignment can propose its outcome. -/
private def settleSeal (proposal : Result → Outcome) (store : ReservedStore) (evidence : SealOf Result Join)
    (quiescent : SealOf Result Join → IO Bool) : IO (SettlementOf Result Join) := do
  unless ← quiescent evidence do return .awaitingQuiescence evidence
  let outcome := proposal evidence.terminal.outcome
  let call := evidence.call
  let decision ← store.resolve call.key call.request.claimant evidence.assignment outcome
  return .settled evidence decision (← store.release call.key evidence.assignment)

/-- Observe the exact attributed seal and request independent whole-attempt
evidence. A genuine absence of evidence, malformed reply, or I/O error
before release cannot release capacity. Resolution uses the original claim
and assignment. Even when a newer assignment owns the logical decision, the
quiescent attempt can settle its own hold. Discovery, coverage and
realization each use their own observations. -/
private def settleUsing [DecidableEq Recorded] (adapter : TerminalAdapter Recorded Result Join)
    (interpret : DescriptorInterpreter)
    (store : ReservedStore UInt64 UInt64 String) (endpoint : Endpoint StartFailure)
    (call : GrantCall) (quiescent : SealOf Result Join → IO Bool) :
    IO (Except (Error StartFailure) (SettlementOf Result Join)) := do
  let ⟨_, checked, assignment⟩ ← match ← checkedUsing interpret store endpoint call with
    | .ok checked => pure checked
    | .error error => return .error error
  match ← observeWith adapter checked call assignment with
  | .error (.journal .unknownAttempt) | .ok none => return .ok .open
  | .error error => return .error error
  | .ok (some evidence) => return .ok (← settleSeal adapter.proposal store evidence quiescent)

/-- Settle ordinary grants using the configured producer's payload interpretation
and physical evidence policy. The grant and journal identity checks are shared. -/
public def settleWith [DecidableEq Recorded] (adapter : TerminalAdapter Recorded Result Join)
    (store : ReservedStore UInt64 UInt64 String) (endpoint : Endpoint StartFailure)
    (call : GrantCall) (quiescent : SealOf Result Join → IO Bool) :
    IO (Except (Error StartFailure) (SettlementOf Result Join)) :=
  settleUsing adapter Descriptor.decode store endpoint call quiescent

/-- Recover terminal evidence and settle work whose grant carries the
ordinary evaluator descriptor. -/
public def settle (decode : ExecutionDecoder) (store : ReservedStore UInt64 UInt64 String)
    (endpoint : Endpoint StartFailure)
    (call : GrantCall) (quiescent : Seal → IO Bool) : IO (Except (Error StartFailure) Settlement) :=
  settleWith (executionAdapter decode) store endpoint call quiescent

end Hydra.Controller.RemoteEvaluationWork
