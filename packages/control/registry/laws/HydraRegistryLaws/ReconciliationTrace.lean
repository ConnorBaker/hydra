module

public import HydraRegistryLaws.Reconcile
public import HydraAuthoritySession.Execution.Protocol.Reconciliation
import all HydraAuthoritySession.Execution.Protocol.Reconciliation
import Std.Sync.Mutex

/-!
Observe reconciliation at the callable inventory, dispatch, worker, and
guarded resolution boundaries. A trace records the operations invoked and
the replies received by this run. A per-generation projection checks the
order and payload of those observations against the indexed protocol.
-/

namespace Hydra.Controller.ReconciliationTrace

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Protocol.Reconciliation

/-- An operation issued or a reply observed at a reconciliation boundary.
The error in an unsuccessful I/O reply is retained verbatim. -/
public inductive Observation (OperationId Claimant Descriptor : Type) where
  /-- The reconciler called discovery for the scope configured on its handle. -/
  | keysRequested
  /-- Discovery returned its inventory or raised an I/O error. -/
  | keysReturned (result : Except IO.Error (Array Key))
  /-- The reconciler looked up the current dispatch for a listed key. -/
  | dispatchRequested (key : Key)
  /-- The lookup answered with a dispatch, an empty reply, or an I/O error. -/
  | dispatchReturned (key : Key)
      (result : Except IO.Error (Option (Dispatch OperationId Claimant Descriptor)))
  /-- The supplied worker callback was invoked for this dispatch. -/
  | workStarted (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
  /-- The caller's policy accepted the worker evidence for this dispatch. -/
  | evidenceAccepted (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
  /-- The reconciler submitted an outcome under the recorded claimant and assignment. -/
  | resolutionRequested (key : Key) (claimant : Claimant)
      (assignment : Authorized.Assignment) (outcome : Outcome)
  /-- The guarded call returned its exact receipt or an I/O error with uncertain effect. -/
  | resolutionReturned (key : Key) (result : Except IO.Error Authorized.ResolveResult)

/-- The reconciler's ordinary result together with the observations of this call. -/
public structure Run (OperationId Claimant Descriptor Evidence : Type) where
  /-- The reconciler's original sweep result. -/
  result : Except Reconcile.SweepError
    (Array (Key × Recoverable.Result (Dispatch OperationId Claimant Descriptor) Evidence))
  /-- Invocations and replies in recorder order, with independent generations interleaved. -/
  observations : Array (Observation OperationId Claimant Descriptor)

/-- Instrument one real sweep. Record invocations before entering the supplied
capability, and record its response before returning control to the reconciler.
The recorder permits observations of different generations to interleave. -/
public def run {OperationId Claimant Descriptor Evidence : Type}
    (discovery : DispatchDiscovery) (store : RecoverableStore OperationId Claimant Descriptor)
    (maxConcurrent : Nat)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Evidence))
    (accept : Key → Dispatch OperationId Claimant Descriptor → Evidence → IO Bool) :
    BaseIO (Run OperationId Claimant Descriptor Evidence) := do
  let log ← Std.Mutex.new (#[] : Array (Observation OperationId Claimant Descriptor))
  let record (event : Observation OperationId Claimant Descriptor) : BaseIO Unit :=
    log.atomically (modify (·.push event))
  let observedDiscovery : DispatchDiscovery := ⟨do
    record .keysRequested
    let result ← discovery.observe.toBaseIO
    record (.keysReturned result)
    EIO.ofExcept result⟩
  let observedStore := {
    store with
    dispatch := fun key => do
      record (.dispatchRequested key)
      let result ← (store.dispatch key).toBaseIO
      record (.dispatchReturned key result)
      EIO.ofExcept result
    resolve := fun key claimant assignment outcome => do
      record (.resolutionRequested key claimant assignment outcome)
      let result ← (store.resolve key claimant assignment outcome).toBaseIO
      record (.resolutionReturned key result)
      EIO.ofExcept result
  }
  let observedWork (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor) :
      IO (Option Evidence) := do
    record (.workStarted key dispatch)
    work key dispatch
  let observedAccept (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
      (evidence : Evidence) : IO Bool := do
    let accepted ← accept key dispatch evidence
    if accepted then record (.evidenceAccepted key dispatch)
    return accepted
  let result ← Reconcile.run observedDiscovery observedStore maxConcurrent observedWork observedAccept
  return ⟨result, ← log.atomically get⟩

variable {OperationId Claimant Descriptor : Type}

private def Observation.key? : Observation OperationId Claimant Descriptor → Option Key
  | .keysRequested | .keysReturned _ => none
  | .dispatchRequested key | .dispatchReturned key _
  | .workStarted key _ | .evidenceAccepted key _
  | .resolutionRequested key _ _ _ | .resolutionReturned key _ => some key

/-- A nonempty local path indexed by its last phase and the exact payloads
of its messages. A failed call adds a transition without adding a reply. -/
public inductive Recorded : Phase OperationId Claimant Descriptor →
    List (Payload OperationId Claimant Descriptor) → Prop where
  /-- Record the first message of a fresh cycle. -/
  | single {phase} (message : Message .ready phase) : Recorded phase message.payload.toList
  /-- Extend the same path and transcript by one message. -/
  | tail {phase next payloads} (prior : Recorded phase payloads) (message : Message phase next) :
      Recorded next (payloads ++ message.payload.toList)

/-- Submission carries the key, claimant and assignment of the reported work. -/
public theorem Recorded.submission {key : Key} {dispatch : Dispatch OperationId Claimant Descriptor}
    {outcome : Outcome} {payloads} (recorded : Recorded (.resolving key dispatch outcome) payloads) :
    ∃ prior, Recorded (.reported key dispatch outcome) prior ∧
      payloads = prior ++ [.resolve key dispatch.claimant dispatch.assignment outcome] := by
  cases recorded with
  | single message => cases message
  | tail prior message => cases message; exact ⟨_, prior, rfl⟩

/-- A resolved transcript ends with its own receipt after the exact proposal. -/
public theorem Recorded.resolved {key : Key} {dispatch : Dispatch OperationId Claimant Descriptor}
    {outcome : Outcome} {receipt : Authorized.ResolveResult} {payloads}
    (recorded : Recorded (.resolved key dispatch outcome receipt) payloads) :
    ∃ prior, Recorded (.resolving key dispatch outcome) prior ∧
      payloads = prior ++ [.receipt key receipt] := by
  cases recorded with
  | single message => cases message
  | tail prior message => cases message; exact ⟨_, prior, rfl⟩

/-- A lost reply leaves precisely the transcript through submission. -/
public theorem Recorded.uncertain {key : Key} {dispatch : Dispatch OperationId Claimant Descriptor}
    {outcome : Outcome} {payloads}
    (recorded : Recorded (.resolutionUncertain key dispatch outcome) payloads) :
    Recorded (.resolving key dispatch outcome) payloads := by
  cases recorded with
  | single message => cases message
  | tail prior message =>
    cases message
    simpa [Message.payload] using prior

/-- A phase and transcript justified by one local path. -/
public structure Witness (OperationId Claimant Descriptor : Type) where
  private mk ::
  /-- The last phase reached by the normalized observation. -/
  phase : Phase OperationId Claimant Descriptor
  /-- The communication payloads of the checked messages in order. -/
  payloads : List (Payload OperationId Claimant Descriptor)
  /-- The same messages justify the last phase and every payload. -/
  recorded : Recorded phase payloads

/-- Forget the recorded payloads to recover the typed session path. -/
public theorem Witness.path (witness : Witness OperationId Claimant Descriptor) :
    Path .ready witness.phase := by
  obtain ⟨phase, payloads, recorded⟩ := witness
  induction recorded with
  | single message => exact .single ⟨message⟩
  | tail _ message prior => exact .tail prior ⟨message⟩

/-- The first communication requests the inventory, even if the read fails. -/
public theorem Witness.starts (witness : Witness OperationId Claimant Descriptor) :
    ∃ rest, witness.payloads = .requestKeys :: rest := by
  obtain ⟨phase, payloads, recorded⟩ := witness
  induction recorded with
  | single message => cases message; exact ⟨[], rfl⟩
  | tail _ message prior =>
    obtain ⟨rest, rfl⟩ := prior
    exact ⟨rest ++ message.payload.toList, rfl⟩

private def start : Witness OperationId Claimant Descriptor :=
  ⟨.awaitingKeys, Message.requestKeys.payload.toList, .single .requestKeys⟩

private def Witness.advance (witness : Witness OperationId Claimant Descriptor)
    {next : Phase OperationId Claimant Descriptor} (message : Message witness.phase next) :
    Witness OperationId Claimant Descriptor :=
  ⟨next, witness.payloads ++ message.payload.toList, .tail witness.recorded message⟩

/-- The observed payloads have a synchronous run of the projected endpoints.
Failure phases retain their attempted calls and all replies actually observed. -/
public theorem Witness.exchangeTrace (witness : Witness OperationId Claimant Descriptor) :
    ∃ (programs : Role → Endpoint OperationId Claimant Descriptor)
      (final : Configuration OperationId Claimant Descriptor),
      (∀ role, project role (payloadChoreography witness.payloads) = some (programs role)) ∧
      (endpointLts OperationId Claimant Descriptor).MTr
        ⟨programs, fun _ _ => .requestKeys⟩ (witness.payloads.map Payload.label) final ∧
      ∀ role, final.net role = .nil :=
  payloadsExchangeTrace witness.payloads

/-- Check the scope observation without selecting a generation. A successful
empty inventory reaches the listed phase with an empty list. -/
public def normalizeScope (observations : Array (Observation OperationId Claimant Descriptor)) :
    Option (Witness OperationId Claimant Descriptor) :=
  match observations.toList.filter (fun event => event.key?.isNone) with
  | [.keysRequested, .keysReturned (.ok keys)] =>
    some (start.advance (.keys keys.toList))
  | [.keysRequested, .keysReturned (.error _)] =>
    some (start.advance .scopeReadFailed)
  | _ => none

/-- Check one generation's recorded operations against the protocol. Inventory
and dispatch failures finish at the read-failure phase. A worker that stops
before evidence acceptance yields its assigned prefix, with its exact result
available in `Run.result`. The resolved phase retains the backend's exact
receipt, including replay, conflict, and stale authority. Resolve I/O errors
yield an uncertain phase. -/
public def normalize [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (observations : Array (Observation OperationId Claimant Descriptor)) (key : Key) :
    Option (Witness OperationId Claimant Descriptor) := do
  let events := observations.toList.filter fun event =>
    event.key?.elim true fun candidate => decide (candidate = key)
  match events with
  | [.keysRequested, .keysReturned (.error _)] =>
    return start.advance .scopeReadFailed
  | .keysRequested :: .keysReturned (.ok keys) :: .dispatchRequested _ ::
      .dispatchReturned _ dispatchResult :: rest =>
    let listed ←
      letI : BEq Key := instBEqOfDecidableEq
      if found : key ∈ keys.toList then some (PLift.up found) else none
    let lookup : Witness OperationId Claimant Descriptor :=
      (start.advance (.keys keys.toList)).advance (.chooseKey key listed.down)
    match dispatchResult, rest with
    | .error _, [] => return lookup.advance (.dispatchReadFailed key)
    | .ok none, [] => return lookup.advance (.noDispatch key)
    | .ok (some dispatch), .workStarted _ started :: workEvents =>
      guard (decide (started = dispatch))
      let assigned := (lookup.advance (.dispatch key dispatch)).advance
        (.assignWork key dispatch (.assign (key, dispatch.assignment)))
      match workEvents with
      | [] => return assigned
      | [.evidenceAccepted _ accepted, .resolutionRequested _ claimant assignment outcome,
          .resolutionReturned _ resolution] =>
        guard (decide (accepted = dispatch ∧ claimant = dispatch.claimant ∧
          assignment = dispatch.assignment ∧ outcome = .succeeded))
        let proposed := (assigned.advance (.workerReport key dispatch outcome
          (.complete (key, dispatch.assignment) outcome))).advance
          (.resolutionRequested key dispatch outcome)
        match resolution with
        | .ok receipt => return proposed.advance (.resolutionReply key dispatch outcome receipt)
        | .error _ => return proposed.advance (.resolutionFailed key dispatch outcome)
      | _ => none
    | _, _ => none
  | _ => none

end Hydra.Controller.ReconciliationTrace
