module

public import HydraAdmission.PreparedGrant
import Std.Data.HashMap.Basic

/-! Reconcile exact grant submissions for one configured scope. Candidate
selection and authorization are supplied by the caller. Worker dispatch uses
its own current observations after admission.
-/

public section

namespace Hydra.Controller.AdmissionLoop

open Hydra.Completion (Key ReservedStore)

open Hydra.Controller.GrantProposalJournal (Journal)

open Hydra.GrantProposal (Call)

variable {OperationId Claimant Descriptor Decision Read : Type}

/-- Run the supplied submission only under authorization that holds through
the authority's commit. A caller may retain authorization around the action
or use an authority that checks it at commit. Invoke the action at most once
and preserve its result. Returning none means the action was deferred. -/
abbrev Authorize (OperationId Claimant Descriptor : Type) :=
  (call : Call OperationId Claimant Descriptor) →
    BaseIO (PreparedGrant.Result call) → IO (Option (PreparedGrant.Result call))

/-- Why an observed submission candidate was deferred. -/
inductive Deferral where
  /-- The configured policy withheld permission to submit this call. -/
  | policy
  /-- The initial inventory already had a pending call for this generation. -/
  | pendingCall
  /-- An earlier fresh candidate was considered for this generation. -/
  | earlierCandidate
  deriving DecidableEq, Repr

/-- One observation from admitting work or recovering an original receipt. -/
inductive Observation (OperationId Claimant Descriptor : Type) where
  /-- The scoped pending inventory could not be observed. -/
  | pendingReadFailed (cause : IO.Error)
  /-- The source of fresh candidates could not be observed. -/
  | candidateReadFailed (cause : IO.Error)
  /-- An observation of the original grant receipt and any local settlement. -/
  | recovered (call : Call OperationId Claimant Descriptor) (receipt : PreparedGrant.ReceiptRecovery)
  /-- This candidate did not invoke the submission action. -/
  | deferred (call : Call OperationId Claimant Descriptor) (reason : Deferral)
  /-- The authorization action failed, leaving its submission effect uncertain. -/
  | authorizationFailed (call : Call OperationId Claimant Descriptor) (cause : IO.Error)
  /-- The observed result of preparing and attempting this exact submission. -/
  | submission (call : Call OperationId Claimant Descriptor) (result : PreparedGrant.Result call)
  /-- Cooperative cancellation was observed between operations. -/
  | interrupted

/-- A failed observation may follow a committed effect. Capacity refusals
and policy deferrals are ordinary responses. -/
def Observation.unavailable : Observation OperationId Claimant Descriptor → Option IO.Error
  | .pendingReadFailed cause | .candidateReadFailed cause | .authorizationFailed _ cause
  | .recovered _ (.journalReadFailed cause) | .recovered _ (.lookedUp (.error cause) _)
  | .recovered _ (.lookedUp _ (some (.error cause)))
  | .submission _ (.preparationUncertain cause) | .submission _ (.submitted _ (some (.error cause))) =>
    some cause
  | .submission _ (.submitted attempt _) =>
    match attempt.result with
    | .error cause => some cause
    | .ok _ => none
  | _ => none

private def submit (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (authorize : Authorize OperationId Claimant Descriptor) (call : Call OperationId Claimant Descriptor) :
    BaseIO (Observation OperationId Claimant Descriptor) := do
  match ← (authorize call (PreparedGrant.run journal authority call)).toBaseIO with
  | .error cause => return .authorizationFailed call cause
  | .ok none => return .deferred call .policy
  | .ok (some result) => return .submission call result

/-- The first proposal of a batch consumes its generation for that batch,
even when it repeats an earlier policy denial. Only policy leaves other
exact calls open for later batches. -/
inductive Exclusion (α : Type) where
  | pending
  | attempted
  | policy (batch : Nat) (denied : Array α)

/-- Reason to defer a candidate, both when offering and when consuming a batch. -/
def refusal {α : Type} [BEq α] (batch : Nat) (call : α) : Option (Exclusion α) → Option Deferral
  | none => none
  | some .pending => some .pendingCall
  | some .attempted => some .earlierCandidate
  | some (.policy seen denied) =>
    if seen == batch || denied.contains call then some .earlierCandidate else none

/-- A bounded sequence of fresh planning calls for one reconciliation. A later
batch is requested after a policy deferral or an authorization error.
The callback can test exact availability. Recheck proposals in returned order,
even if the callback ignores that filter. -/
structure PlanningPass (OperationId Claimant Descriptor : Type) where
  batches : Nat
  candidates : (batch : Nat) → (available : Call OperationId Claimant Descriptor → Bool) →
    IO (Array (Call OperationId Claimant Descriptor))

/-- Visit the initial inventory before planning. The flag reports cancellation. -/
def recoverPending [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (authorize : Authorize OperationId Claimant Descriptor)
    (pending : Array (Call OperationId Claimant Descriptor)) :
    BaseIO (Bool × Array (Observation OperationId Claimant Descriptor)) := do
  let mut observations := #[]
  for call in pending do
    if ← IO.checkCanceled then return (true, observations.push .interrupted)
    let receipt ← PreparedGrant.recoverReceipt journal authority call
    observations := observations.push (.recovered call receipt)
    if let .lookedUp (.ok none) none := receipt then
      if ← IO.checkCanceled then return (true, observations.push .interrupted)
      observations := observations.push (← submit journal authority authorize call)
  return (false, observations)

/-- Look up each pending call's exact receipt before considering fresh calls.
Retry only the original call after a successful lookup found no receipt, and
only through the supplied authorization. A missing pending inventory prevents
fresh submissions because unresolved generations are unobserved. Fresh
planning may replace a definitively deferred call with another offered
placement. An attempted or uncertain submission prevents a new call for
the same generation for the rest of the pass. An optional `authorizeSelected`
policy applies only to candidates returned by this pass. It defaults to the
full pending policy; neither source confers authorization on its own.

The scopes and the number of planning calls must be finite. Each pending
call is recovered once and can be resubmitted at most once per pass. The
caller supplies operation identities and keeps authorization through commit. -/
def reconcilePass [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (planning : IO (PlanningPass OperationId Claimant Descriptor))
    (authorize : Authorize OperationId Claimant Descriptor)
    (authorizeSelected : Authorize OperationId Claimant Descriptor := authorize) :
    BaseIO (Array (Observation OperationId Claimant Descriptor)) := do
  if ← IO.checkCanceled then return #[.interrupted]
  let pending ← match ← journal.pending.toBaseIO with
    | .error cause => return #[.pendingReadFailed cause]
    | .ok pending => pure pending
  let mut exclusions : Std.HashMap Key (Exclusion (Call OperationId Claimant Descriptor)) :=
    pending.foldl (fun m call => m.insert call.key .pending) ∅
  let mut (cancelled, observations) ← recoverPending journal authority authorize pending
  if cancelled then return observations
  if ← IO.checkCanceled then return observations.push .interrupted
  let pass ← match ← planning.toBaseIO with
    | .error cause => return observations.push (.candidateReadFailed cause)
    | .ok pass => pure pass
  for batch in [:pass.batches] do
    if ← IO.checkCanceled then return observations.push .interrupted
    let available := fun call => (refusal batch call exclusions[call.key]?).isNone
    let work ← match ← (pass.candidates batch available).toBaseIO with
      | .error cause => return observations.push (.candidateReadFailed cause)
      | .ok work => pure work
    let mut replan := false
    for call in work do
      if ← IO.checkCanceled then return observations.push .interrupted
      let prior := exclusions[call.key]?
      if let some why := refusal batch call prior then
        observations := observations.push (.deferred call why)
        if let some (.policy seen denied) := prior then
          if seen != batch then exclusions := exclusions.insert call.key (.policy batch denied)
        continue
      let result ← submit journal authority authorizeSelected call
      observations := observations.push result
      if let .deferred _ .policy := result then
        exclusions := exclusions.alter call.key fun
          | some (.policy _ denied) => some (.policy batch (denied.push call))
          | _ => some (.policy batch #[call])
        replan := true
      else
        -- Even a failed authorization may already have committed.
        exclusions := exclusions.insert call.key .attempted
        if let .authorizationFailed .. := result then replan := true
    unless replan do break
  return observations

/-- Reconcile pending calls and consider one fresh candidate batch. -/
def reconcile [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (candidates : IO (Array (Call OperationId Claimant Descriptor)))
    (authorize : Authorize OperationId Claimant Descriptor) :
    BaseIO (Array (Observation OperationId Claimant Descriptor)) :=
  reconcilePass journal authority (pure ⟨1, fun _ _ => candidates⟩) authorize

/-- A caller-supplied wake or stop decision between reconciliations. -/
inductive Next where
  /-- Begin another reconciliation from the durable scope. -/
  | reconcile
  /-- Return to the caller. -/
  | stop
  deriving DecidableEq, Repr

/-- Why the reconciler returned control to the caller. -/
inductive Exit where
  /-- The wake source asked the runner to stop. -/
  | stopped
  /-- The current task was cancelled between operations. -/
  | cancelled
  deriving DecidableEq, Repr

/-- Reconcile once at startup and again on each caller-supplied wake.
The caller can make the wait respond to hints and periodic reads. A wake
carries no work identity and every cycle reads the durable scope anew.
Wait and observer errors propagate. Cancellation is checked between actions,
with I/O deadlines and cancellation of individual actions supplied by the caller.
-/
def runPass [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (planning : IO (PlanningPass OperationId Claimant Descriptor))
    (authorize : Authorize OperationId Claimant Descriptor)
    (waitNext : IO Next) (observe : Array (Observation OperationId Claimant Descriptor) → IO Unit)
    (authorizeSelected : Authorize OperationId Claimant Descriptor := authorize) :
    IO Exit := do
  repeat
    if ← IO.checkCanceled then return .cancelled
    observe (← reconcilePass journal authority planning authorize authorizeSelected)
    if ← IO.checkCanceled then return .cancelled
    match ← waitNext with
    | .stop => return .stopped
    | .reconcile => pure ()
  return .stopped

/-- Run one fresh candidate batch at startup and after each supplied wake. -/
def run [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (candidates : IO (Array (Call OperationId Claimant Descriptor)))
    (authorize : Authorize OperationId Claimant Descriptor)
    (waitNext : IO Next) (observe : Array (Observation OperationId Claimant Descriptor) → IO Unit) :
    IO Exit :=
  runPass journal authority (pure ⟨1, fun _ _ => candidates⟩) authorize waitNext observe

end Hydra.Controller.AdmissionLoop
