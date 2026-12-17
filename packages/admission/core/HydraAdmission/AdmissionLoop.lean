module

public import HydraAdmission.PreparedGrant
import Std.Data.HashSet.Lemmas
import all Init.System.IO
import all Init.System.ST

/-! Reconcile exact grant submissions for one configured scope. Candidate
selection and authorization are supplied by the caller. Worker dispatch uses
its own current observations after admission.
-/

namespace Hydra.Controller.AdmissionLoop

open Hydra.Completion (Key ReservedStore)
open Hydra.Controller.GrantProposalJournal (Journal)
open Hydra.GrantProposal (Call)

variable {OperationId Claimant Descriptor Decision Read : Type}

/-- Run the supplied submission only under authorization that holds through
the authority's commit. A caller may retain authorization around the action
or use an authority that checks it at commit. Invoke the action at most once
and preserve its result. Returning none means the action was deferred. -/
public abbrev Authorize (OperationId Claimant Descriptor : Type) :=
  (call : Call OperationId Claimant Descriptor) →
    BaseIO (PreparedGrant.Result call) → IO (Option (PreparedGrant.Result call))

/-- Why an observed submission candidate was deferred. -/
public inductive Deferral where
  /-- The configured policy withheld permission to submit this call. -/
  | policy
  /-- The initial inventory already had a pending call for this generation. -/
  | pendingCall
  /-- An earlier fresh candidate was considered for this generation. -/
  | earlierCandidate
  deriving DecidableEq, Repr

/-- One observation from admitting work or recovering an original receipt. -/
public inductive Observation (OperationId Claimant Descriptor : Type) where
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
public def Observation.unavailable : Observation OperationId Claimant Descriptor → Option IO.Error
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

private def generation (call : Call OperationId Claimant Descriptor) : UInt64 × UInt64 :=
  (call.key.request, call.key.generation)

/-- A bounded sequence of fresh planning calls for one reconciliation. A later
batch is requested after a policy deferral or an authorization error.
Exclude the exact deferred calls and all unavailable generations. -/
public structure PlanningPass (OperationId Claimant Descriptor : Type) where
  batches : Nat
  candidates : (batch : Nat) → (unavailable : Key → Bool) →
    (denied : Array (Call OperationId Claimant Descriptor)) →
    IO (Array (Call OperationId Claimant Descriptor))

/-- Visit the initial inventory before planning. The flag reports cancellation. -/
public def recoverPending [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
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

private theorem bind_apply (x : BaseIO α) (f : α → BaseIO β) (s : ST.Internal.Void IO.RealWorld) :
    (x >>= f) s = f (x s).val (x s).state := rfl

private theorem pure_apply (x : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure x : BaseIO α) s = ⟨x, s⟩ := rfl

/-- Every entry in a completed inventory sweep has an observation of its
actual recovery, even if a journal or authority call returned an error. -/
public theorem recoverPending_covers [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {journal : Journal OperationId Claimant Descriptor}
    {authority : ReservedStore OperationId Claimant Descriptor Decision Read}
    {authorize : Authorize OperationId Claimant Descriptor}
    {pending : Array (Call OperationId Claimant Descriptor)} {s observations t}
    (run : recoverPending journal authority authorize pending s = ⟨(false, observations), t⟩) :
    ∀ call ∈ pending, ∃ receipt a b,
      PreparedGrant.recoverReceipt journal authority call a = ⟨receipt, b⟩ ∧
      Observation.recovered call receipt ∈ observations := by
  unfold recoverPending at run
  rw [← Array.forIn_toList] at run
  simp only [← Array.mem_toList_iff (xs := pending)]
  generalize pending.toList = calls at *
  generalize (#[] : Array (Observation OperationId Claimant Descriptor)) = log at run
  let covered := fun c => ∃ r a b, PreparedGrant.recoverReceipt journal authority c a = ⟨r, b⟩ ∧
    Observation.recovered c r ∈ observations
  suffices (∀ event ∈ log, event ∈ observations) ∧ ∀ c ∈ calls, covered c from this.2
  induction calls generalizing s log with
  | nil =>
    simp only [List.forIn_nil, bind_apply, pure_apply] at run
    cases run
    simp
  | cons call calls ih =>
    by_cases stop : (IO.checkCanceled s).val = true
    · simp [List.forIn_cons, bind_apply, pure_apply, stop] at run
    simp only [List.forIn_cons, bind_apply, stop, Bool.false_eq_true, ↓reduceIte] at run
    generalize read : PreparedGrant.recoverReceipt journal authority call (IO.checkCanceled s).state =
      receipt at run
    rcases receipt with ⟨receipt, v⟩
    have finish (next : Array (Observation OperationId Claimant Descriptor))
        (keep : ∀ event ∈ log.push (.recovered call receipt), event ∈ next)
        (rest : (∀ event ∈ next, event ∈ observations) ∧ ∀ c ∈ calls, covered c) :
        (∀ event ∈ log, event ∈ observations) ∧ ∀ c ∈ call :: calls, covered c := by
      rw [List.forall_mem_cons]
      exact ⟨fun e h => rest.1 _ (keep _ (Array.mem_push_of_mem _ h)),
        ⟨_, _, _, read, rest.1 _ (keep _ (by simp))⟩, rest.2⟩
    -- Only an empty lookup can append another observation before the tail.
    rcases receipt with _ | _ | _ | _ | ⟨(_ | (_ | _)), (_ | _)⟩
    all_goals try
      simp only [pure_apply] at run
      exact finish _ (fun _ h => h) (ih _ run)
    by_cases cancel : (IO.checkCanceled v).val = true
    · simp [bind_apply, pure_apply, cancel] at run
    simp only [bind_apply, pure_apply, cancel, Bool.false_eq_true, ↓reduceIte] at run
    exact finish _ (fun _ h => Array.mem_push_of_mem _ h) (ih _ run)

/-- Look up each pending call's exact receipt before considering fresh calls.
Retry only the original call after a successful lookup found no receipt, and
only through the supplied authorization. A missing pending inventory prevents
fresh submissions because unresolved generations are unobserved. Fresh
planning may replace a definitively deferred call with another offered
placement. An attempted or uncertain submission prevents a new call for
the same generation for the rest of the pass.

The scopes and the number of planning calls must be finite. Each pending
call is recovered once and can be resubmitted at most once per pass. The
caller supplies operation identities and keeps authorization through commit. -/
public def reconcilePass [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (planning : IO (PlanningPass OperationId Claimant Descriptor))
    (authorize : Authorize OperationId Claimant Descriptor) :
    BaseIO (Array (Observation OperationId Claimant Descriptor)) := do
  if ← IO.checkCanceled then return #[.interrupted]
  let pending ← match ← journal.pending.toBaseIO with
    | .error cause => return #[.pendingReadFailed cause]
    | .ok pending => pure pending
  let blocked := pending.foldl (fun (keys : Std.HashSet (UInt64 × UInt64)) call =>
    keys.insert (generation call)) ∅
  let (cancelled, recovered) ← recoverPending journal authority authorize pending
  if cancelled then return recovered
  let mut observations := recovered
  if ← IO.checkCanceled then return observations.push .interrupted
  let pass ← match ← planning.toBaseIO with
    | .error cause => return observations.push (.candidateReadFailed cause)
    | .ok pass => pure pass
  let mut attempted : Std.HashSet (UInt64 × UInt64) := ∅
  let mut denied := #[]
  for batch in [:pass.batches] do
    if ← IO.checkCanceled then return observations.push .interrupted
    let unavailable := fun key : Key =>
      let address := (key.request, key.generation)
      blocked.contains address || attempted.contains address
    let work ← match ← (pass.candidates batch unavailable denied).toBaseIO with
      | .error cause => return observations.push (.candidateReadFailed cause)
      | .ok work => pure work
    let mut replan := false
    let mut considered : Std.HashSet (UInt64 × UInt64) := ∅
    for call in work do
      if ← IO.checkCanceled then return observations.push .interrupted
      let key := generation call
      if blocked.contains key then
        observations := observations.push (.deferred call .pendingCall)
        continue
      let (prior, updated) := considered.containsThenInsert key
      considered := updated
      if prior || attempted.contains key || denied.contains call then
        observations := observations.push (.deferred call .earlierCandidate)
        continue
      let result ← submit journal authority authorize call
      observations := observations.push result
      match result with
      | .deferred _ .policy =>
        denied := denied.push call
        replan := true
      | .authorizationFailed .. =>
        -- The callback may already have committed. Only other generations
        -- can use capacity observed on the next planning call.
        attempted := attempted.insert key
        replan := true
      | _ => attempted := attempted.insert key
    unless replan do break
  return observations

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem recorded {α : Type} {x : IO α} {a : α} {s t : World}
    (ok : x s = .ok a t) : x.toBaseIO s = ⟨.ok a, t⟩ := by
  unfold EIO.toBaseIO
  rw [ok]

private theorem emptyInsert (key : UInt64 × UInt64) :
    (∅ : Std.HashSet (UInt64 × UInt64)).containsThenInsert key =
      (false, (∅ : Std.HashSet (UInt64 × UInt64)).insert key) :=
  Prod.ext (Std.HashSet.containsThenInsert_fst.trans Std.HashSet.contains_empty)
    Std.HashSet.containsThenInsert_snd

/-- Two singleton planning replies on an uninterrupted pass. After an
authorization error the second read excludes exactly the uncertain
generation. For a second authorization that runs the action and returns
its result, the log retains both the error and the actual preparation result.
The failed callback may have changed the world before the second read. -/
public theorem after_authorization_error
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {journal : Journal OperationId Claimant Descriptor}
    {authority : ReservedStore OperationId Claimant Descriptor Decision Read}
    {planning : IO (PlanningPass OperationId Claimant Descriptor)}
    {authorize : Authorize OperationId Claimant Descriptor}
    {pass : PlanningPass OperationId Claimant Descriptor}
    {first other : Call OperationId Claimant Descriptor}
    {cause : IO.Error}
    {s a b c d e f g h i j k u : World}
    (beginPass : IO.checkCanceled s = ⟨false, a⟩)
    (empty : journal.pending a = .ok #[] b)
    (ready : IO.checkCanceled b = ⟨false, c⟩)
    (plan : planning c = .ok pass d) (budget : 2 ≤ pass.batches)
    (start : IO.checkCanceled d = ⟨false, e⟩)
    (initial : pass.candidates 0 (fun _ => false) #[] e = .ok #[first] f)
    (tryFirst : IO.checkCanceled f = ⟨false, g⟩)
    (failed : authorize first (PreparedGrant.run journal authority first) g = .error cause h)
    (again : IO.checkCanceled h = ⟨false, i⟩)
    (fresh : pass.candidates 1 (fun key =>
        (first.key.request, first.key.generation) == (key.request, key.generation)) #[] i =
      .ok #[other] j)
    (different : (first.key.request, first.key.generation) ≠ (other.key.request, other.key.generation))
    (tryOther : IO.checkCanceled j = ⟨false, k⟩)
    (allow : ∀ action, authorize other action k = .ok (some (action u).val) (action u).state) :
    let sent := PreparedGrant.run journal authority other u
    reconcilePass journal authority planning authorize s =
      ⟨#[.authorizationFailed first cause, .submission other sent.val], sent.state⟩ := by
  have sent := allow (PreparedGrant.run journal authority other)
  have count : ([:pass.batches] : Std.Legacy.Range).size = pass.batches := by
    simp [Std.Legacy.Range.size]
  obtain ⟨n, size⟩ := Nat.exists_eq_add_of_le budget
  rw [Nat.add_comm] at size
  have miss : (authorize first (PreparedGrant.run journal authority first)).toBaseIO g =
      ⟨.error cause, h⟩ := by unfold EIO.toBaseIO; rw [failed]
  simp only [reconcilePass, bind_apply, beginPass, Bool.false_eq_true, ↓reduceIte,
    recorded empty, pure_apply, Array.foldl_empty, recoverPending, ← Array.forIn_toList,
    List.forIn_nil, Array.toList_empty, ready, recorded plan,
    Std.Legacy.Range.forIn_eq_forIn_range', count.trans size, List.range'_succ,
    List.forIn_cons, start, Std.HashSet.contains_empty, Bool.or_false, recorded initial,
    tryFirst, emptyInsert, Array.contains_empty, submit, miss, again,
    Std.HashSet.contains_insert, generation, Bool.false_or, recorded fresh, tryOther,
    beq_eq_false_iff_ne.mpr different, recorded sent]
  rfl

/-- Reconcile pending calls and consider one fresh candidate batch. -/
public def reconcile [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (candidates : IO (Array (Call OperationId Claimant Descriptor)))
    (authorize : Authorize OperationId Claimant Descriptor) :
    BaseIO (Array (Observation OperationId Claimant Descriptor)) :=
  reconcilePass journal authority (pure ⟨1, fun _ _ _ => candidates⟩) authorize

/-- A caller-supplied wake or stop decision between reconciliations. -/
public inductive Next where
  /-- Begin another reconciliation from the durable scope. -/
  | reconcile
  /-- Return to the caller. -/
  | stop
  deriving DecidableEq, Repr

/-- Why the reconciler returned control to the caller. -/
public inductive Exit where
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
public def runPass [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (planning : IO (PlanningPass OperationId Claimant Descriptor))
    (authorize : Authorize OperationId Claimant Descriptor)
    (waitNext : IO Next) (observe : Array (Observation OperationId Claimant Descriptor) → IO Unit) :
    IO Exit := do
  repeat
    if ← IO.checkCanceled then return .cancelled
    observe (← reconcilePass journal authority planning authorize)
    if ← IO.checkCanceled then return .cancelled
    match ← waitNext with
    | .stop => return .stopped
    | .reconcile => pure ()
  return .stopped

/-- Run one fresh candidate batch at startup and after each supplied wake. -/
public def run [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (candidates : IO (Array (Call OperationId Claimant Descriptor)))
    (authorize : Authorize OperationId Claimant Descriptor)
    (waitNext : IO Next) (observe : Array (Observation OperationId Claimant Descriptor) → IO Unit) :
    IO Exit :=
  runPass journal authority (pure ⟨1, fun _ _ _ => candidates⟩) authorize waitNext observe

end Hydra.Controller.AdmissionLoop
