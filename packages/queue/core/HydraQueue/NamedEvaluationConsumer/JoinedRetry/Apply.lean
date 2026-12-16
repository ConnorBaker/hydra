module

public import HydraQueue.NamedEvaluationConsumer.JoinedRetry

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator

/-- The grant operation belongs to one request generation. Attempt and
producer token belong to the protected journal. Use the same disjunction
in the executable predicate and the adapter's comparison. -/
@[expose] public def collision {α : Type} (both either : α → α → α)
    (sameGrant sameJournal sameAttempt sameToken : α) : α :=
  either sameGrant (both sameJournal (either sameAttempt sameToken))

/-- Check every decoded evaluator reservation at comparison, including
released successful grants and proposals awaiting a receipt. A missing
journal entry gives no information about this collection. -/
@[expose] public def available (owners : List (GrantCall × Descriptor)) (next : GrantCall)
    (work : Descriptor) : Bool :=
  owners.all fun (other, prior) =>
    !collision (· && ·) (· || ·)
      (decide ((other.key, other.operation) = (next.key, next.operation)))
      (decide (prior.authority = work.authority)) (decide (prior.attempt = work.attempt))
      (decide (prior.operation = work.operation))

/-- The provider authenticates the ledger, checks the exact charged pending
winner and installs the successor while retiring only this assignment.
A negative comparison makes no change. An ambiguous reply needs replay. -/
public abbrev Transfer := GrantCall → Authorized.Assignment → GrantCall → IO Bool

/-- Keep historical grant recovery distinct from a fresh transfer. -/
public inductive Result where
  /-- Inspection refused or the provider lost the comparison. -/
  | refused
  /-- The exact successor was already granted. It may no longer be current. -/
  | recorded (assignment : Authorized.Assignment)
  /-- This call obtained a positive atomic transfer result. -/
  | transferred (assignment : Authorized.Assignment)
  deriving DecidableEq, Repr

/-- Apply an explicit retry at the provider's comparison point. Retain the
same intent, ledger and protected journal for every retry of this command.
All writers must reserve the new operation, token and attempt exclusively
for this work. Permission and whole-attempt quiescence must remain valid
through the comparison. The ordinary held-grant sweep owns Start. -/
public def run {id : JournalAuthority.Id} (decode : ExecutionDecoder)
    (store : ResourceReservation.Store) (route : Protected E id)
    (quiescent : Seal → IO Bool) (intent : Intent) (authorize : Intent → Seal → Bool)
    (transfer : Transfer) : IO Result := do
  match ← inspect decode store route quiescent intent authorize with
  | .refused => return .refused
  | .recorded n => return .recorded n
  | .proposed _ next =>
    if ← transfer intent.old intent.assignment next then return .transferred intent.assignment.succ
    return .refused

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
