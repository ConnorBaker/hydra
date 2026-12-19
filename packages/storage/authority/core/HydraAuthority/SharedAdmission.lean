module

public import HydraAuthority.GrantProposal
public import HydraAuthority.WorkerExecution

/-! Admission of one closed group for a single initial execution.
The caller supplies authenticated principals and complete, compatible
one-shot terms. Do not reopen a group on retry. Recheck the current ledger
and its accepted receipts at the effect, in the execution's authority. -/

namespace Hydra.SharedAdmission

open Completion GrantProposal WorkerExecution

/-- One immutable occurrence for this subscriber generation. -/
public structure Subscriber (Principal Occurrence : Type) where
  /-- Subscriber request and generation. -/
  key : Key
  /-- Principal authorized to withdraw this generation. -/
  owner : Principal
  /-- Receipt identity within the subscriber generation. -/
  occurrence : Occurrence
  deriving DecidableEq

/-- The execution generation and its one call are separate from the
subscriber generations. Withdrawal leaves membership and terms intact. -/
public structure Ledger (Principal Occurrence Op Worker Descriptor : Type) where
  /-- The only prepared grant for this group. -/
  execution : Call Op Worker Descriptor
  /-- Closed roster whose terms all permit this execution. -/
  members : List (Subscriber Principal Occurrence)
  /-- Subscriber generations removed from active demand. -/
  withdrawn : List Key
  /-- Each generation binds just one owner and occurrence. -/
  unique : (members.map Subscriber.key).Nodup
  /-- No subscriber key can be used as the execution key. -/
  separate : execution.key ∉ members.map Subscriber.key
  /-- The group only admits an initial assignment. -/
  initial : execution.request.expected = none

variable {P O I W D : Type}

namespace Ledger

/-- Register a complete roster before the first submission. Check exact
agreement on the prepared execution, including operation and descriptor.
The caller must establish that this execution can serve each subscriber. -/
@[expose] public def register [DecidableEq I] [DecidableEq W] [DecidableEq D]
    (execution : Call I W D) (entries : List (Subscriber P O × Call I W D)) :
    Option (Ledger P O I W D) :=
  letI : BEq Key := instBEqOfDecidableEq
  let members := entries.map Prod.fst
  let keys := members.map Subscriber.key
  if h : execution.request.expected = none ∧ keys ≠ [] ∧ keys.Nodup ∧ execution.key ∉ keys ∧
      entries.all (fun entry => decide (entry.2 = execution)) then
    some ⟨execution, members, [], h.2.2.1, h.2.2.2.1, h.1⟩
  else none

/-- Remove demand for the exact generation. Repeating the request and
using the wrong owner both leave the ledger unchanged. -/
@[expose] public def withdraw [DecidableEq P] (ledger : Ledger P O I W D) (key : Key)
    (principal : P) : Ledger P O I W D :=
  letI : BEq Key := instBEqOfDecidableEq
  if key ∉ ledger.withdrawn ∧
      ledger.members.any (fun s => decide (s.key = key ∧ s.owner = principal)) then
    { ledger with withdrawn := key :: ledger.withdrawn }
  else ledger

/-- All registered occurrences are open at this cut. Only accepted
receipts for the exact subscriber and occurrence discharge a reason. -/
@[expose] public def reasons [DecidableEq O] (ledger : Ledger P O I W D)
    (receipts : List (Key × O)) : List (Key × O) :=
  letI : BEq Key := instBEqOfDecidableEq
  (ledger.members.map fun s => (s.key, s.occurrence)).filter fun r =>
    decide (r.1 ∉ ledger.withdrawn ∧ r ∉ receipts)

/-- While any reason remains, prepare or retry only the original execution.
If none remain, suppress submission and allow revocation of an outstanding
pending start when permitted. Neither branch settles a reservation. -/
@[expose] public def check [DecidableEq O] (ledger : Ledger P O I W D)
    (receipts : List (Key × O)) (interrupt : Bool) : Option (Call I W D) × Phase :=
  if ledger.reasons receipts = [] then
    (none, if interrupt then Phase.pending.advance (.revoke : Event Unit) else .pending)
  else (some ledger.execution, .pending)

end Ledger

end Hydra.SharedAdmission
