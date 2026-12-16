module

public import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry.Apply
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Before any successor receipt, recover the exact original grant and read
its attributed journal. A rejected or open read, an unsupported
terminal kind, or a joined failure that the retained instruction rejects
ends the retry at the journal observation. No check of a successor journal,
quiescence, or turnover runs. The other branches retain their own semantics,
including a replay that obtains the exact successor receipt first. -/
public theorem refused_at_predecessor {id : JournalAuthority.Id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {route : Protected E id} {q : Seal → IO Bool}
    {i : Intent} {authorize : Intent → Seal → Bool} {transfer : Transfer}
    {prior next : Descriptor} {encoded : String} {s a b c t : Token}
    {result : Except (Error E) (Option Seal)} (exact : prior.authority = id.val)
    (confirmed : NamedCapacity.confirm store (.bound route) i.old s = .ok (.ok (prior, i.assignment)) a)
    (prepared : i.successor prior = .ok (next, encoded))
    (absent : store.authority.lookupGrantReceipt i.old.key i.nextOperation (i.call encoded).request a =
      .ok none b)
    (pending : store.authority.authority i.old.key b = .ok (.pending (some i.assignment)) c)
    (seen : observeSeal decode (descriptor := prior) (.bound route exact) i.old i.assignment c = .ok result t)
    (rejected : ∀ evidence code diagnostic,
      result = .ok (some evidence) → evidence.terminal.outcome = .commandFailed code diagnostic →
      (evidence.joined.isSome && authorize i evidence) = false) :
    run decode store route q i authorize transfer s = .ok .refused t := by
  have inspection : inspect decode store route q i authorize s = .ok .refused t := by
    unfold inspect
    refine EST.bind_ok.mpr ⟨_, a, confirmed, ?_⟩
    simp only [ite_true, prepared]
    refine EST.bind_ok.mpr ⟨_, b, absent, ?_⟩
    refine EST.bind_ok.mpr ⟨_, c, pending, ?_⟩
    simp only [dite_eq_left exact]
    refine EST.bind_ok.mpr ⟨_, t, seen, ?_⟩
    rcases result with _ | (_ | evidence)
    · rfl
    · rfl
    cases outcome : evidence.terminal.outcome with
    | completed | prelaunchRejected => simp only [outcome]; rfl
    | commandFailed code diagnostic =>
      have guard := rejected evidence code diagnostic rfl outcome
      simp only [outcome, guard, Bool.false_eq_true, ite_false]
      rfl
  unfold run
  exact EST.bind_ok.mpr ⟨_, _, inspection, rfl⟩

/-- A failed protected read propagates its error and the state at that cut.
No later retry operation, including turnover, is called on this path. -/
public theorem predecessor_read_failed {id : JournalAuthority.Id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {route : Protected E id} {q : Seal → IO Bool}
    {i : Intent} {authorize : Intent → Seal → Bool} {transfer : Transfer}
    {prior next : Descriptor} {encoded : String} {s a b c t : Token} {cause : IO.Error}
    (exact : prior.authority = id.val)
    (confirmed : NamedCapacity.confirm store (.bound route) i.old s = .ok (.ok (prior, i.assignment)) a)
    (prepared : i.successor prior = .ok (next, encoded))
    (absent : store.authority.lookupGrantReceipt i.old.key i.nextOperation (i.call encoded).request a =
      .ok none b)
    (pending : store.authority.authority i.old.key b = .ok (.pending (some i.assignment)) c)
    (seen : observeSeal decode (descriptor := prior) (.bound route exact) i.old i.assignment c = .error cause t) :
    run decode store route q i authorize transfer s = .error cause t := by
  unfold run
  apply EST.bind_error.mpr (.inl ?_)
  unfold inspect
  refine EST.bind_error.mpr (.inr ⟨_, a, confirmed, ?_⟩)
  simp only [ite_true, prepared]
  refine EST.bind_error.mpr (.inr ⟨_, b, absent, ?_⟩)
  refine EST.bind_error.mpr (.inr ⟨_, c, pending, ?_⟩)
  simp only [dite_eq_left exact]
  exact EST.bind_error.mpr (.inl seen)

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
