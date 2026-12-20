module

public import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry.Apply
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraFoundationProof.WP

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator
open Hydra.WP Std.WP

/-- Before any successor receipt, recover the exact original grant and read
its attributed journal. A rejected or open read, an unsupported
terminal kind, or a joined failure that the retained instruction rejects
ends the retry at the journal observation. No check of a successor journal,
quiescence, or turnover runs. The other branches retain their own semantics,
including a replay that obtains the exact successor receipt first. -/
public theorem refused_at_predecessor {id : JournalAuthority.Id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {route : Protected E id} {q : Seal → IO Bool}
    {i : Intent} {authorize : Intent → Seal → Bool} {transfer : Transfer}
    {prior next : Descriptor} {encoded : String} {s a b c t : World}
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
    refine EIO.bind_ok_iff.mpr ⟨_, a, confirmed, ?_⟩
    simp only [ite_true, prepared]
    refine EIO.bind_ok_iff.mpr ⟨_, b, absent, ?_⟩
    refine EIO.bind_ok_iff.mpr ⟨_, c, pending, ?_⟩
    simp only [dite_eq_left exact]
    refine EIO.bind_ok_iff.mpr ⟨_, t, seen, ?_⟩
    rcases result with _ | (_ | evidence)
    · exact EIO.pure_eq _ t
    · exact EIO.pure_eq _ t
    cases outcome : evidence.terminal.outcome with
    | completed | prelaunchRejected => simp only [outcome]; exact EIO.pure_eq _ t
    | commandFailed code diagnostic =>
      have guard := rejected evidence code diagnostic rfl outcome
      simp only [outcome, guard, Bool.false_eq_true, ite_false]
      exact EIO.pure_eq _ t
  unfold run
  exact EIO.bind_ok_iff.mpr ⟨_, _, inspection, EIO.pure_eq _ t⟩

/-- A failed protected read propagates its error and the state at that cut.
No later retry operation, including turnover, is called on this path. -/
public theorem predecessor_read_failed {id : JournalAuthority.Id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {route : Protected E id} {q : Seal → IO Bool}
    {i : Intent} {authorize : Intent → Seal → Bool} {transfer : Transfer}
    {prior next : Descriptor} {encoded : String} {s a b c t : World} {cause : IO.Error}
    (exact : prior.authority = id.val)
    (confirmed : NamedCapacity.confirm store (.bound route) i.old s = .ok (.ok (prior, i.assignment)) a)
    (prepared : i.successor prior = .ok (next, encoded))
    (absent : store.authority.lookupGrantReceipt i.old.key i.nextOperation (i.call encoded).request a =
      .ok none b)
    (pending : store.authority.authority i.old.key b = .ok (.pending (some i.assignment)) c)
    (seen : observeSeal decode (descriptor := prior) (.bound route exact) i.old i.assignment c = .error cause t) :
    run decode store route q i authorize transfer s = .error cause t := by
  unfold run
  apply EIO.bind_error_iff.mpr (.inl ?_)
  unfold inspect
  refine EIO.bind_error_iff.mpr (.inr ⟨_, a, confirmed, ?_⟩)
  simp only [ite_true, prepared]
  refine EIO.bind_error_iff.mpr (.inr ⟨_, b, absent, ?_⟩)
  refine EIO.bind_error_iff.mpr (.inr ⟨_, c, pending, ?_⟩)
  simp only [dite_eq_left exact]
  exact EIO.bind_error_iff.mpr (.inl seen)

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
