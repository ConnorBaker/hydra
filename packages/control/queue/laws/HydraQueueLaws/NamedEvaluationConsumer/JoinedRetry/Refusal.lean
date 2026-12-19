module

public import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry.Apply
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
import HydraFoundationProof.WP

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem bind_error {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {e : ε} {s t : Token} :
    (x >>= f) s = .error e t ↔
      x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  constructor
  · intro h
    apply Triple.of_error h
    vcgen <;> grind
  · rintro (hx | ⟨a, u, hx, hf⟩)
    · rw [EIO.bind_of_error _ hx]
    · rw [EIO.bind_of_ok _ hx, hf]

end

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
    refine bind_ok.mpr ⟨_, a, confirmed, ?_⟩
    simp only [ite_true, prepared]
    refine bind_ok.mpr ⟨_, b, absent, ?_⟩
    refine bind_ok.mpr ⟨_, c, pending, ?_⟩
    simp only [dite_eq_left exact]
    refine bind_ok.mpr ⟨_, t, seen, ?_⟩
    rcases result with _ | (_ | evidence)
    · exact pure_apply _ t
    · exact pure_apply _ t
    cases outcome : evidence.terminal.outcome with
    | completed | prelaunchRejected => simp only [outcome]; exact pure_apply _ t
    | commandFailed code diagnostic =>
      have guard := rejected evidence code diagnostic rfl outcome
      simp only [outcome, guard, Bool.false_eq_true, ite_false]
      exact pure_apply _ t
  unfold run
  exact bind_ok.mpr ⟨_, _, inspection, pure_apply _ t⟩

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
  apply bind_error.mpr (.inl ?_)
  unfold inspect
  refine bind_error.mpr (.inr ⟨_, a, confirmed, ?_⟩)
  simp only [ite_true, prepared]
  refine bind_error.mpr (.inr ⟨_, b, absent, ?_⟩)
  refine bind_error.mpr (.inr ⟨_, c, pending, ?_⟩)
  simp only [dite_eq_left exact]
  exact bind_error.mpr (.inl seen)

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
