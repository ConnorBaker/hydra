module

public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry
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

end

variable {id : JournalAuthority.Id} {decode : ExecutionDecoder}
  {store : ResourceReservation.Store} {route : Protected E id}
  {q : Seal → IO Bool} {i : Intent} {authorize : Intent → Seal → Bool}
  {transfer : Transfer} {s t : Token} {n : Authorized.Assignment}

/-- A successful fresh transfer calls the provider on exactly the proposal
obtained from inspection. The caller still needs a correct implementation
of the atomic transaction and continuity of the accepted premises. -/
public theorem transferred
    (ran : run decode store route q i authorize transfer s = .ok (.transferred n) t) :
    n = i.assignment.succ ∧ ∃ evidence next u,
      inspect decode store route q i authorize s = .ok (.proposed evidence next) u ∧
      authorize i evidence = true ∧ next.key = i.old.key ∧ next.operation = i.nextOperation ∧
      next.request.expected = some i.assignment ∧
      transfer i.old i.assignment next u = .ok true t := by
  unfold run at ran
  obtain ⟨result, u, seen, ran⟩ := bind_ok.mp ran
  cases result with
  | proposed evidence next =>
    obtain ⟨_, _, encoded, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, allowed, _⟩ := proposed seen
    obtain ⟨success, v, applied, ran⟩ := bind_ok.mp ran
    cases success with
    | false =>
      have ran : (pure Result.refused : IO Result) v = .ok (.transferred n) t := by
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        exact ran
      rw [pure_apply] at ran; cases ran
    | true =>
      simp only [↓reduceIte] at ran
      rw [pure_apply] at ran; cases ran
      exact ⟨rfl, evidence, i.call encoded, u, seen, allowed, rfl, rfl, rfl, applied⟩
  | refused =>
    have ran : (pure Result.refused : IO Result) u = .ok (.transferred n) t := ran
    rw [pure_apply] at ran; cases ran
  | recorded assignment =>
    have ran : (pure (Result.recorded assignment) : IO Result) u = .ok (.transferred n) t := ran
    rw [pure_apply] at ran; cases ran

/-- Replaying an observed grant never invokes the turnover callback and
preserves the final observation state. -/
public theorem recorded
    (seen : inspect decode store route q i authorize s = .ok (.recorded n) t) :
    run decode store route q i authorize transfer s = .ok (.recorded n) t := by
  unfold run
  exact bind_ok.mpr ⟨_, _, seen, pure_apply _ t⟩

/-- Returning to the same grant operations and assignment after a lost
reply needs only the two exact receipt observations. It does not require
ownership of either charge or another call to the journal. -/
public theorem replay {prior next : Descriptor} {encoded : String} {u : Token}
    (confirmed : NamedCapacity.confirm store (.bound route) i.old s = .ok (.ok (prior, i.assignment)) u)
    (prepared : i.successor prior = .ok (next, encoded))
    (receipt : store.authority.lookupGrantReceipt i.old.key i.nextOperation (i.call encoded).request u =
      .ok (some (.recorded (.granted i.assignment.succ))) t) :
    run decode store route q i authorize transfer s = .ok (.recorded i.assignment.succ) t := by
  apply recorded
  unfold inspect
  refine bind_ok.mpr ⟨_, _, confirmed, ?_⟩
  simp only [ite_true, prepared]
  refine bind_ok.mpr ⟨_, _, receipt, ?_⟩
  simp only [↓reduceIte]
  exact pure_apply _ t

/-- Operation names can recur at another request. A journal excludes both
the exact invocation-attempt pair and reuse of a producer token, even if
the former owner has already released its charge. -/
public theorem available_iff (owners : List (GrantCall × Descriptor)) (next : GrantCall)
    (work : Descriptor) :
    available owners next work = true ↔
      ∀ other prior, (other, prior) ∈ owners →
        (other.key, other.operation) ≠ (next.key, next.operation) ∧
        (prior.authority = work.authority →
          prior.attempt ≠ work.attempt ∧ prior.operation ≠ work.operation) := by
  simp [available, collision, List.all_eq_true, ← imp_iff_not_or]

/-- Provider obligation at the comparison inside this transfer, not at
the earlier journal read. Supply the reservation inventory at that cut.
A postulated empty list does not establish coverage of any writer. -/
@[expose] public def Guarded (transfer : Transfer)
    (inventory : Token → Token → List (GrantCall × Descriptor)) : Prop :=
  ∀ old assignment next u v, transfer old assignment next u = .ok true v →
    ∃ work, NamedCapacity.interpret next.request.descriptor = .ok work ∧
      available (inventory u v) next work = true

/-- A fresh result excludes a collision with every owner covered by the
guard. Include a concurrent winner even if no Start has reached its journal.
An unobserved writer requires separate coordination. -/
public theorem transferred_excludes
    (ran : run decode store route q i authorize transfer s = .ok (.transferred n) t)
    {inventory : Token → Token → List (GrantCall × Descriptor)}
    (guarded : Guarded transfer inventory) :
    ∃ evidence next work u,
      inspect decode store route q i authorize s = .ok (.proposed evidence next) u ∧
      transfer i.old i.assignment next u = .ok true t ∧
      NamedCapacity.interpret next.request.descriptor = .ok work ∧
      ∀ other prior, (other, prior) ∈ inventory u t →
        (other.key, other.operation) ≠ (i.old.key, i.nextOperation) ∧
        (prior.authority = work.authority →
          prior.attempt ≠ work.attempt ∧ prior.operation ≠ work.operation) := by
  obtain ⟨_, evidence, next, u, inspected, _, key, operation, _, applied⟩ := transferred ran
  obtain ⟨work, decoded, free⟩ := guarded _ _ _ _ _ applied
  refine ⟨evidence, next, work, u, inspected, applied, decoded, ?_⟩
  rw [← key, ← operation]
  exact (available_iff _ _ _).mp free

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
