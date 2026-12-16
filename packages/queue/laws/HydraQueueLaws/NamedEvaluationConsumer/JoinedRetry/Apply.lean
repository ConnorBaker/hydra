module

public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator

local notation "Token" => ST.Internal.Void IO.RealWorld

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
  obtain ⟨result, u, seen, ran⟩ := EST.bind_ok.mp ran
  cases result with
  | proposed evidence next =>
    obtain ⟨_, _, encoded, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, allowed, _⟩ := proposed seen
    obtain ⟨success, v, applied, ran⟩ := EST.bind_ok.mp ran
    cases success <;> cases ran
    exact ⟨rfl, evidence, i.call encoded, u, seen, allowed, rfl, rfl, rfl, applied⟩
  | _ => cases ran

/-- Replaying an observed grant never invokes the turnover callback and
preserves the final observation state. -/
public theorem recorded
    (seen : inspect decode store route q i authorize s = .ok (.recorded n) t) :
    run decode store route q i authorize transfer s = .ok (.recorded n) t := by
  unfold run
  exact EST.bind_ok.mpr ⟨_, _, seen, rfl⟩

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
  refine EST.bind_ok.mpr ⟨_, _, confirmed, ?_⟩
  simp only [ite_true, prepared]
  refine EST.bind_ok.mpr ⟨_, _, receipt, ?_⟩
  simp
  rfl

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
