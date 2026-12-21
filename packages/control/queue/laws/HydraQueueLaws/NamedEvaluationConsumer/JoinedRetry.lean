module

public import HydraQueue.NamedEvaluationConsumer
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraAdmission.RemoteEvaluationWork.Quiescence
public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraFoundation.Config
public import HydraNixApi.ExecutionPolicy
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import HydraFoundationProof.WP
import all HydraQueue.NamedEvaluationConsumer
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
import all HydraAdmission.RemoteEvaluationWork.Quiescence
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraAdmission.RemoteEvaluationWork
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationApi.ExecutionEvidence
import all HydraAuthorityLaws.Execution.RequestResolution

namespace Hydra.Controller.NamedEvaluationConsumer

section Direct
open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork Hydra.WP Std.WP
set_option experimental.vcgen true

end Direct

namespace JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Exact reads along the proposing path, in execution order. Neither a
read of the old receipt nor the stamp establishes a current physical hold. -/
public theorem proposed {id : JournalAuthority.Id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {route : Protected E id} {q : Seal → IO Bool}
    {intent : Intent} {authorize : Intent → Seal → Bool} {evidence : Seal} {call : GrantCall} {s t : World}
    (ran : inspect decode store route q intent authorize s = .ok (.proposed evidence call) t) :
    ∃ (prior next : Descriptor) (encoded : String) (a b c d e : World), ∃ exact : prior.authority = id.val,
      NamedCapacity.confirm store (.bound route) intent.old s = .ok (.ok (prior, intent.assignment)) a ∧
      intent.successor prior = .ok (next, encoded) ∧ call = intent.call encoded ∧
      store.authority.lookupGrantReceipt call.key call.operation call.request a = .ok none b ∧
      store.authority.authority call.key b = .ok (.pending (some intent.assignment)) c ∧
      observeSeal decode (descriptor := prior) (.bound route exact) intent.old intent.assignment c = .ok (.ok (some evidence)) d ∧
      (∃ code diagnostic, evidence.terminal.outcome = .commandFailed code diagnostic) ∧
      evidence.joined.isSome = true ∧ authorize intent evidence = true ∧ q evidence d = .ok true e ∧
      route.reader.reader.readPage next.attempt 0 1 e = .ok .unknown t := by
  apply Triple.of_ok ran; unfold inspect; vcgen <;> try (exfalso; grind)
  subst_vars; obtain ⟨heq, hcall⟩ := Inspection.proposed.inj (by assumption : Inspection.proposed _ _ = Inspection.proposed evidence _)
  cases heq; rw [← hcall]
  have hjoin : evidence.joined.isSome = true ∧ authorize intent evidence = true := by
    simpa [Bool.and_eq_true] using (by assumption : (evidence.joined.isSome && authorize intent evidence) = true)
  exact ⟨_, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, rfl, ‹_›, ‹_›, ‹_›, ⟨_, _, ‹_›⟩, hjoin.1, hjoin.2, ‹_›, ‹_›⟩

open Hydra Hydra.RequestResolution

/-- The predecessor report retains the entire charged grant as provenance.
Its times must come from the provider. -/
@[expose] public def Intent.report (i : Intent) (input : Time) (started : Option Time) :
    Attempt UInt64 GrantCall Time :=
  ⟨i.old.key, i.old.request.claimant, i.assignment, i.old, input, started⟩

/-! ### Apply and refusal laws -/

variable {id : JournalAuthority.Id} {decode : ExecutionDecoder}
  {store : ResourceReservation.Store} {route : Protected E id}
  {q : Seal → IO Bool} {i : Intent} {authorize : Intent → Seal → Bool}
  {transfer : Transfer} {s t : World} {n : Authorized.Assignment}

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
  apply Triple.of_ok ran; unfold run; vcgen <;> try (exfalso; grind)
  · subst_vars; cases (Result.transferred.inj (by assumption)); rfl
  · subst_vars
    obtain ⟨_, _, encoded, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, allowed, _⟩ :=
      proposed (by assumption : inspect decode store route q i authorize s = .ok (.proposed _ _) _)
    exact ⟨_, i.call encoded, _, ‹_›, allowed, rfl, rfl, rfl, ‹_›⟩

/-- Replaying an observed grant never invokes the turnover callback and
preserves the final observation state. -/
public theorem recorded (seen : inspect decode store route q i authorize s = .ok (.recorded n) t) :
    run decode store route q i authorize transfer s = .ok (.recorded n) t := by
  apply Triple.ok_of; unfold run; vcgen <;> grind

/-- Returning to the same grant operations and assignment after a lost
reply needs only the two exact receipt observations. It does not require
ownership of either charge or another call to the journal. -/
public theorem replay {prior next : Descriptor} {encoded : String} {u : World}
    (confirmed : NamedCapacity.confirm store (.bound route) i.old s = .ok (.ok (prior, i.assignment)) u)
    (prepared : i.successor prior = .ok (next, encoded))
    (receipt : store.authority.lookupGrantReceipt i.old.key i.nextOperation (i.call encoded).request u =
      .ok (some (.recorded (.granted i.assignment.succ))) t) :
    run decode store route q i authorize transfer s = .ok (.recorded i.assignment.succ) t := by
  apply recorded; apply Triple.ok_of; unfold inspect; vcgen <;> dsimp +zetaDelta at * <;> grind [Intent.call]

end

/-- Provider obligation at the comparison inside this transfer, not at
the earlier journal read. Supply the reservation inventory at that cut.
A postulated empty list does not establish coverage of any writer. -/
@[expose] public def Guarded (transfer : Transfer)
    (inventory : World → World → List (GrantCall × Descriptor)) : Prop :=
  ∀ old assignment next u v, transfer old assignment next u = .ok true v →
    ∃ work, NamedCapacity.interpret next.request.descriptor = .ok work ∧ available (inventory u v) next work = true

/-- Pure trace events for `JoinedRetry.runM`. -/
public inductive TraceEvent where
  | confirm | lookupReceipt | authority | observeSeal | quiescent | unused | transfer
  deriving DecidableEq, Repr

/-- Pure execution trace for `JoinedRetry.runM`. -/
public abbrev Trace := List TraceEvent

/-- Pure `StateT Trace Id` instance for `JoinedRetry.runM`. -/
@[expose] public def traceApplyOps {authorityId : String} (confirm : Option (Descriptor × Authorized.Assignment))
    (receipt : Option GrantRecovery.Result) (authority : Authorized.Entry)
    (ev : Option Seal) (quiescent unused transfer : Bool) : Apply.Ops (StateT Trace Id) authorityId where
  inspect := {
    confirm := fun tr => (confirm, tr ++ [.confirm]), lookupReceipt := fun _ tr => (receipt, tr ++ [.lookupReceipt])
    authority := fun _ tr => (authority, tr ++ [.authority]), observeSeal := fun _ _ tr => (ev, tr ++ [.observeSeal])
    quiescent := fun _ tr => (quiescent, tr ++ [.quiescent]), unused := fun _ tr => (unused, tr ++ [.unused]) }
  transfer := fun _ _ _ tr => (transfer, tr ++ [.transfer])

end JoinedRetry

end Hydra.Controller.NamedEvaluationConsumer
