module

public import HydraQueue.NamedEvaluationConsumer
public import HydraAdmission.RemoteEvaluationWork.Quiescence
public import HydraNixReportApi.ExecutionPolicy
import all HydraQueue.NamedEvaluationConsumer
import all HydraAdmission.RemoteEvaluationWork.Quiescence
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraAdmission.RemoteEvaluationWork
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationApi.ExecutionEvidence
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

namespace Hydra.Controller.NamedEvaluationConsumer

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A protected direct success alone takes the waiting branch. This visit
returns at the seal observation, without calling either settlement port. -/
public theorem direct_waits {id : JournalAuthority.Id} {route : Protected ε id}
    {store : ResourceReservation.Store} {call : GrantCall} {assignment : Authorized.Assignment}
    {work : Descriptor} {decode : ExecutionDecoder} {profile : Lean.Json} {s u t : Token} {n join}
    (decoded : NamedCapacity.interpret call.request.descriptor = .ok work)
    (same : work.authority = id.val) (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u)
    (read : observeSeal decode (.bound route same) call assignment u =
      .ok (.ok (some ⟨call, assignment, work, ⟨n, .completed⟩, join⟩)) t)
    (binding : Lean.Json.parse work.profileBinding = .ok profile)
    (direct : ExecutionPolicy.requiresJoin (profile.getObjVal? "bindingDescriptor").toOption = .ok false) :
    advance decode store (.bound route) call assignment (·.quiescent false) false s = .ok () t := by
  let evidence : Seal := ⟨call, assignment, work, ⟨n, .completed⟩, join⟩
  have checked : checkedUsing NamedCapacity.interpret store.authority (.bound route) call s =
      .ok (.ok ⟨work, .bound route same, assignment⟩) u := by
    unfold checkedUsing
    simp only [decoded, Endpoint.check, Endpoint.claimant]
    erw [Hydra.EST.bind_of_ok _ (show (pure work : IO _) s = .ok work s from rfl)]
    simp [same, claimant]
    erw [Hydra.EST.bind_of_ok _ receipt]
    rfl
  have waiting : evidence.quiescent false t = .ok false t := by
    unfold Seal.quiescent
    dsimp only [evidence]
    rw [binding]
    erw [Hydra.EST.bind_of_ok _ (show IO.ofExcept (Except.ok (ε := String) profile) t = .ok profile t from rfl)]
    rw [direct]
    rfl
  have stalled : NamedCapacity.settleSuperseded decode store (.bound route) call assignment
      (·.quiescent false) false s = .ok (.ok (.awaitingQuiescence evidence)) t := by
    unfold NamedCapacity.settleSuperseded NamedCapacity.settleSupersededWithPolicy
    erw [Hydra.EST.bind_of_ok _ checked]
    dsimp only
    erw [Hydra.EST.bind_of_ok _ (show (pure _ : IO ((j : Descriptor) × Checked ε j × Authorized.Assignment)) u =
      .ok _ u from rfl)]
    simp only [beq_self_eq_true, ↓reduceIte]
    erw [Hydra.EST.bind_of_ok _ read]
    dsimp only
    rw [ite_eq_right (show ¬(IetsJournal.TerminalOutcome.completed == Prelaunch.outcome) = true by decide)]
    unfold settleSeal
    erw [Hydra.EST.bind_apply, Hydra.EST.bind_of_ok _ waiting]
    rfl
  unfold advance advanceWithPolicy
  erw [Hydra.EST.bind_of_ok _ stalled]
  rfl

end Hydra.Controller.NamedEvaluationConsumer
