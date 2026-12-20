module

public import HydraQueue.NamedEvaluationConsumer
public import HydraAdmission.RemoteEvaluationWork.Quiescence
public import HydraFoundation.Config
public import HydraNixApi.ExecutionPolicy
import all HydraQueue.NamedEvaluationConsumer
import all HydraAdmission.RemoteEvaluationWork.Quiescence
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraAdmission.RemoteEvaluationWork
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationApi.ExecutionEvidence
import HydraFoundationProof.WP

namespace Hydra.Controller.NamedEvaluationConsumer

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_apply {ε α β : Type} (x : EIO ε α) (f : α → EIO ε β) (s : Token) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  cases hx : x s with
  | ok a u => exact EIO.bind_of_ok _ hx
  | error e u => exact EIO.bind_of_error _ hx

private theorem ofExcept_ok {ε α : Type} [ToString ε] (a : α) (s : Token) :
    IO.ofExcept (Except.ok (ε := ε) a) s = .ok a s := by
  apply Triple.ok_of
  vcgen <;> grind

end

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
    {descriptor : Option Lean.Json}
    (parsed : Hydra.Config.decodeObj profile (Hydra.Config.optField · "bindingDescriptor") = .ok descriptor)
    (direct : ExecutionPolicy.requiresJoin descriptor = .ok false) :
    advance decode store (.bound route) call assignment (·.quiescent false) false s = .ok () t := by
  let evidence : Seal := ⟨call, assignment, work, ⟨n, .completed⟩, join⟩
  have checked : checkedUsing NamedCapacity.interpret store.authority (.bound route) call s =
      .ok (.ok ⟨work, .bound route same, assignment⟩) u := by
    unfold checkedUsing
    simp only [decoded]
    refine Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨work, s, pure_apply _ s, ?_⟩
    simp only [Endpoint.check, Endpoint.claimant, same, ↓reduceDIte, claimant,
      beq_self_eq_true, ↓reduceIte]
    refine Hydra.WP.ExceptT.bind_ok_iff.mpr
      ⟨some (GrantRecovery.Result.recorded (GrantRecovery.Receipt.granted assignment)), u,
        Hydra.WP.ExceptT.lift_ok_iff.mpr receipt, ?_⟩
    exact pure_apply _ u
  have waiting : evidence.quiescent false t = .ok false t := by
    unfold Seal.quiescent
    dsimp only [evidence]
    rw [binding]
    erw [EIO.bind_of_ok _ (ofExcept_ok profile t)]
    rw [parsed]
    erw [EIO.bind_of_ok _ (ofExcept_ok descriptor t)]
    rw [direct]
    erw [EIO.bind_of_ok _ (ofExcept_ok false t)]
    exact pure_apply false t
  have stalled : NamedCapacity.settleSuperseded decode store (.bound route) call assignment
      (·.quiescent false) false s = .ok (.ok (.awaitingQuiescence evidence)) t := by
    unfold NamedCapacity.settleSuperseded NamedCapacity.settleSupersededWithPolicy
    refine Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨⟨work, .bound route same, assignment⟩, u, checked, ?_⟩
    dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    refine Hydra.WP.ExceptT.bind_ok_iff.mpr
      ⟨.ok (some evidence), t, Hydra.WP.ExceptT.lift_ok_iff.mpr read, ?_⟩
    dsimp only
    rw [ite_eq_right (show ¬(IetsJournal.TerminalOutcome.completed == Prelaunch.outcome) = true by decide)]
    refine Hydra.WP.ExceptT.lift_ok_iff.mpr ?_
    change settleSeal _ _ _ _ t = _
    unfold settleSeal
    erw [bind_apply]
    dsimp only
    rw [waiting]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact pure_apply _ t
  unfold advance advanceWithPolicy
  erw [EIO.bind_of_ok _ stalled]
  exact pure_apply () t

end Hydra.Controller.NamedEvaluationConsumer
