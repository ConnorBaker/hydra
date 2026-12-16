module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.StartObservation
public import HydraAdmission.RemoteEvaluationWork.Quiescence
public import HydraEvaluation.ManagedIets.Descriptor
import all HydraAdmission.RemoteEvaluationWork.Quiescence
import all HydraRegistry.EvaluationWork
import all HydraEvaluation.Prelaunch
import all HydraEvaluation.IetsJournal.Terminal
public import HydraEvaluation.IetsInventoryProfile
import all HydraEvaluation.IetsInventoryProfile
import all HydraEvaluation.IetsJournal.Reader
import HydraFoundation.EST
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all Init.System.IO
import all Init.System.ST

/-! Observe the scheduler settling a managed command after the protected
Start call. Sampling and logical termination do not discharge a hold. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity

open Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Store)
open Hydra.Completion.Authorized (Assignment)
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {e : Type} {id : JournalAuthority.Id} {route : Protected e id}
  {call : GrantCall} {work : Descriptor} {store : Store} {s t u v w : Token}
  {assignment : Assignment} {answer : Except e (JournalAuthority.Receipt id Profiles.Admission)}
  {profile : Lean.Json} {n : Nat} {outcome : IetsJournal.TerminalOutcome} {join : Option IetsJournal.ExecutionJoin}

private theorem recheck (sent : Sent store route call work assignment answer s t)
    (decoded : interpret call.request.descriptor = .ok work)
    (again : store.authority.lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted assignment))) v) :
    checkedUsing interpret store.authority (.bound route) call u =
      .ok (.ok ⟨work, .bound route sent.1, assignment⟩) v := by
  unfold checkedUsing
  simp only [decoded, Endpoint.check, Endpoint.claimant]
  erw [EST.bind_of_ok _ (show (pure work : IO _) u = .ok work u from rfl)]
  simp [sent.1, sent.2.1]
  erw [EST.bind_of_ok _ again]
  rfl

private theorem observed (same : work.authority = id.val)
    (ordinary : IetsInventoryProfile.ofBinding work.profileBinding = .ok none)
    {page}
    (read : Remote.pollFresh (IetsJournal.executionReader route.reader.reader)
      work.attempt work.source 0 none 1 v = .ok (.ok page) w)
    (marker : page.terminal = some ⟨n, outcome, join⟩) :
    observeSeal IetsInventoryProfile.executionDecoder (.bound route same) call assignment v =
      .ok (.ok (some ⟨call, assignment, work, ⟨n, outcome⟩, join⟩)) w := by
  let d : EvaluationWork.Descriptor ByteArray := ⟨work.attempt, work.source⟩
  have sealedPage : EvaluationWork.observe (IetsJournal.executionReader route.reader.reader) d v =
      .ok (.ok (.sealed ⟨d, n, outcome, join⟩)) w := by
    unfold EvaluationWork.observe
    erw [EST.bind_of_ok _ read]
    simp [Except.map, marker]
    rfl
  simp only [observeSeal, observeWith, executionAdapter, IetsInventoryProfile.executionDecoder, ordinary, Checked.reader]
  unfold IetsJournal.executionReader IetsJournal.readWith at sealedPage
  erw [EST.bind_of_ok _ sealedPage]
  rfl

private theorem managed (profileRead : Lean.Json.parse work.profileBinding = .ok profile)
    (policy : ManagedIets.enabled (profile.getObjVal? "bindingDescriptor").toOption = .ok true)
    (command : ∀ reason, outcome ≠ .prelaunchRejected reason)
    (direct : Bool) :
    Seal.quiescent ⟨call, assignment, work, ⟨n, outcome⟩, join⟩ direct w = .ok join.isSome w := by
  unfold Seal.quiescent
  simp only [profileRead]
  erw [EST.bind_of_ok _ (show IO.ofExcept (Except.ok (ε := String) profile) w = .ok profile w from rfl)]
  rw [policy]
  cases outcome with
  | prelaunchRejected reason => exact (command reason rfl).elim
  | completed => rfl
  | commandFailed _ _ => rfl

/-- A delayed or lost Start answer permits a new observation of the exact
receipt and an attributed first page. For an ordinary managed command,
even a trusted direct-success route must wait for the manager join.
With it, resolution precedes release of precisely the original hold. -/
public theorem Sent.command (sent : Sent store route call work assignment answer s t)
    (decoded : interpret call.request.descriptor = .ok work)
    (ordinary : IetsInventoryProfile.ofBinding work.profileBinding = .ok none)
    (profileRead : Lean.Json.parse work.profileBinding = .ok profile)
    (policy : ManagedIets.enabled (profile.getObjVal? "bindingDescriptor").toOption = .ok true)
    (again : store.authority.lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted assignment))) v)
    {page}
    (read : Remote.pollFresh (IetsJournal.executionReader route.reader.reader)
      work.attempt work.source 0 none 1 v = .ok (.ok page) w)
    (marker : page.terminal = some ⟨n, outcome, join⟩)
    (command : ∀ reason, outcome ≠ .prelaunchRejected reason)
    (direct fence : Bool) :
    let evidence : Seal := ⟨call, assignment, work, ⟨n, outcome⟩, join⟩
    let proposal : Hydra.Completion.Outcome := match (generalizing := false) outcome with
      | .completed => .succeeded
      | .commandFailed .. | .prelaunchRejected .. => .failed
    settleSuperseded IetsInventoryProfile.executionDecoder store (.bound route) call assignment (·.quiescent direct) fence u =
      if join.isSome then
        (do
          let decision ← store.authority.resolve call.key call.request.claimant assignment proposal
          let released ← store.authority.release call.key assignment
          return .ok (.settled evidence decision released) : IO (Except (Error e) Settlement)) w
      else .ok (.ok (.awaitingQuiescence evidence)) w := by
  intro evidence proposal
  unfold settleSuperseded
  erw [EST.bind_of_ok _ (recheck sent decoded again)]
  dsimp only
  erw [EST.bind_of_ok _ (show (pure _ : IO ((j : Descriptor) × Checked e j × Assignment)) v = .ok _ v from rfl)]
  simp only [beq_self_eq_true, ↓reduceIte]
  erw [EST.bind_of_ok _ (observed (call := call) (assignment := assignment) sent.1 ordinary read marker)]
  dsimp only
  have ne : ¬(outcome == Prelaunch.outcome) = true := by
    cases outcome with
    | prelaunchRejected reason => exact (command reason rfl).elim
    | completed => decide
    | commandFailed _ _ => intro h; cases h
  rw [ite_eq_right ne]
  unfold settleSeal
  erw [EST.bind_apply]
  erw [EST.bind_of_ok _ (managed (call := call) (assignment := assignment)
    (join := join) (n := n) profileRead policy command direct)]
  by_cases joined : join.isSome = true
  · simp only [joined, ↓reduceIte]
    erw [EST.bind_apply, EST.bind_apply]
    cases h : store.authority.resolve call.key call.request.claimant assignment proposal w with
    | error => erw [h]
    | ok decision z =>
      erw [h]
      dsimp only
      erw [EST.bind_apply, EST.bind_apply]
      cases store.authority.release call.key assignment z <;> rfl
  · simp only [joined]
    rfl

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity
