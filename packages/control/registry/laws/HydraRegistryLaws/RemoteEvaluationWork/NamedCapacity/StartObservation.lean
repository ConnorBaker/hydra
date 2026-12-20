module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraFoundationProof.WP
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity

/-! Identify the protected Start call made after rechecking the
original grant and dispatch, including when its answer is uncertain. -/

namespace Hydra.Controller.RemoteEvaluationWork

open Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Store)
open Hydra.Completion.Authorized (Assignment)
open Hydra.WP
local notation "Token" => World

variable {e : Type} {id : JournalAuthority.Id} {route : Protected e id}
  {call : GrantCall} {work : Descriptor} {store : Hydra.Completion.ReservedStore} {s t : Token}

/-- The submitted work is indexed by the same identity as the protected reply.
The receipt lookup and dispatch check are successive observations. -/
@[expose] public def Sent (store : Hydra.Completion.ReservedStore) (route : Protected e id) (call : GrantCall)
    (work : Descriptor) (assignment : Assignment)
    (answer : Except e (JournalAuthority.Receipt id Profiles.Admission)) (s t : Token) : Prop :=
  work.authority = id.val ∧ call.request.claimant = route.claimant ∧
  ∃ u v, store.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u ∧
    store.dispatch call.key u =
      .ok (some ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩) v ∧
    route.start ⟨work.attempt, work.profile⟩ work.profileBinding.toUTF8 work.operation v =
      .ok answer t

private theorem beginUsing_sent {interpret : DescriptorInterpreter} {result : Except e Profiles.Admission}
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : beginUsing interpret store (.bound route) call s = .ok (result.mapError Error.start) t) :
    ∃ n answer, Sent store route call work n answer s t ∧
      answer.map JournalAuthority.Receipt.value = result := by
  unfold beginUsing at ran
  dsimp only [Except.mapError] at ran
  by_cases auth : work.authority = id.val <;> by_cases claim : call.request.claimant = route.claimant
  · set_option experimental.vcgen true in
    cases result with
    | ok val =>
      apply Triple.of_ExceptT_ok (x := _) ran
      unfold checkedUsing Checked.start
      simp only [decoded, Endpoint.check, Endpoint.claimant, Option.pure_def]
      vcgen; simp_all
      apply Triple.of_ExceptT_ok (α := (w : Descriptor) × Checked e w × Assignment) ‹_›
      vcgen; simp_all
      cases (‹_› : (⟨work, _⟩ : (w : Descriptor) × Checked e w × Assignment) = _)
      apply Triple.of_ok (α := Except (Error e) Profiles.Admission) ‹_›
      vcgen; simp_all [Sent]
      cases ‹Completion.GrantRecovery.Dispatch UInt64 UInt64 String›
      cases ‹Except e (JournalAuthority.Receipt id Profiles.Admission)› <;> simp_all [Except.map]
    | error err =>
      apply Triple.of_ExceptT_error (x := _) ran
      unfold checkedUsing Checked.start
      simp only [decoded, Endpoint.check, Endpoint.claimant, Option.pure_def]
      vcgen; all_goals simp_all
      · apply Triple.of_ExceptT_ok (α := (w : Descriptor) × Checked e w × Assignment) ‹_›
        vcgen; simp_all
        cases (‹_› : (⟨work, _⟩ : (w : Descriptor) × Checked e w × Assignment) = _)
        apply Triple.of_ok (α := Except (Error e) Profiles.Admission) ‹_›
        vcgen; simp_all [Sent]
        cases ‹Completion.GrantRecovery.Dispatch UInt64 UInt64 String›
        cases ‹Except e (JournalAuthority.Receipt id Profiles.Admission)› <;> simp_all [Except.map]
      · apply Triple.of_ExceptT_error (α := (w : Descriptor) × Checked e w × Assignment) ‹_›
        vcgen; simp_all
  all_goals
    set_option experimental.vcgen true in
    cases result with
    | ok val =>
      apply Triple.of_ExceptT_ok (x := _) ran
      unfold checkedUsing Checked.start
      simp only [decoded, Endpoint.check, Endpoint.claimant, Option.pure_def]
      vcgen; simp_all [EIO.pure_ok_iff]
    | error err =>
      apply Triple.of_ExceptT_error (x := _) ran
      unfold checkedUsing Checked.start
      simp only [decoded, Endpoint.check, Endpoint.claimant, Option.pure_def]
      vcgen; all_goals simp_all [EIO.pure_ok_iff]

/-- A direct protected Start follows an exact grant lookup and dispatch. -/
public theorem begin_sent {result : Except e Profiles.Admission}
    (decoded : Descriptor.decode call.request.descriptor = .ok work)
    (ran : begin store (.bound route) call s = .ok (result.mapError Error.start) t) :
    ∃ n answer, Sent store route call work n answer s t ∧
      answer.map JournalAuthority.Receipt.value = result :=
  beginUsing_sent decoded ran

namespace NamedCapacity

/-- The same observations on the named pool's underlying grant authority. -/
public abbrev Sent (pool : Store) (route : Protected e id) (call : GrantCall)
    (work : Descriptor) (assignment : Assignment)
    (answer : Except e (JournalAuthority.Receipt id Profiles.Admission)) (s t : Token) :=
  RemoteEvaluationWork.Sent pool.authority route call work assignment answer s t

/-- Named capacity interprets the charged wrapper before checking dispatch. -/
public theorem begin_sent {pool : Store} {result : Except e Profiles.Admission}
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : begin pool (.bound route) call s = .ok (result.mapError Error.start) t) :
    ∃ n answer, Sent pool route call work n answer s t ∧
      answer.map JournalAuthority.Receipt.value = result :=
  beginUsing_sent decoded ran

end NamedCapacity
end Hydra.Controller.RemoteEvaluationWork
