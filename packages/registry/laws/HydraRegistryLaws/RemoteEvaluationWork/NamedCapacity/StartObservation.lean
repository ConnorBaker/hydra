module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
import HydraFoundation.EST
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all Init.System.IO
import all Init.System.ST

/-! Identify the protected Start call made after rechecking the
original grant and dispatch, including when its answer is uncertain. -/

namespace Hydra.Controller.RemoteEvaluationWork

open Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Store)
open Hydra.Completion.Authorized (Assignment)
local notation "Token" => ST.Internal.Void IO.RealWorld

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

/-- Both Begin variants check the interpreted descriptor
and current dispatch even when the protected Start returned an error. -/
private theorem beginUsing_sent {interpret : DescriptorInterpreter} {result : Except e Profiles.Admission}
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : beginUsing interpret store (.bound route) call s = .ok (result.mapError Error.start) t) :
    ∃ n answer, Sent store route call work n answer s t ∧
      answer.map JournalAuthority.Receipt.value = result := by
  unfold beginUsing checkedUsing at ran
  simp only [decoded, Endpoint.check, Endpoint.claimant] at ran
  obtain ⟨checked, u, check, body⟩ := EST.bind_ok.mp ran
  obtain ⟨_, _, first, rest⟩ := EST.bind_ok.mp check
  cases first
  by_cases authority : work.authority = id.val
  case neg => simp only [authority, ↓reduceDIte] at rest; cases rest; cases result <;> cases body
  simp only [authority, ↓reduceDIte, Option.pure_def] at rest
  by_cases claimant : call.request.claimant = route.claimant
  case neg => simp [claimant] at rest; cases rest; cases result <;> cases body
  simp [claimant] at rest
  obtain ⟨receipt, v, lookup, post⟩ := EST.bind_ok.mp rest
  rcases receipt with _ | ⟨⟨⟨assignment⟩ | _⟩ | _ | _⟩ <;> try (cases post; cases result <;> cases body)
  cases post
  obtain ⟨_, _, known, run⟩ := EST.bind_ok.mp body
  cases known
  obtain ⟨selected, w, dispatch, finish⟩ := EST.bind_ok.mp run
  obtain _ | dispatchValue := selected
  · cases result <;> cases finish
  obtain ⟨op, who, n, descriptor⟩ := dispatchValue
  change (if op == call.operation && who == route.claimant && n == assignment && descriptor == call.request.descriptor then
      (do return (← (Checked.bound route authority).start).mapError Error.start)
    else (pure (.error .notDispatched) : IO (Except (Error e) Profiles.Admission))) w = _ at finish
  split at finish
  case isFalse => cases result <;> cases finish
  rename_i matched
  simp only [Bool.and_eq_true, beq_iff_eq] at matched
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := matched
  obtain ⟨answer, z, routeCall, ret⟩ := EST.bind_ok.mp finish
  unfold Checked.start at routeCall
  obtain ⟨raw, x, protectedCall, done⟩ := EST.bind_ok.mp routeCall
  cases done
  have doneAt : z = t := (EST.Out.ok.inj ret).2
  subst z
  have mapped : raw.map JournalAuthority.Receipt.value = result := by
    cases raw <;> cases result <;> cases ret <;> rfl
  refine ⟨_, raw, ⟨authority, claimant, _, w, lookup, ?_, protectedCall⟩, mapped⟩
  rwa [claimant]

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
