module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
import HydraFoundationProof.WP
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity

/-! Identify the protected Start call made after rechecking the
original grant and dispatch, including when its answer is uncertain. -/

namespace Hydra.Controller.RemoteEvaluationWork

open Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Store)
open Hydra.Completion.Authorized (Assignment)
open Hydra.WP Std.WP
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

/-- Both Begin variants check the interpreted descriptor
and current dispatch even when the protected Start returned an error. -/
private theorem beginUsing_sent {interpret : DescriptorInterpreter} {result : Except e Profiles.Admission}
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : beginUsing interpret store (.bound route) call s = .ok (result.mapError Error.start) t) :
    ∃ n answer, Sent store route call work n answer s t ∧
      answer.map JournalAuthority.Receipt.value = result := by
  unfold beginUsing checkedUsing at ran
  simp only [decoded, Endpoint.check, Endpoint.claimant] at ran
  obtain ⟨checked, u, check, body⟩ := bind_ok.mp ran
  obtain ⟨_, _, first, rest⟩ := bind_ok.mp check
  rw [pure_apply] at first
  cases first
  by_cases authority : work.authority = id.val
  case neg =>
    simp only [authority, ↓reduceDIte] at rest
    rw [pure_apply] at rest
    cases rest
    dsimp only at body
    rw [pure_apply] at body
    cases result <;> cases body
  simp only [authority, ↓reduceDIte, Option.pure_def] at rest
  by_cases claimant : call.request.claimant = route.claimant
  case neg =>
    simp [claimant] at rest
    rw [pure_apply] at rest
    cases rest
    dsimp only at body
    rw [pure_apply] at body
    cases result <;> cases body
  simp [claimant] at rest
  obtain ⟨receipt, v, lookup, post⟩ := bind_ok.mp rest
  rcases receipt with _ | ⟨⟨⟨assignment⟩ | _⟩ | _ | _⟩ <;>
    try (dsimp only at post; rw [pure_apply] at post; cases post; dsimp only at body; rw [pure_apply] at body; cases result <;> cases body)
  dsimp only at post
  rw [pure_apply] at post
  cases post
  obtain ⟨_, _, known, run⟩ := bind_ok.mp body
  rw [pure_apply] at known
  cases known
  obtain ⟨selected, w, dispatch, finish⟩ := bind_ok.mp run
  obtain _ | dispatchValue := selected
  · dsimp only at finish; rw [pure_apply] at finish; cases result <;> cases finish
  obtain ⟨op, who, n, descriptor⟩ := dispatchValue
  change (if op == call.operation && who == route.claimant && n == assignment && descriptor == call.request.descriptor then
      (do return (← (Checked.bound route authority).start).mapError Error.start)
    else (pure (.error .notDispatched) : IO (Except (Error e) Profiles.Admission))) w = _ at finish
  split at finish
  case isFalse => rw [pure_apply] at finish; cases result <;> cases finish
  rename_i matched
  simp only [Bool.and_eq_true, beq_iff_eq] at matched
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := matched
  obtain ⟨answer, z, routeCall, ret⟩ := bind_ok.mp finish
  unfold Checked.start at routeCall
  obtain ⟨raw, x, protectedCall, done⟩ := bind_ok.mp routeCall
  rw [pure_apply] at done
  cases done
  rw [pure_apply] at ret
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
