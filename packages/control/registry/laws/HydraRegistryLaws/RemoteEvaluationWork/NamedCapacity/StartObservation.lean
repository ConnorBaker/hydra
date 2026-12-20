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
  have lift_err_absurd {α : Type} {x : IO α} {err : Error e} {u v : Token}
      (h : (ExceptT.lift x : ExceptT (Error e) IO α).run u = .ok (.error err) v) : False := by
    rw [ExceptT.run_lift, map_eq_pure_bind] at h
    obtain ⟨_, _, _, hp⟩ := bind_ok.mp h
    cases (EIO.pure_ok hp).1
  have throw_not_start {α : Type} (err : Error e) (ne : ∀ a : e, err ≠ .start a)
      {a : e} {u v : Token}
      (h : (throw err : ExceptT (Error e) IO α).run u = .ok (.error (.start a)) v) : False := by
    change (pure (Except.error err) : IO _) u = _ at h
    exact ne a (Except.error.inj (EIO.pure_ok h).1)
  unfold beginUsing at ran
  rw [ExceptT.run_bind] at ran
  obtain ⟨chkRes, u, hchk, body⟩ := bind_ok.mp ran
  cases chkRes with
  | error cerr =>
    obtain ⟨herr, rfl⟩ := EIO.pure_ok body
    cases result with
    | ok => cases herr
    | error a =>
      have herr' : cerr = Error.start a := Except.error.inj herr
      subst herr'
      unfold checkedUsing at hchk
      simp only [decoded, Endpoint.check, Endpoint.claimant] at hchk
      rw [ExceptT.run_bind] at hchk
      obtain ⟨_, _, first, rest⟩ := bind_ok.mp hchk
      obtain ⟨hw, rfl⟩ := EIO.pure_ok first
      cases hw
      by_cases authority : work.authority = id.val
      case neg =>
        simp only [authority, ↓reduceDIte] at rest
        cases (EIO.pure_ok rest).1
      simp only [authority, ↓reduceDIte, Option.pure_def] at rest
      by_cases claimant : call.request.claimant = route.claimant
      case neg =>
        simp [claimant] at rest
        cases (EIO.pure_ok rest).1
      simp only [claimant, beq_self_eq_true, ↓reduceIte] at rest
      rw [ExceptT.run_bind] at rest
      obtain ⟨recRes, v, hlookup, post⟩ := bind_ok.mp rest
      cases recRes with
      | error rerr =>
        obtain ⟨hre, _⟩ := EIO.pure_ok post
        have hre' : rerr = Error.start a := Except.error.inj hre
        subst hre'
        exact False.elim (lift_err_absurd hlookup)
      | ok receipt =>
        dsimp only at post
        rcases receipt with _ | ⟨⟨⟨assignment⟩ | _⟩ | _ | _⟩
        · exact False.elim (throw_not_start .unconfirmedGrant (fun _ h => by cases h) post)
        · cases (EIO.pure_ok post).1
        · exact False.elim (throw_not_start .unconfirmedGrant (fun _ h => by cases h) post)
        · exact False.elim (throw_not_start .unconfirmedGrant (fun _ h => by cases h) post)
        · exact False.elim (throw_not_start .unconfirmedGrant (fun _ h => by cases h) post)
  | ok checkedTuple =>
    unfold checkedUsing at hchk
    simp only [decoded, Endpoint.check, Endpoint.claimant] at hchk
    obtain ⟨_, _, first, rest⟩ := Hydra.WP.ExceptT.bind_ok hchk
    obtain ⟨hwork, rfl⟩ := EIO.pure_ok first
    cases hwork
    by_cases authority : work.authority = id.val
    case neg =>
      simp only [authority, ↓reduceDIte] at rest
      change (pure (Except.error _) : IO _) s = _ at rest
      cases (EIO.pure_ok rest).1
    simp only [authority, ↓reduceDIte, Option.pure_def] at rest
    by_cases claimant : call.request.claimant = route.claimant
    case neg =>
      simp [claimant] at rest
      cases (EIO.pure_ok rest).1
    simp only [claimant, beq_self_eq_true, ↓reduceIte] at rest
    obtain ⟨receipt, v, hlookup, post⟩ := Hydra.WP.ExceptT.bind_ok rest
    have lookup := Hydra.WP.ExceptT.lift_ok_iff.mp hlookup
    rcases receipt with _ | ⟨⟨⟨assignment⟩ | _⟩ | _ | _⟩ <;>
      try (dsimp only at post; change (pure (Except.error _) : IO _) v = _ at post; cases (EIO.pure_ok post).1)
    dsimp only at post
    obtain ⟨htup, rfl⟩ := EIO.pure_ok post
    cases htup
    dsimp only [ExceptT.bindCont] at body
    rw [ExceptT.run_bind] at body
    obtain ⟨selRes, w, hdisp, run⟩ := bind_ok.mp body
    cases selRes with
    | error => exact False.elim (lift_err_absurd hdisp)
    | ok selected =>
      have dispatch := Hydra.WP.ExceptT.lift_ok_iff.mp hdisp
      obtain _ | dispatchValue := selected
      · cases result with
        | ok => cases (EIO.pure_ok run).1
        | error _ => exact False.elim (throw_not_start .notDispatched (fun _ h => by cases h) run)
      obtain ⟨op, who, n, descriptor⟩ := dispatchValue
      dsimp only at run
      split at run
      case isFalse =>
        rw [ExceptT.run_bind] at run
        obtain ⟨res, w', hthrow, right⟩ := bind_ok.mp run
        cases res with
        | ok =>
          change (pure (Except.error Error.notDispatched) : IO _) w = _ at hthrow
          cases (EIO.pure_ok hthrow).1
        | error e' =>
          change (pure (Except.error Error.notDispatched) : IO _) w = _ at hthrow
          obtain ⟨he', _⟩ := EIO.pure_ok hthrow
          cases he'
          obtain ⟨hfin, _⟩ := EIO.pure_ok right
          cases result <;> cases hfin
      rename_i matched
      dsimp only [ExceptT.run_mk] at run
      simp only [Bool.and_eq_true, beq_iff_eq] at matched
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := matched
      unfold Checked.start at run
      obtain ⟨answer, z, routeCall, ret⟩ := bind_ok.mp run
      obtain ⟨raw, z', protectedCall, done⟩ := bind_ok.mp routeCall
      obtain ⟨hdone, rfl⟩ := EIO.pure_ok done
      cases hdone
      obtain ⟨hres, rfl⟩ := EIO.pure_ok ret
      have mapped : raw.map JournalAuthority.Receipt.value = result := by
        cases raw <;> cases result <;> cases hres <;> rfl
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
