module

public import HydraEvaluationNixCache.Profiles
import all HydraEvaluationNixCache.Profiles
import HydraFoundationProof.WP
public import HydraEvaluationNixCacheLaws.Profiles

namespace Hydra.Evaluator.Profiles.Service
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro
  apply Exists.intro
  constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : Token}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {b : α} {s t : Token}
    (h : IO.ofExcept x s = .ok b t) : x = .ok b ∧ s = t := by
  cases x with
  | error e =>
    exfalso
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen
    contradiction
  | ok a =>
    have ⟨h1, h2⟩ : a = b ∧ s = t := by
      apply Triple.of_ok h
      set_option experimental.vcgen true in vcgen
      · rename_i _ heq _ _; cases heq; assumption
      · assumption
    exact ⟨congrArg Except.ok h1, h2⟩

variable {service : Service} {request : Request} {binding operation : ByteArray} {s t : Token}

private theorem classify {result : Except Refusal Admission}
    (run : service.start request (some binding) (some operation) s = .ok result t) :
    (∀ a, result = .ok a → service.profileBinding? request.profile = .ok (some binding)) ∧
    (result = .error .unknownProfile → service.profileBinding? request.profile = .ok none ∧ s = t) ∧
    (result = .error .bindingMismatch → service.profileBinding? request.profile ≠ .ok (some binding)) := by
  unfold Service.start at run
  cases chosen : service.profiles[request.profile]? with
  | none =>
    rw [chosen] at run
    dsimp only at run
    obtain ⟨rfl, rfl⟩ := eio_pure_ok run
    simp [Service.profileBinding?, chosen]
    rfl
  | some profile =>
    simp [chosen] at run
    obtain ⟨⟨alternate, actual⟩, u, launch, submit⟩ := eio_bind_ok run
    obtain ⟨launchEq, rfl⟩ := io_ofExcept_ok launch
    simp only at submit
    split at submit
    case isFalse =>
      rename_i different
      obtain ⟨rfl, _⟩ := eio_pure_ok submit
      simp [Service.profileBinding?, chosen, launchEq, Ne.symm different]
    rename_i matched
    subst actual
    refine ⟨fun _ _ => by simp [Service.profileBinding?, chosen, launchEq], ?_⟩
    split at submit
    case isFalse => obtain ⟨rfl, _⟩ := eio_pure_ok submit; simp
    cases managed : service.managed[request.profile]? <;> rw [managed] at submit
    case some =>
      obtain ⟨a, v, _, returned⟩ := eio_bind_ok submit
      cases a <;> (obtain ⟨rfl, _⟩ := eio_pure_ok returned; simp)
    case none =>
      obtain ⟨_,_,_,h₁⟩ := eio_bind_ok submit
      obtain ⟨_,_,_,h₂⟩ := eio_bind_ok h₁
      obtain ⟨_,_,_,h₃⟩ := eio_bind_ok h₂
      obtain ⟨result,_,_,h₄⟩ := eio_bind_ok h₃
      cases result with
      | none => exact (eio_throw_ok h₄).elim
      | some =>
        obtain ⟨a,_,_,returned⟩ := eio_bind_ok h₄
        cases a <;> (obtain ⟨rfl, _⟩ := eio_pure_ok returned; simp)

/-- Both local and managed attributed admissions require the configured binding.
An unknown profile is refused before interacting with the journal. -/
public theorem attributed {result : Except Refusal Admission}
    (run : service.start request (some binding) (some operation) s = .ok result t) :
    (∀ a, result = .ok a → service.profileBinding? request.profile = .ok (some binding)) ∧
    (result = .error .unknownProfile → service.profileBinding? request.profile = .ok none ∧ s = t) := by
  exact ⟨(classify run).1, (classify run).2.1⟩

/-- An attributed mismatch cannot survive an exact profile check against
the same immutable service. A subsequent conflict has a different cause. -/
public theorem mismatch
    (run : service.start request (some binding) (some operation) s = .ok (.error .bindingMismatch) t) :
    service.profileBinding? request.profile ≠ .ok (some binding) :=
  (classify run).2.2 rfl

end Hydra.Evaluator.Profiles.Service
