module

public import HydraEvaluationNixCache.Profiles
import all HydraEvaluationNixCache.Profiles
public import HydraFoundationProof.WP
public import HydraEvaluationNixCacheLaws.Profiles

namespace Hydra.Evaluator.Profiles.Service
open Hydra.WP Std.WP

variable {service : Service} {request : Request} {binding operation : ByteArray} {s t : World}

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
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok run
    simp [Service.profileBinding?, chosen]
    rfl
  | some profile =>
    simp [chosen] at run
    obtain ⟨⟨alternate, actual⟩, u, launch, submit⟩ := EIO.bind_ok run
    obtain ⟨launchEq, rfl⟩ := IO.ofExcept_ok launch
    simp only at submit
    split at submit
    case isFalse =>
      rename_i different
      obtain ⟨rfl, _⟩ := EIO.pure_ok submit
      simp [Service.profileBinding?, chosen, launchEq, Ne.symm different]
    rename_i matched
    subst actual
    refine ⟨fun _ _ => by simp [Service.profileBinding?, chosen, launchEq], ?_⟩
    split at submit
    case isFalse => obtain ⟨rfl, _⟩ := EIO.pure_ok submit; simp
    cases managed : service.managed[request.profile]? <;> rw [managed] at submit
    case some =>
      obtain ⟨a, v, _, returned⟩ := EIO.bind_ok submit
      cases a <;> (obtain ⟨rfl, _⟩ := EIO.pure_ok returned; simp)
    case none =>
      obtain ⟨_,_,_,h₁⟩ := EIO.bind_ok submit
      obtain ⟨_,_,_,h₂⟩ := EIO.bind_ok h₁
      obtain ⟨_,_,_,h₃⟩ := EIO.bind_ok h₂
      obtain ⟨result,_,_,h₄⟩ := EIO.bind_ok h₃
      cases result with
      | none => exact (EIO.throw_ok_absurd h₄).elim
      | some =>
        obtain ⟨a,_,_,returned⟩ := EIO.bind_ok h₄
        cases a <;> (obtain ⟨rfl, _⟩ := EIO.pure_ok returned; simp)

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
