module

public import HydraEvaluation.Profiles
import all HydraEvaluation.Profiles
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Evaluator.Profiles.Service
local notation "Token" => ST.Internal.Void IO.RealWorld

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
    cases run
    simp [Service.profileBinding?,chosen]
    rfl
  | some profile =>
    simp [chosen] at run
    obtain ⟨⟨alternate, actual⟩, u, launch, submit⟩ := EST.bind_ok.mp run
    have launchEq : profile.launchBinding service.executable = .ok (alternate, actual) := by
      cases found : profile.launchBinding service.executable with
      | error => rw [found] at launch; cases launch
      | ok => rw [found] at launch; cases launch; rfl
    simp only at submit
    split at submit
    case isFalse =>
      rename_i different
      cases submit
      simp [Service.profileBinding?, chosen, launchEq, Ne.symm different]
    rename_i matched
    subst actual
    refine ⟨fun _ _ => by simp [Service.profileBinding?,chosen,launchEq], ?_⟩
    split at submit
    case isFalse => cases submit; simp
    cases managed : service.managed[request.profile]? <;> rw [managed] at submit
    case some =>
      obtain ⟨a, v, _, returned⟩ := EST.bind_ok.mp submit
      cases a <;> cases returned <;> simp
    case none =>
      obtain ⟨_,_,_,h₁⟩ := EST.bind_ok.mp submit
      obtain ⟨_,_,_,h₂⟩ := EST.bind_ok.mp h₁
      obtain ⟨_,_,_,h₃⟩ := EST.bind_ok.mp h₂
      obtain ⟨result,_,_,h₄⟩ := EST.bind_ok.mp h₃
      cases result with
      | none => cases h₄
      | some =>
        obtain ⟨a,_,_,returned⟩ := EST.bind_ok.mp h₄
        cases a <;> cases returned <;> simp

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
