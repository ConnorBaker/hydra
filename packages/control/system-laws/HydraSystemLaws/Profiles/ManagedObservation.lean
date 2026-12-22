module

public import HydraEvaluationNixCache.Profiles
public import HydraFoundationProof.WP
import all HydraEvaluationNixCache.Profiles
import all HydraEvaluation.Profiles.LaunchBinding
public import HydraEvaluationNixCacheLaws.Profiles

/-! Attribute a positive Start to the configured managed begin callback.
An exact begin observation is independent of a producer being alive. -/

namespace Hydra.Evaluator.Profiles.Service

open Journal
open Hydra.WP Std.WP

variable {service : Service} {request : Request} {binding operation : ByteArray} {s t : World}

private theorem launchBinding_fst {profile : Profile} {exe : String} {alt : Option String} {actual : ByteArray}
    (h : profile.launchBinding exe = .ok (alt, actual)) :
    profile.binding (alt.getD exe) = actual := by
  unfold Profile.launchBinding at h; simp only [bind, Except.bind] at h
  repeat split at h <;> try contradiction
  all_goals cases h; rfl

private theorem launchBinding_det {profile : Profile} {exe : String} {alt : Option String} {actual : ByteArray}
    (h : profile.launchBinding exe = .ok (alt, actual)) :
    ∃ d, deterministicReports profile.bindingDescriptor = .ok d := by
  unfold Profile.launchBinding at h
  cases hd : deterministicReports profile.bindingDescriptor with
  | error _ => simp [hd, bind, Except.bind, discard, Functor.mapConst, Except.map] at h
  | ok d => exact ⟨d, rfl⟩

private theorem classify {result : Except Refusal Admission}
    (run : service.start request (some binding) (some operation) s = .ok result t) :
    (∀ a, result = .ok a → service.profileBinding? request.profile = .ok (some binding)) ∧
    (result = .error .unknownProfile → service.profileBinding? request.profile = .ok none ∧ s = t) ∧
    (result = .error .bindingMismatch → service.profileBinding? request.profile ≠ .ok (some binding)) := by
  unfold Service.start at run
  cases chosen : service.profiles[request.profile]? with
  | none => simp only [chosen] at run; obtain ⟨rfl, rfl⟩ := EIO.pure_ok run; simp [Service.profileBinding?, chosen]; rfl
  | some profile =>
    simp [chosen] at run
    obtain ⟨⟨alternate, actual⟩, _, launch, afterLaunch⟩ := EIO.bind_ok run
    obtain ⟨launchEq, rfl⟩ := IO.ofExcept_ok launch; simp only at afterLaunch
    obtain ⟨deterministic, _, det, submit⟩ := EIO.bind_ok afterLaunch
    obtain ⟨_, rfl⟩ := IO.ofExcept_ok det
    split at submit
    case isFalse different =>
      obtain ⟨rfl, _⟩ := EIO.pure_ok submit; simp [Service.profileBinding?, chosen, launchEq, Ne.symm different]
    rename_i matched; subst actual
    refine ⟨fun _ _ => by simp [Service.profileBinding?, chosen, launchEq], ?_⟩
    split at submit
    case isFalse => obtain ⟨rfl, _⟩ := EIO.pure_ok submit; simp
    cases managed : service.managed[request.profile]? <;> rw [managed] at submit
    case some =>
      obtain ⟨a, _, _, returned⟩ := EIO.bind_ok submit; cases a <;> (obtain ⟨rfl, _⟩ := EIO.pure_ok returned; simp)
    case none =>
      obtain ⟨_, _, _, h₁⟩ := EIO.bind_ok submit; obtain ⟨_, _, _, h₂⟩ := EIO.bind_ok h₁
      obtain ⟨_, _, _, h₃⟩ := EIO.bind_ok h₂; obtain ⟨res, _, _, h₄⟩ := EIO.bind_ok h₃
      cases res with
      | none => exact (EIO.throw_ok_absurd h₄).elim
      | some => obtain ⟨a, _, _, returned⟩ := EIO.bind_ok h₄; cases a <;> (obtain ⟨rfl, _⟩ := EIO.pure_ok returned; simp)

/-- Both local and managed attributed admissions require the configured binding.
An unknown profile is refused before interacting with the journal. -/
public theorem attributed {result : Except Refusal Admission}
    (run : service.start request (some binding) (some operation) s = .ok result t) :
    (∀ a, result = .ok a → service.profileBinding? request.profile = .ok (some binding)) ∧
    (result = .error .unknownProfile → service.profileBinding? request.profile = .ok none ∧ s = t) :=
  ⟨(classify run).1, (classify run).2.1⟩

/-- An attributed mismatch cannot survive an exact profile check against
the same immutable service. A subsequent conflict has a different cause. -/
public theorem mismatch
    (run : service.start request (some binding) (some operation) s = .ok (.error .bindingMismatch) t) :
    service.profileBinding? request.profile ≠ .ok (some binding) :=
  (classify run).2.2 rfl

/-- A managed callback selected by the configured profile key. -/
public def Managed (service : Service) (key : String) (start : ManagedStart) : Prop :=
  service.managed[key]? = some start

/-- Admission records the decision of this particular begin invocation. -/
@[expose] public def decision : Admission → BeginResult
  | .admitted => .created
  | .existing => .replayed

variable {start : ManagedStart} {answer : Admission}

/-- The actual service passed the configured profile, selected executable
and immutable operation token to its managed handler. -/
public theorem managed_admission
    (configured : service.Managed request.profile start)
    (ok : service.start request (some binding) (some operation) s = .ok (.ok answer) t) :
    validOperation operation ∧ service.profileBinding? request.profile = .ok (some binding) ∧
    ∃ (profile : Profile) (executable : String), profile.binding executable = binding ∧
      start request.attempt profile executable operation s =
      .ok (decision answer) t := by
  unfold Service.start at ok
  cases chosen : service.profiles[request.profile]? with
  | none => simp only [chosen] at ok; cases (EIO.pure_ok ok).1
  | some profile =>
    unfold Managed at configured; simp [chosen, configured] at ok
    obtain ⟨⟨alternate, actual⟩, u, launch, afterLaunch⟩ := EIO.bind_ok ok
    obtain ⟨launchEq, rfl⟩ := IO.ofExcept_ok launch; simp only at afterLaunch
    obtain ⟨_, _, det, submit⟩ := EIO.bind_ok afterLaunch
    obtain ⟨_, rfl⟩ := IO.ofExcept_ok det
    split at submit
    case isFalse => cases (EIO.pure_ok submit).1
    subst actual; split at submit
    case isFalse => cases (EIO.pure_ok submit).1
    rename_i valid; obtain ⟨a, v, call, returned⟩ := EIO.bind_ok submit
    refine ⟨valid, by simp [Service.profileBinding?, chosen, launchEq],
      profile, alternate.getD service.executable, launchBinding_fst launchEq, ?_⟩
    cases a <;> (obtain ⟨h1, h2⟩ := EIO.pure_ok returned; cases h1) <;> exact h2 ▸ call

/-- Once the prechecked profile and token select a managed callback, a
conflict comes from its decision and a service error from its IO action.
Neither observation certifies a physical journal state. -/
public theorem managed_failure
    (configured : service.Managed request.profile start)
    (selected : service.profileBinding? request.profile = .ok (some binding))
    (valid : validOperation operation) :
    ∃ (profile : Profile) (executable : String), profile.binding executable = binding ∧
      (service.start request (some binding) (some operation) s = .ok (.error .bindingConflict) t →
        start request.attempt profile executable operation s = .ok .conflict t) ∧
      (∀ cause, service.start request (some binding) (some operation) s = .error cause t →
        start request.attempt profile executable operation s = .error cause t) := by
  unfold Managed at configured; unfold Service.profileBinding? at selected
  cases chosen : service.profiles[request.profile]? with
  | none => simp [chosen] at selected; cases selected
  | some profile =>
    cases launch : profile.launchBinding service.executable with
    | error => simp [chosen, launch] at selected
    | ok result =>
      obtain ⟨d, hdet⟩ := launchBinding_det launch
      obtain ⟨alternate, actual⟩ := result; simp [chosen, launch] at selected; subst actual
      refine ⟨profile, alternate.getD service.executable, launchBinding_fst launch, ?_⟩
      simp [Service.start, chosen, configured, launch, valid]; constructor
      · intro failed
        obtain ⟨_, _, loaded, afterLaunch⟩ := EIO.bind_ok failed
        obtain ⟨loadedEq, rfl⟩ := IO.ofExcept_ok loaded
        obtain ⟨rfl, rfl⟩ := Except.ok.inj loadedEq; simp only at afterLaunch
        obtain ⟨_, _, det, rest⟩ := EIO.bind_ok afterLaunch
        obtain ⟨_, rfl⟩ := IO.ofExcept_ok det; simp only [↓reduceIte] at rest
        obtain ⟨result, _, call, done⟩ := EIO.bind_ok rest
        cases result with
        | created | replayed => cases (EIO.pure_ok done).1
        | conflict => exact (EIO.pure_ok done).2 ▸ call
      · intro cause failed
        rcases EIO.bind_error failed with early | ⟨_, _, loaded, afterLaunch⟩
        · obtain ⟨_, hbad, _⟩ := IO.ofExcept_error_iff.mp early; cases hbad
        obtain ⟨loadedEq, rfl⟩ := IO.ofExcept_ok loaded
        obtain ⟨rfl, rfl⟩ := Except.ok.inj loadedEq; simp only at afterLaunch
        rcases EIO.bind_error afterLaunch with earlyDet | ⟨_, _, det, rest⟩
        · obtain ⟨_, hbad, _⟩ := IO.ofExcept_error_iff.mp earlyDet; rw [hdet] at hbad; cases hbad
        obtain ⟨_, rfl⟩ := IO.ofExcept_ok det; simp only [↓reduceIte] at rest
        rcases EIO.bind_error rest with call | ⟨result, _, _, done⟩
        · exact call
        · cases result <;> exact (EIO.pure_error_absurd done).elim

/-- Inspect whether the service selected a managed profile, without
exposing the raw callback as a launch capability. -/
public def managedAt (service : Service) (key : String) : Bool :=
  service.managed[key]?.isSome

/-- A managed profile supplies a handler for the observation law. -/
public theorem managedAt_iff (service : Service) (key : String) :
    service.managedAt key ↔ ∃ start, service.Managed key start := by
  simp only [managedAt, Managed, Option.isSome_iff_exists]

end Hydra.Evaluator.Profiles.Service