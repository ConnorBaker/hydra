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

/-- A managed callback selected by the configured profile key. -/
public def Managed (service : Service) (key : String) (start : ManagedStart) : Prop :=
  service.managed[key]? = some start

/-- Admission records the decision of this particular begin invocation. -/
@[expose] public def decision : Admission → BeginResult
  | .admitted => .created
  | .existing => .replayed

variable {service : Service} {request : Request} {binding operation : ByteArray}
    {start : ManagedStart} {s t : World} {answer : Admission}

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
  | none => rw [chosen] at ok; dsimp only at ok; cases (EIO.pure_ok ok).1
  | some profile =>
    unfold Managed at configured
    simp [chosen, configured] at ok
    obtain ⟨⟨alternate, actual⟩, u, launch, submit⟩ := EIO.bind_ok ok
    obtain ⟨launchEq, rfl⟩ := IO.ofExcept_ok launch
    simp only at submit
    split at submit
    case isFalse => obtain ⟨h1, _⟩ := EIO.pure_ok submit; cases h1
    rename_i matched
    subst actual
    split at submit
    case isFalse => obtain ⟨h1, _⟩ := EIO.pure_ok submit; cases h1
    rename_i valid
    refine ⟨valid, ?_, profile, alternate.getD service.executable, ?_, ?_⟩
    · simp [Service.profileBinding?, chosen, launchEq]
    · unfold Profile.launchBinding at launchEq
      simp only [bind, Except.bind] at launchEq
      repeat split at launchEq <;> try contradiction
      all_goals cases launchEq; rfl
    · obtain ⟨a, v, call, returned⟩ := EIO.bind_ok submit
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
  unfold Managed at configured
  unfold Service.profileBinding? at selected
  cases chosen : service.profiles[request.profile]? with
  | none => simp [chosen] at selected; cases selected
  | some profile =>
    cases launch : profile.launchBinding service.executable with
    | error => simp [chosen, launch] at selected
    | ok result =>
      obtain ⟨alternate, actual⟩ := result
      simp [chosen, launch] at selected
      subst actual
      refine ⟨profile, alternate.getD service.executable, ?_, ?_⟩
      · unfold Profile.launchBinding at launch
        simp only [bind, Except.bind] at launch
        repeat split at launch <;> try contradiction
        all_goals cases launch; rfl
      · simp [Service.start, chosen, configured, launch, valid]
        constructor
        · intro failed
          obtain ⟨_, _, loaded, rest⟩ := EIO.bind_ok failed
          obtain ⟨loadedEq, rfl⟩ := IO.ofExcept_ok loaded
          obtain ⟨rfl, rfl⟩ := Except.ok.inj loadedEq
          simp only [↓reduceIte] at rest
          obtain ⟨result, _, call, done⟩ := EIO.bind_ok rest
          cases result with
          | created | replayed => cases (EIO.pure_ok done).1
          | conflict => obtain ⟨_, h2⟩ := EIO.pure_ok done; exact h2 ▸ call
        · intro cause failed
          rcases EIO.bind_error failed with early | ⟨_, _, loaded, rest⟩
          obtain ⟨_, hbad, _⟩ := IO.ofExcept_error_iff.mp early
          cases hbad
          obtain ⟨loadedEq, rfl⟩ := IO.ofExcept_ok loaded
          obtain ⟨rfl, rfl⟩ := Except.ok.inj loadedEq
          simp only [↓reduceIte] at rest
          rcases EIO.bind_error rest with call | ⟨result, _, _, done⟩
          · exact call
          cases result <;> exact (EIO.pure_error_absurd done).elim

/-- Inspect whether the service selected a managed profile, without
exposing the raw callback as a launch capability. -/
public def managedAt (service : Service) (key : String) : Bool :=
  service.managed[key]?.isSome

/-- A managed profile supplies a handler for the observation law. -/
public theorem managedAt_iff (service : Service) (key : String) :
    service.managedAt key ↔ ∃ start, service.Managed key start := by
  simp only [managedAt, Managed, Option.isSome_iff_exists]

end Hydra.Evaluator.Profiles.Service
