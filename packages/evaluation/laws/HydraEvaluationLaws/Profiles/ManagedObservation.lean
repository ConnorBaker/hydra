module

public import HydraEvaluation.Profiles
import HydraFoundation.EST
import all HydraEvaluation.Profiles
import all HydraEvaluation.Profiles.LaunchBinding
import all Init.System.IO
import all Init.System.ST

/-! Attribute a positive Start to the configured managed begin callback.
An exact begin observation is independent of a producer being alive. -/

namespace Hydra.Evaluator.Profiles.Service

open Journal
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A managed callback selected by the configured profile key. -/
public def Managed (service : Service) (key : String) (start : ManagedStart) : Prop :=
  service.managed[key]? = some start

/-- Admission records the decision of this particular begin invocation. -/
@[expose] public def decision : Admission → BeginResult
  | .admitted => .created
  | .existing => .replayed

variable {service : Service} {request : Request} {binding operation : ByteArray}
    {start : ManagedStart} {s t : Token} {answer : Admission}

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
  | none => rw [chosen] at ok; cases ok
  | some profile =>
    unfold Managed at configured
    simp [chosen, configured] at ok
    obtain ⟨⟨alternate, actual⟩, u, launch, submit⟩ := EST.bind_ok.mp ok
    have launchEq : profile.launchBinding service.executable = .ok (alternate, actual) ∧ s = u := by
      cases run : profile.launchBinding service.executable with
      | error => rw [run] at launch; cases launch
      | ok => rw [run] at launch; cases launch; exact ⟨rfl, rfl⟩
    obtain ⟨launchEq, rfl⟩ := launchEq
    simp only at submit
    split at submit
    case isFalse => cases submit
    rename_i matched
    subst actual
    split at submit
    case isFalse => cases submit
    rename_i valid
    refine ⟨valid, ?_, profile, alternate.getD service.executable, ?_, ?_⟩
    · simp [Service.profileBinding?, chosen, launchEq]
    · unfold Profile.launchBinding at launchEq
      simp only [bind, Except.bind] at launchEq
      repeat split at launchEq <;> try contradiction
      all_goals cases launchEq; rfl
    · obtain ⟨a, v, call, returned⟩ := EST.bind_ok.mp submit
      cases a <;> cases returned <;> exact call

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
      · simp [Service.start, chosen, configured, launch, valid, IO.ofExcept]
        constructor
        · intro failed
          obtain ⟨_, _, loaded, rest⟩ := EST.bind_ok.mp failed
          cases loaded
          simp only [↓reduceIte] at rest
          obtain ⟨result, _, call, done⟩ := EST.bind_ok.mp rest
          cases result <;> cases done
          exact call
        · intro cause failed
          rcases EST.bind_error.mp failed with early | ⟨_, _, loaded, rest⟩
          · cases early
          cases loaded
          simp only [↓reduceIte] at rest
          rcases EST.bind_error.mp rest with call | ⟨result, _, _, done⟩
          · exact call
          cases result <;> cases done

/-- Inspect whether the service selected a managed profile, without
exposing the raw callback as a launch capability. -/
public def managedAt (service : Service) (key : String) : Bool :=
  service.managed[key]?.isSome

/-- A managed profile supplies a handler for the observation law. -/
public theorem managedAt_iff (service : Service) (key : String) :
    service.managedAt key ↔ ∃ start, service.Managed key start := by
  simp only [managedAt, Managed, Option.isSome_iff_exists]

end Hydra.Evaluator.Profiles.Service
