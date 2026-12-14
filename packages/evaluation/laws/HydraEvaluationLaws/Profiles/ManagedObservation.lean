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

/-- Inspect whether the service selected a managed profile, without
exposing the raw callback as a launch capability. -/
public def managedAt (service : Service) (key : String) : Bool :=
  service.managed[key]?.isSome

/-- A managed profile supplies a handler for the observation law. -/
public theorem managedAt_iff (service : Service) (key : String) :
    service.managedAt key ↔ ∃ start, service.Managed key start := by
  simp only [managedAt, Managed, Option.isSome_iff_exists]

end Hydra.Evaluator.Profiles.Service
