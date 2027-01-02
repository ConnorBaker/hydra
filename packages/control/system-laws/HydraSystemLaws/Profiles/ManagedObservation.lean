module

public import HydraEvaluationNixCache.Profiles
public import HydraFoundationProof.WP
import all HydraEvaluationNixCache.Profiles
import all HydraEvaluation.Profiles.LaunchBinding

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

/-- Attributed checks are pure refusals in order. A conflict, like an
admission, follows selection of the expected bytes and a valid token. -/
public theorem classifyAttributed {result : Except Refusal Admission}
    (run : service.start request (some binding) (some operation) s = .ok result t) :
    match result with
    | .error .unknownProfile => service.profileBinding? request.profile = .ok none ∧ s = t
    | .error .bindingMismatch => service.profileBinding? request.profile ≠ .ok (some binding) ∧ s = t
    | .error .invalidOperation =>
      service.profileBinding? request.profile = .ok (some binding) ∧ ¬validOperation operation ∧ s = t
    | _ => service.profileBinding? request.profile = .ok (some binding) ∧ validOperation operation := by
  cases chosen : service.profiles.get? request.profile with
  | none =>
    simp only [Service.start, chosen] at run
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok run
    simp [Service.profileBinding?, chosen]
  | some prepared =>
    simp [Service.start, chosen] at run
    split at run
    case isFalse different =>
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok run
      simp [Service.profileBinding?, chosen, Ne.symm different]
    rename_i matched
    have selected : service.profileBinding? request.profile = .ok (some binding) := by
      simp [Service.profileBinding?, chosen, matched]
    split at run
    case isFalse invalid => obtain ⟨rfl, rfl⟩ := EIO.pure_ok run; exact ⟨selected, invalid, rfl⟩
    rename_i valid
    cases h : prepared.producer <;> rw [h] at run <;> peel_eio at run <;>
      obtain ⟨a, _, rfl⟩ := run <;> cases a <;> exact ⟨selected, valid⟩

/-- Both local and managed attributed admissions require the configured binding.
An unknown profile is refused before interacting with the journal. -/
public theorem attributed {result : Except Refusal Admission}
    (run : service.start request (some binding) (some operation) s = .ok result t) :
    (∀ a, result = .ok a → service.profileBinding? request.profile = .ok (some binding)) ∧
    (result = .error .unknownProfile → service.profileBinding? request.profile = .ok none ∧ s = t) := by
  constructor
  · rintro _ rfl; exact (classifyAttributed run).1
  · rintro rfl; exact classifyAttributed run

/-- An attributed mismatch cannot survive an exact profile check against
the same immutable service. A subsequent conflict has a different cause. -/
public theorem mismatch
    (run : service.start request (some binding) (some operation) s = .ok (.error .bindingMismatch) t) :
    service.profileBinding? request.profile ≠ .ok (some binding) :=
  (classifyAttributed run).1

private def managed? (service : Service) (key : String) : Option ManagedStart :=
  match service.profiles.get? key with
  | some ⟨_, .managed start ..⟩ => some start
  | _ => none

/-- A managed callback selected by the configured profile key. -/
public def Managed (service : Service) (key : String) (start : ManagedStart) : Prop :=
  service.managed? key = some start

/-- Admission records the decision of this particular begin invocation. -/
@[expose] public def decision : Admission → BeginResult
  | .admitted => .created
  | .existing => .replayed

variable {start : ManagedStart} {answer : Admission}

/-- Valid attributed Start is the configured callback followed by admission interpretation. -/
private theorem managed_call (configured : service.Managed request.profile start)
    (selected : service.profileBinding? request.profile = .ok (some binding)) (valid : validOperation operation) :
    ∃ (p : Profile) (exe : String), p.key = request.profile ∧ p.binding exe = binding ∧
      service.start request (some binding) (some operation) =
        classifyBegin <$> start request.attempt p exe operation := by
  simp only [Managed, managed?] at configured
  split at configured
  · rename_i actual callback profile exe named checked chosen
    cases configured
    obtain ⟨base, alt, launch, rfl⟩ := checked
    simp [Service.profileBinding?, chosen] at selected
    subst actual
    exact ⟨profile, alt.getD base, named, launchBinding_fst launch, by simp [Service.start, chosen, valid]⟩
  · contradiction

/-- The actual service passed the configured profile, selected executable
and immutable operation token to its managed handler. -/
public theorem managed_admission
    (configured : service.Managed request.profile start)
    (ok : service.start request (some binding) (some operation) s = .ok (.ok answer) t) :
    validOperation operation ∧ service.profileBinding? request.profile = .ok (some binding) ∧
    ∃ (profile : Profile) (executable : String), profile.binding executable = binding ∧
      start request.attempt profile executable operation s =
      .ok (decision answer) t := by
  obtain ⟨selected, valid⟩ := classifyAttributed ok
  obtain ⟨p, exe, _, bound, ran⟩ := managed_call configured selected valid
  rw [ran] at ok
  peel_eio at ok
  obtain ⟨a, call, h⟩ := ok
  refine ⟨valid, selected, p, exe, bound, ?_⟩
  cases a <;> cases h <;> exact call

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
  obtain ⟨p, exe, _, bound, ran⟩ := managed_call configured selected valid
  refine ⟨p, exe, bound, ?_⟩
  rw [ran]
  peel_eio
  refine ⟨?_, fun _ h => h⟩
  rintro ⟨result, call, h⟩
  cases result <;> cases h
  exact call

/-- Inspect whether the service selected a managed profile, without
exposing the raw callback as a launch capability. -/
public def managedAt (service : Service) (key : String) : Bool :=
  (service.managed? key).isSome

/-- A managed profile supplies a handler for the observation law. -/
public theorem managedAt_iff (service : Service) (key : String) :
    service.managedAt key ↔ ∃ start, service.Managed key start := by
  simp only [managedAt, Managed, Option.isSome_iff_exists]

end Hydra.Evaluator.Profiles.Service
