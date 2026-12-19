module

public import HydraEvaluationNixCache.Profiles
import HydraFoundationProof.WP
import all HydraEvaluationNixCache.Profiles
import all HydraEvaluation.Profiles.LaunchBinding
public import HydraEvaluationNixCacheLaws.Profiles

/-! Attribute a positive Start to the configured managed begin callback.
An exact begin observation is independent of a producer being alive. -/

namespace Hydra.Evaluator.Profiles.Service

open Journal
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_bind_error {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {e : ε} {s t : Token} (h : (x >>= f) s = .error e t) :
    x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  apply Triple.of_error h
  set_option experimental.vcgen true in vcgen
  · subst_vars; apply Or.inr; apply Exists.intro; apply Exists.intro; constructor <;> assumption
  · subst_vars; exact .inl (by assumption)

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_pure_error {ε α : Type} {a : α} {e : ε} {s t : Token}
    (h : (pure a : EIO ε α) s = .error e t) : False := by
  apply Triple.of_error h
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

private theorem io_ofExcept_error {ε α : Type} [ToString ε] {x : Except ε α} {e : IO.Error} {s t : Token}
    (h : IO.ofExcept x s = .error e t) : ∃ err, x = .error err := by
  cases x with
  | ok a =>
    exfalso
    apply Triple.of_error h
    set_option experimental.vcgen true in vcgen
    contradiction
  | error err => exact ⟨err, rfl⟩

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
  | none => rw [chosen] at ok; dsimp only at ok; cases (eio_pure_ok ok).1
  | some profile =>
    unfold Managed at configured
    simp [chosen, configured] at ok
    obtain ⟨⟨alternate, actual⟩, u, launch, submit⟩ := eio_bind_ok ok
    obtain ⟨launchEq, rfl⟩ := io_ofExcept_ok launch
    simp only at submit
    split at submit
    case isFalse => obtain ⟨h1, _⟩ := eio_pure_ok submit; cases h1
    rename_i matched
    subst actual
    split at submit
    case isFalse => obtain ⟨h1, _⟩ := eio_pure_ok submit; cases h1
    rename_i valid
    refine ⟨valid, ?_, profile, alternate.getD service.executable, ?_, ?_⟩
    · simp [Service.profileBinding?, chosen, launchEq]
    · unfold Profile.launchBinding at launchEq
      simp only [bind, Except.bind] at launchEq
      repeat split at launchEq <;> try contradiction
      all_goals cases launchEq; rfl
    · obtain ⟨a, v, call, returned⟩ := eio_bind_ok submit
      cases a <;> (obtain ⟨h1, h2⟩ := eio_pure_ok returned; cases h1) <;> exact h2 ▸ call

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
          obtain ⟨_, _, loaded, rest⟩ := eio_bind_ok failed
          obtain ⟨loadedEq, rfl⟩ := io_ofExcept_ok loaded
          obtain ⟨rfl, rfl⟩ := Except.ok.inj loadedEq
          simp only [↓reduceIte] at rest
          obtain ⟨result, _, call, done⟩ := eio_bind_ok rest
          cases result with
          | created | replayed => cases (eio_pure_ok done).1
          | conflict => obtain ⟨_, h2⟩ := eio_pure_ok done; exact h2 ▸ call
        · intro cause failed
          rcases eio_bind_error failed with early | ⟨_, _, loaded, rest⟩
          · obtain ⟨_, hbad⟩ := io_ofExcept_error early
            cases hbad
          obtain ⟨loadedEq, rfl⟩ := io_ofExcept_ok loaded
          obtain ⟨rfl, rfl⟩ := Except.ok.inj loadedEq
          simp only [↓reduceIte] at rest
          rcases eio_bind_error rest with call | ⟨result, _, _, done⟩
          · exact call
          cases result <;> exact (eio_pure_error done).elim

/-- Inspect whether the service selected a managed profile, without
exposing the raw callback as a launch capability. -/
public def managedAt (service : Service) (key : String) : Bool :=
  service.managed[key]?.isSome

/-- A managed profile supplies a handler for the observation law. -/
public theorem managedAt_iff (service : Service) (key : String) :
    service.managedAt key ↔ ∃ start, service.Managed key start := by
  simp only [managedAt, Managed, Option.isSome_iff_exists]

end Hydra.Evaluator.Profiles.Service
