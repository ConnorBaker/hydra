module

public import HydraEvaluationNixCache.Profiles
public import HydraEvaluation.Profiles.LaunchBinding
public import HydraEvaluationNixCache.InputStaging
public import HydraEvaluationNixCache.IetsJournal
public import HydraEvaluation.IetsInventoryProfile
public import HydraEvaluationNixCache.IetsInventoryLive
public import HydraEvaluationNixCache.NixEvalJobs
public import Std.Data.HashMap
public import Std.Sync.Mutex
import HydraFoundationProof.WP
import all HydraEvaluationNixCache.Profiles
public import HydraEvaluationNixCacheLaws.InputStaging

namespace Hydra.Evaluator.Profiles

open Lean Journal Hydra.WP

section
set_option experimental.vcgen true

/-- A successful quote is for the same root and route that profile
preparation would stage. It provides no authorization to run that action. -/
public theorem Profile.estimateInput_binding {profile : Profile} {executable : String}
    {offered : ByteArray} {route : InputStaging.Route} {s t : ST.Internal.Void IO.RealWorld}
    {bytes : Nat} (ok : profile.estimateInput executable offered route s = .ok (some bytes) t) :
    ∃ alternate artifact,
      profile.launchBinding executable = .ok (alternate, offered) ∧
      profile.inputArtifact? = .ok (some artifact) ∧
      profile.prepareInput (some route) = .ok (route.stage profile.source artifact) ∧
      route.estimate profile.source artifact s = .ok (some bytes) t := by
  cases launch : profile.launchBinding executable with
  | error _ =>
    simp only [estimateInput, launch] at ok
    exact absurd ok (fun h => Hydra.WP.Triple.of_ok h (by vcgen; contradiction))
  | ok result =>
    obtain ⟨alt, binding⟩ := result
    simp only [estimateInput, launch] at ok
    split at ok
    case isFalse => exact absurd ok (fun h => Hydra.WP.Triple.of_ok h (by vcgen; contradiction))
    rename_i eq
    simp only [Bool.and_eq_true, beq_iff_eq] at eq
    obtain ⟨rfl, key⟩ := eq
    cases found : profile.inputArtifact? with
    | error _ =>
      rw [found] at ok
      exact absurd ok (fun h => Hydra.WP.Triple.of_ok h (by vcgen; contradiction))
    | ok value =>
      cases value with
      | none =>
        rw [found] at ok
        exact absurd ok (fun h => Hydra.WP.Triple.of_ok h (by vcgen; contradiction))
      | some artifact =>
        simp only [found] at ok
        have valid := (InputStaging.Route.estimate_observed ok).1
        refine ⟨_, _, rfl, rfl, ?_, ok⟩
        simp [prepareInput, found, valid, key, Bind.bind, Except.bind]
        rfl

end

end Hydra.Evaluator.Profiles
