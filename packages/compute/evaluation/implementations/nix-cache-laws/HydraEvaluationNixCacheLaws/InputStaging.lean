module

public import HydraEvaluationNixCache.InputStaging
public import HydraEvaluation.InputStaging.Artifact
public import HydraStore.DerivationFootprint
public import HydraStore.ArtifactTransfer
import HydraFoundationProof.WP
import all HydraEvaluationNixCache.InputStaging

namespace Hydra.Evaluator.InputStaging

open Lean Hydra.WP

section
set_option experimental.vcgen true

/-- Recover the actual store clients and the NAR supplied to the metadata query. -/
public theorem Route.estimate_observed {route : Route} {source : String} {artifact : Artifact}
    {s t : ST.Internal.Void IO.RealWorld} {bytes : Nat}
    (ok : route.estimate source artifact s = .ok (some bytes) t) :
    route.validate = .ok () ∧ artifact.validate source = .ok () ∧
      Hydra.Store.DerivationFootprint.estimateArtifact route.nix ⟨route.nixStore, route.cache⟩
        ⟨route.nixStore, "daemon"⟩ ⟨source, artifact.narHash, artifact.narSize⟩ s =
        .ok (some bytes) t := by
  unfold estimate at ok
  split at ok
  · rename_i valid
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp valid
    exact ⟨by cases e : route.validate <;> simp_all [Except.isOk, Except.toBool],
      by cases e : artifact.validate source <;> simp_all [Except.isOk, Except.toBool], ok⟩
  · exfalso
    exact Hydra.WP.Triple.of_ok ok (by vcgen; contradiction)

end

end Hydra.Evaluator.InputStaging
