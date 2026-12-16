module

public import HydraEvaluation.InputStaging.Artifact
public import HydraStore.DerivationFootprint
import HydraStore.ArtifactTransfer
import all Init.System.ST

/-! The accepted profile supplies the input identity. The current evaluator
supplies the transport and checks the closure in its own daemon before use. -/

namespace Hydra.Evaluator.InputStaging

open Lean

/-- Private store selectors and tools configured on the chosen evaluator. -/
public structure Route where
  /-- Unique profile key with a bound input artifact. -/
  profile : String
  /-- Trusted Nix executable for verification and transfer. -/
  nix : System.FilePath
  /-- Trusted nix-store executable for the store clients. -/
  nixStore : System.FilePath
  /-- Readable Nix store selector supplying the resolved closure. -/
  cache : String
  deriving FromJson, ToJson

/-- Check a configured route without contacting its store. -/
public def Route.validate (route : Route) : Except String Unit := do
  unless route.nix.isAbsolute && route.nixStore.isAbsolute && !route.cache.trimAscii.isEmpty &&
      [route.nix.toString, route.nixStore.toString, route.cache].all (!·.contains '\x00') do
    throw "invalid evaluator input staging route"

private def Route.origin (route : Route) : Hydra.Store.Nix.Client := ⟨route.nixStore, route.cache⟩

private def Route.destination (route : Route) : Hydra.Store.Nix.Client := ⟨route.nixStore, "daemon"⟩

/-- An advisory count of missing input NAR bytes on the staging daemon.
This neither copies the closure nor establishes that staging can succeed. -/
public def Route.estimate (route : Route) (source : String) (artifact : Artifact) : IO (Option Nat) := do
  unless route.validate.isOk && (artifact.validate source).isOk do return none
  Hydra.Store.DerivationFootprint.estimateArtifact route.nix route.origin route.destination
    ⟨source, artifact.narHash, artifact.narSize⟩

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
  · cases ok

/-- Transfer the bound input, verifying both NAR contents and reference metadata.
Even a warm destination requires confirmation. The deployment keeps the verified
closure available through use. Do not retain transport details in diagnostics. -/
public def Route.stage (route : Route) (source : String) (artifact : Artifact) : IO Unit := do
  IO.ofExcept route.validate
  IO.ofExcept (artifact.validate source)
  let scope := fun name => Hydra.Store.PublicationEvidence.Scope.mk name source "/nix/store"
  try
    discard <| Hydra.Store.VerifiedTransfer.copyArtifact route.nix
      route.origin (scope "source") route.destination (scope "evaluator")
      ⟨source, artifact.narHash, artifact.narSize⟩
  catch _ => throw (IO.userError "evaluator input staging failed")

end Hydra.Evaluator.InputStaging
