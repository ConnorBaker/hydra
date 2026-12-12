module

public import Lean.Data.Json
import Hydra.Store.VerifiedTransfer

/-! The accepted profile supplies the input identity. The current evaluator
supplies the transport and checks the closure in its own daemon before use. -/

namespace Hydra.Evaluator.InputStaging

open Lean

/-- NAR identity of the exact store root in the profile's source field. -/
public structure Artifact where
  /-- SHA-256 SRI text from Nix path-info v2. -/
  narHash : String
  /-- Length of the NAR in bytes. -/
  narSize : Nat
  deriving FromJson, ToJson, DecidableEq

/-- Only a single store root can be staged. No subpath or installable selector
is interpreted as part of a producer's input declaration. -/
public def Artifact.validate (artifact : Artifact) (source : String) : Except String Unit := do
  let ["", "nix", "store", name] := source.splitOn "/" | throw "expected an exact /nix/store root"
  let suffix := (name.drop 33).toString
  let first := (suffix.splitOn "-").headD ""
  unless !suffix.isEmpty && suffix.length ≤ 211 && first != "." && first != ".." && name.toList[32]? == some '-' &&
      (name.toList.take 32).all ("0123456789abcdfghijklmnpqrsvwxyz".contains ·) &&
      name.toList.all (fun c => c.isAlphanum || "+-._?=".contains c) do
    throw "invalid staged input store path"
  let digest := (artifact.narHash.drop 7).toString
  unless artifact.narSize > 0 && artifact.narHash.startsWith "sha256-" &&
      digest.length == 44 && digest.endsWith "=" &&
      "AEIMQUYcgkosw048".contains ((digest.toList[42]?).getD '!') &&
      (digest.dropEnd 1).toString.toList.all (fun c => c.isAlphanum || c == '+' || c == '/') do
    throw "expected a SHA-256 NAR hash and positive size"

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

/-- Transfer the bound input, verifying both NAR contents and reference metadata.
Even a warm destination requires confirmation. The deployment keeps the verified
closure available through use. Do not retain transport details in diagnostics. -/
public def Route.stage (route : Route) (source : String) (artifact : Artifact) : IO Unit := do
  IO.ofExcept route.validate
  IO.ofExcept (artifact.validate source)
  let scope := fun name => Hydra.Store.PublicationEvidence.Scope.mk name source "/nix/store"
  try
    discard <| Hydra.Store.VerifiedTransfer.copyArtifact route.nix
      ⟨route.nixStore, route.cache⟩ (scope "source") ⟨route.nixStore, "daemon"⟩ (scope "evaluator")
      ⟨source, artifact.narHash, artifact.narSize⟩
  catch _ => throw (IO.userError "evaluator input staging failed")

end Hydra.Evaluator.InputStaging
