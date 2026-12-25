module

public import Lean.Data.Json
import HydraNixApi.Nix.Path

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
      (name.toList.take 32).all Hydra.Store.Nix.isBase32Char &&
      name.toList.all (fun c => c.isAlphanum || "+-._?=".contains c) do
    throw "invalid staged input store path"
  let digest := (artifact.narHash.drop 7).toString
  unless artifact.narSize > 0 && artifact.narHash.startsWith "sha256-" &&
      digest.length == 44 && digest.endsWith "=" &&
      "AEIMQUYcgkosw048".contains ((digest.toList[42]?).getD '!') &&
      (digest.dropEnd 1).toString.toList.all (fun c => c.isAlphanum || c == '+' || c == '/') do
    throw "expected a SHA-256 NAR hash and positive size"

end Hydra.Evaluator.InputStaging
