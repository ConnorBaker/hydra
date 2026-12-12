module

/-!
The managed build service runs only the command selected by the executor.
Keep this entry point independent of the worker, database and RPC libraries.
-/

namespace Hydra.Agent.NixExecutionBoundary

/-- The transient command always resets the experimental feature set. The
configured Nix client must first accept the derivation in the local store. -/
public inductive BuildMode where
  | standard
  | floating
  deriving DecidableEq

private def buildOptions (mode : BuildMode) : Array String := #[
  "--store", "local",
  "--option", "experimental-features",
  if mode == .floating then "nix-command ca-derivations" else "nix-command",
  "--option", "plugin-files", "",
  "--option", "builders", "",
  "--option", "substitute", "false",
  "--option", "substituters", "",
  "--option", "sandbox", "true",
  "--option", "sandbox-fallback", "false",
  "--option", "sandbox-paths", "",
  "--option", "extra-sandbox-paths", "",
  "--option", "allowed-impure-host-deps", "",
  "--option", "pre-build-hook", "",
  "--option", "post-build-hook", "",
  "--option", "diff-hook", "",
  "--option", "use-cgroups", "false",
  "--option", "build-users-group", "nixbld"
]

/-- The trusted helper observes the status separately from the child report. -/
public structure CommandExit where
  unit : String
  exitCode : Nat
  report : String

/-- Main process of the trusted transient build service. The Nix subprocess's
output stays behind a pipe, so only this helper can report its observed exit. -/
public def buildCommand (nix : System.FilePath) (unit installable : String)
    (mode : BuildMode := .standard) (outLink : Option System.FilePath := none) : IO CommandExit := do
  unless nix.isAbsolute do throw (IO.userError "managed Nix requires an absolute executable path")
  let link ← match outLink with
    | none => pure #["--no-link"]
    | some base => do
      unless base.isAbsolute do throw (IO.userError "managed Nix requires an absolute output root")
      pure #["--out-link", base.toString]
  let result ← IO.Process.output {
    cmd := nix.toString
    args := buildOptions mode ++ #["build"] ++ link ++ #["--json", "--", installable]
  }
  return ⟨unit, result.exitCode.toNat, result.stdout⟩

/-- Both worker entry points accept the same four managed build commands. -/
public def buildHelper? : List String → Option (IO CommandExit)
  | ["--run-managed-nix-build", nix, unit, target] =>
    some (buildCommand nix unit target)
  | ["--run-managed-nix-ca-build", nix, unit, target] =>
    some (buildCommand nix unit target .floating)
  | ["--run-managed-nix-rooted-build", nix, unit, target, link] =>
    some (buildCommand nix unit target .standard (some link))
  | ["--run-managed-nix-rooted-ca-build", nix, unit, target, link] =>
    some (buildCommand nix unit target .floating (some link))
  | _ => none

end Hydra.Agent.NixExecutionBoundary
