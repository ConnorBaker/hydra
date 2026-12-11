module

public import Init.System.IO

/-! Store operations delegated to Nix with explicit store selectors.
Queries report the paths known to the selected store.
-/

namespace Hydra.Store.Nix

public structure Client where
  /-- Path to the Nix-provided `nix-store` executable. -/
  executable : System.FilePath
  /-- Store selector passed to Nix, such as `daemon`. -/
  store : String

private def Client.query (client : Client) (operation path : String) : IO (Array String) := do
  let result ← IO.Process.output {
    cmd := client.executable.toString
    args := #["--store", client.store, "--query", operation, "--", path]
  }
  if result.exitCode != 0 then
    throw (IO.userError
      s!"nix-store {operation} for {path} exited with code {result.exitCode}\n{result.stderr}")
  return ((result.stdout.splitOn "\n").filter (fun line => !line.isEmpty)).toArray

/-- The direct reference paths reported by the selected Nix store. -/
public def Client.references (client : Client) (path : String) : IO (Array String) :=
  client.query "--references" path

/-- The prerequisite paths Nix reports for a root, including the root itself. -/
public def Client.requisites (client : Client) (path : String) : IO (Array String) :=
  client.query "--requisites" path

private def Client.copy (source : Client) (nix : System.FilePath) (destination : Client)
    (options : Array String) (path : String) : IO Unit := do
  let result ← IO.Process.output {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "copy", "--from", source.store,
      "--to", destination.store] ++ options ++ #["--", path]
  }
  if result.exitCode != 0 then
    throw (IO.userError
      s!"nix copy of {path} from {source.store} to {destination.store} exited with code {result.exitCode}\n{result.stderr}")

/-- Ask Nix to copy a path and its references between the two selected stores.
Nix applies the configured trust policy. Query the destination separately to
observe availability there. -/
public def Client.copyTo (source : Client) (nix : System.FilePath) (destination : Client)
    (path : String) : IO Unit :=
  source.copy nix destination #[] path

/-- Ask Nix to copy a derivation object and its referenced closure to a
selected store. The path is interpreted in the shared store namespace.
The command selects the derivation itself. Nix applies its configured trust
policy, and a failed transfer can have registered part of the closure. -/
public def Client.copyDerivationTo (source : Client) (nix : System.FilePath) (destination : Client)
    (path : String) : IO Unit :=
  source.copy nix destination #["--derivation"] path

end Hydra.Store.Nix
