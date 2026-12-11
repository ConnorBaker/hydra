import Hydra.Web.Http
import Hydra.Web.Jobsets.Remote

open Lean Hydra.Web

private def usage := "usage: hydra-web-gateway CONFIG [PORT] (default 8089, IPv4 loopback)"

private def toolPath (name : String) : IO String := do
  let some path ← IO.getEnv name
    | throw (IO.userError s!"supply config tools or set {name}")
  if path.isEmpty then throw (IO.userError s!"expected a path in {name}")
  return path

private def readConfig (file : System.FilePath) : IO (Jobsets.Config × Option Jobsets.RemoteConfig) := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let fields ← IO.ofExcept config.getObj?
  let remote ← IO.ofExcept ((fields.get? "remote").mapM fromJson?)
  let config ← match config.getObjVal? "tools" with
  | .ok _ => pure config
  | .error _ => do
    let tools := Json.mkObj [
      ("iets", toJson (← toolPath "HYDRA_WEB_IETS")),
      ("nix", toJson (← toolPath "HYDRA_WEB_NIX")),
      ("nixStore", toJson (← toolPath "HYDRA_WEB_NIX_STORE")),
      ("store", toJson "daemon"),
      ("storeDir", toJson "/nix/store")
    ]
    pure (config.setObjVal! "tools" tools)
  return (← IO.ofExcept (fromJson? config), remote)

private def run (file portText : String) : IO Unit := do
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  unless 0 < port && port < UInt16.size do
    throw (IO.userError "expected a port in 1 through 65535")
  let (config, remote) ← readConfig file
  let service ← match remote with
    | none => Jobsets.openService config
    | some remote => Jobsets.openRemoteService config remote
  Http.serve service port.toUInt16

def main : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | [file] => run file "8089"
  | [file, port] => run file port
  | _ => throw (IO.userError usage)
