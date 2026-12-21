module

public import HydraWebLocal.Http
public import HydraWebLocal.Jobsets

/-! Shared configuration, loopback listener and process lifetime for the jobset gateways. -/

public section

namespace Hydra.Web.Command

open Lean Std.Async

private def toolPath (name : String) : IO String := do
  let some path ← IO.getEnv name
    | throw (IO.userError s!"supply config tools or set {name}")
  if path.isEmpty then throw (IO.userError s!"expected a path in {name}")
  return path

/-- Check the optional tools object before selecting the tools needed by this service. -/
def readTools (config : Json) : IO Json := do
  let fields ← IO.ofExcept config.getObj?
  match fields.get? "tools" with
  | none => pure (Json.mkObj [])
  | some value => do
    discard (IO.ofExcept value.getObj?)
    pure value

/-- Resolve the operator's explicit tools before the launcher's environment defaults. -/
def directConfig (config supplied : Json) : IO Jobsets.Config := do
  let mut tools ← IO.ofExcept supplied.getObj?
  for (field, environment) in [("iets", "HYDRA_WEB_IETS"), ("nix", "HYDRA_WEB_NIX"),
      ("nixStore", "HYDRA_WEB_NIX_STORE")] do
    unless tools.contains field do
      tools := tools.insert field (toJson (← toolPath environment))
  for (field, value) in [("store", "daemon"), ("storeDir", "/nix/store")] do
    unless tools.contains field do
      tools := tools.insert field (toJson value)
  IO.ofExcept (fromJson? (config.setObjVal! "tools" (Json.obj tools)))

private def serve (terminate interrupt : Signal.Waiter) (port : UInt16)
    (attempts : Option Hydra.Jobset.AttemptLogs.Reader) (routes : Option Http.Routes) (service : Jobsets.Service) : IO Bool :=
  Http.withServer service port (attempts := attempts) (routes := routes) fun server =>
    (Selectable.one #[
      .case server.waitShutdownSelector fun () => pure false,
      .case terminate.selector fun () => pure true,
      .case interrupt.selector fun () => pure true]).block

/-- Load the configuration before allocating signal handlers. Release service resources
before exiting on a signal, even if an RPC or delegated build remains pending. -/
def run (usage : String) (readConfig : Json → IO α)
    (use : Signal.Waiter → Signal.Waiter → α → IO Bool) (file : String) : IO Unit := do
  if file.startsWith "-" then throw (IO.userError usage)
  let config ← readConfig (← IO.ofExcept (Json.parse (← IO.FS.readFile file)))
  let terminate ← Signal.Waiter.mk .sigterm false
  let interrupt ← Signal.Waiter.mk .sigint false
  let interrupted ← try
    discard terminate.wait
    discard interrupt.wait
    use terminate interrupt config
  finally
    terminate.stop
    interrupt.stop
  if interrupted then IO.Process.forceExit 0

/-- Serve a configured jobset service on the requested IPv4 loopback port. -/
def listen (usage : String) (readConfig : Json → IO α)
    (withService : α → (Jobsets.Service → IO Bool) → IO Bool) (args : List String)
    (attempts : Option Hydra.Jobset.AttemptLogs.Reader := none)
    (routes : α → Option Http.Routes := fun _ => none) : IO Unit := do
  let start := fun file port => run usage readConfig
    (fun terminate interrupt config => withService config (serve terminate interrupt port attempts (routes config))) file
  match args with
  | ["--help"] | ["-h"] => IO.println usage
  | [file] => start file 8089
  | [file, portText] => do
    let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
    unless toString port == portText && 0 < port && port < UInt16.size do
      throw (IO.userError "expected a port in 1 through 65535")
    start file port.toUInt16
  | _ => throw (IO.userError usage)

end Hydra.Web.Command
