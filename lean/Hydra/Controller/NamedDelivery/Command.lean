module

public import Hydra.Controller.NamedDelivery

/-!
One protected state file per delivery. Keep the order, state file and receiver
history through restarts. The operator reserves the companion .new and .lock
names on a filesystem with atomic same-directory rename. The worker receipt
is trusted input tied to the selected grant by the caller. Observing its root
does not establish that association or authorize release.
-/

namespace Hydra.Controller.NamedDelivery.Command

open Lean Store

/-- Sender-local routing, worker registry and niks3 executable. -/
public structure Sender where
  host : String
  port : Nat
  maxBytes : Nat
  deadlineMs : Nat
  receiver : String
  directory : String
  publisher : String
  deriving FromJson, ToJson

/-- The receiver alone configures its registry, store access and cache. -/
public structure Listener where
  host : String
  port : Nat
  maxBytes : Nat
  receiver : String
  directory : String
  cache : String
  deriving FromJson, ToJson

private structure Record where
  order : Order
  report : Option Json
  deriving FromJson, ToJson

/-- Read a delivery document without silently dropping extra fields. -/
public def readExact [FromJson α] [ToJson α] (path : System.FilePath) : IO α := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let value : α ← IO.ofExcept (fromJson? json)
  unless json == toJson value do throw (IO.userError "unexpected named delivery fields")
  return value

private def localClaim (order : Order) : IO NamedReceipt.Claim := do
  let claim ← IO.ofExcept order.check
  let (_, work) ← IO.ofExcept (Agent.LaunchDescriptor.NamedCapacity.interpret order.descriptor)
  unless work.targetStore == some "local" && work.storeDir == some "/nix/store" do
    throw (IO.userError "expected a local named delivery source")
  return claim

private def checkedOrder (file : System.FilePath) (host receiver : String)
    (port maxBytes : Nat) : IO Order := do
  let order : Order ← readExact file
  discard <| localClaim order
  unless order.receiver == receiver && !host.isEmpty && !host.contains '\x00' &&
      0 < port && port < UInt16.size && 0 < maxBytes && maxBytes < UInt32.size do
    throw (IO.userError "invalid named delivery route or receiver")
  return order

/-- Decode the pinned sender inputs without accessing the source store. -/
public def sender (file orderFile : System.FilePath) : IO (Sender × Order) := do
  let config : Sender ← readExact file
  unless 0 < config.deadlineMs do throw (IO.userError "expected a positive delivery deadline")
  let order ← checkedOrder orderFile config.host config.receiver config.port config.maxBytes
  return (config, order)

/-- A caller cannot supply the receiving registry path over the wire. -/
public def listener (file orderFile : System.FilePath) : IO (Listener × Order) := do
  let config : Listener ← readExact file
  let order ← checkedOrder orderFile config.host config.receiver config.port config.maxBytes
  unless config.directory == order.directory && !config.cache.contains '\x00' do
    throw (IO.userError "unexpected receiving directory or cache")
  return (config, order)

/-- Check live source protection and the entire worker receipt before pushing
the selected path. Calling this requires local publisher configuration. -/
public def publish (config : Sender) (nix nixStore : System.FilePath) (order : Order) : IO Unit := do
  let claim ← localClaim order
  let directory := System.FilePath.mk config.directory
  let publisher := System.FilePath.mk config.publisher
  unless publisher.isAbsolute && !config.publisher.contains '\x00' && directory.isAbsolute &&
      !config.directory.contains '\x00' && claim.source.directory == config.directory do
    throw (IO.userError "unexpected source retention directory or publisher")
  let (registry, _) ← Retention.openLocal nix ⟨nixStore, "local"⟩ directory "local" "/nix/store"
  let .retained current ← registry.observeReference order.source.toUTF8 "publish"
    | throw (IO.userError "named delivery source retention is not active")
  unless current.handle.reference == order.source.toUTF8 &&
      current.observation.roots == #[claim.root] &&
      PublicationEvidence.sameMetadata current.observation.table claim.table do
    throw (IO.userError "named delivery source differs from worker receipt")
  -- The worker wrapper clears PATH. niks3 runs the local nix by name.
  let some bin := nix.parent | throw (IO.userError "missing Nix executable directory")
  let pushed ← IO.Process.output {
    cmd := config.publisher, args := #["push", claim.root.path]
    env := #[("NIX_REMOTE", some "local"), ("PATH", some bin.toString)] }
  unless pushed.exitCode == 0 do throw (IO.userError "named delivery cache publication failed")

/-- Missing is distinct from an inaccessible path or a symlink. -/
public def regular (path : System.FilePath) : IO Bool := do
  match ← path.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return false
  | .error error => throw error
  | .ok info =>
    unless info.type == .file do throw (IO.userError "expected a regular named delivery file")
    return true

/-- Publish a complete JSON value by same-directory rename under the caller’s lock. -/
public def save [ToJson α] (path : System.FilePath) (value : α) : IO Unit := do
  let staging := System.FilePath.mk (path.toString ++ ".new")
  discard <| regular staging
  IO.FS.withFile staging .write fun file => do
    file.putStr (toJson value).compress
    file.flush
  IO.FS.rename staging path

/-- Cooperating local writers reserve one companion lock per protected file. -/
public def withLock (path : System.FilePath) (action : IO α) : IO α := do
  let lock := System.FilePath.mk (path.toString ++ ".lock")
  discard <| regular lock
  IO.FS.withFile lock .append fun handle => do
    unless ← handle.tryLock do throw (IO.userError "named delivery is in progress")
    try
      action
    finally handle.unlock

private def recover (order : Order) (path : System.FilePath) : IO (Option String) := do
  let saved : Record ← readExact path
  unless saved.order == order do throw (IO.userError "named delivery order changed")
  match saved.report with
  | none => return none
  | some report => return ← IO.ofExcept (order.checkReport report)

/-- Pin the order before probing. A known receipt permits only observation.
Keep the first confirmation intact and return a fresh report on every success. -/
public def run (order : Order) (path : System.FilePath) (observeOnly : Bool)
    (call : Call) (stage : Publish) : IO Json := do
  unless path.isAbsolute && !path.toString.contains '\x00' do
    throw (IO.userError "expected an absolute named delivery state path")
  if observeOnly then
    unless ← regular path do throw (IO.userError "missing named delivery state")
    let some reference ← recover order path | throw (IO.userError "no confirmed named delivery")
    return ← deliver order (some reference) call stage
  withLock path do
    let expected ← if ← regular path then recover order path else do
      save path (Record.mk order none)
      pure none
    let report ← deliver order expected call stage
    if expected.isNone then save path (Record.mk order (some report))
    return report

end Hydra.Controller.NamedDelivery.Command
