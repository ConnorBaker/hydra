module

public import HydraDelivery.NamedDelivery
import Std.Data.HashSet.Basic
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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

private def checkRoute (order : Order) (host receiver : String)
    (port maxBytes : Nat) : IO NamedReceipt.Claim := do
  let claim ← localClaim order
  unless order.receiver == receiver && !host.isEmpty && !host.contains '\x00' &&
      0 < port && port < UInt16.size && 0 < maxBytes && maxBytes < UInt32.size do
    throw (IO.userError "invalid named delivery route or receiver")
  return claim

/-- Decode the pinned sender inputs without accessing the source store. -/
public def sender (file orderFile : System.FilePath) : IO (Sender × Order) := do
  let config : Sender ← readExact file
  unless 0 < config.deadlineMs do throw (IO.userError "expected a positive delivery deadline")
  let order : Order ← readExact orderFile
  discard <| checkRoute order config.host config.receiver config.port config.maxBytes
  return (config, order)

/-- A caller cannot supply the receiving registry path over the wire. -/
public def listener (file orderFile : System.FilePath) : IO (Listener × Order) := do
  let config : Listener ← readExact file
  let order : Order ← readExact orderFile
  discard <| checkRoute order config.host config.receiver config.port config.maxBytes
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

/-- A protected sender configuration and an existing delivery state.
The sender file supplies the route and publishing program. -/
public structure Entry where
  /-- Path to this order’s publishing and receiver configuration. -/
  sender : String
  /-- Path to the existing sender state and its saved order. -/
  ack : String
  deriving FromJson, ToJson

/-- Each state authorizes its own order. Keep the inventory, sender files,
states and companions protected and free of filesystem aliases. -/
public structure Inventory where
  /-- Orders to revisit in this pass, in the listed order. -/
  entries : Array Entry
  deriving FromJson, ToJson

private def checkPath (path : String) : IO Unit := do
  unless path.startsWith "/" && !path.contains '\x00' &&
      ((path.splitOn "/").drop 1).all (fun part => !["", ".", ".."].contains part) do
    throw (IO.userError "expected canonical absolute named delivery paths")

/-- Reject duplicate or overlapping state names before opening any lock.
The same protected sender file can appear in multiple entries. -/
private def Inventory.check (inventory : Inventory) (file : System.FilePath) : IO Unit := do
  checkPath file.toString
  let mut reserved : Std.HashSet String := {file.toString}
  for row in inventory.entries do
    checkPath row.sender
    reserved := reserved.insert row.sender
  for row in inventory.entries do
    checkPath row.ack
    for name in [row.ack, row.ack ++ ".new", row.ack ++ ".lock"] do
      let (used, next) := reserved.containsThenInsert name
      if used then throw (IO.userError "overlapping named delivery paths")
      reserved := next

/-- Counts of newly recorded confirmations, valid historical records and
entries for which this pass could establish neither. -/
public structure Summary where
  /-- Entries for which this pass recorded confirmation. -/
  confirmed : Nat := 0
  /-- Entries with an already valid saved confirmation. -/
  skipped : Nat := 0
  /-- Entries for which this pass could establish neither result. -/
  unresolved : Nat := 0
  deriving ToJson, DecidableEq

/-- A successful local reconciliation either records a returned report or
recognizes a previously confirmed order without making another request. -/
public inductive Resolution where
  /-- The commit callback accepted a returned report. -/
  | confirmed
  /-- A matching report was already saved. -/
  | skipped

/-- Reconcile one checked order under the sender lock. A historical
confirmation needs no remote operation and says nothing about liveness. -/
public def retry (order : Order) (saved : Option Json) (call : Call)
    (stage : Publish) (commit : Json → IO Unit) : IO Resolution := do
  match saved with
  | some report =>
    if let .error reason := order.checkReport report then throw (IO.userError reason)
    return .skipped
  | none =>
    let report ← deliver order none call stage
    commit report
    return .confirmed

/-- Checking a valid saved confirmation skips all three callbacks. -/
public theorem retry_saved (order : Order) (call : Call) (stage : Publish)
    (commit : Json → IO Unit) {report : Json} {reference : String}
    (valid : order.checkReport report = .ok reference) :
    retry order (some report) call stage commit = pure .skipped := by
  simp only [retry, valid]

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A pending entry can count as confirmed only after the delivery
session returned and the commit callback succeeded on its exact report. -/
public theorem retry_pending {order : Order} {call : Call} {stage : Publish}
    {commit : Json → IO Unit} {s t : Token} {result : Resolution}
    (ok : retry order none call stage commit s = .ok result t) :
    result = .confirmed ∧ ∃ report u,
      deliver order none call stage s = .ok report u ∧ commit report u = .ok () t := by
  simp only [retry] at ok
  obtain ⟨report, _, delivered, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, saved, done⟩ := EST.bind_ok.mp rest
  cases done
  exact ⟨rfl, report, _, delivered, saved⟩

private def reconcileOne (row : Entry) (call : Sender → Call) (stage : Sender → Publish) :
    IO Resolution := do
  let config : Sender ← readExact row.sender
  unless 0 < config.deadlineMs do throw (IO.userError "expected a positive delivery deadline")
  let path := System.FilePath.mk row.ack
  withLock path do
    unless ← regular path do throw (IO.userError "missing named delivery state")
    let saved : Record ← readExact path
    let claim ← checkRoute saved.order config.host config.receiver config.port config.maxBytes
    unless claim.source.directory == config.directory do
      throw (IO.userError "unexpected named delivery source directory")
    retry saved.order saved.report (call config) (stage config) fun report =>
      save path { saved with report := some report }

/-- Visit each listed state once. Never start a delivery from missing
state. A busy lock, invalid state or uncertain attempt leaves other rows
eligible. Progress depends on each operation returning. -/
public def reconcile (file : System.FilePath) (call : Sender → Call)
    (stage : Sender → Publish) : IO Summary := do
  let inventory : Inventory ← readExact file
  inventory.check file
  let mut counts : Summary := {}
  for row in inventory.entries do
    match ← (reconcileOne row call stage).toBaseIO with
    | .ok .confirmed => counts := { counts with confirmed := counts.confirmed + 1 }
    | .ok .skipped => counts := { counts with skipped := counts.skipped + 1 }
    | .error cause =>
      discard <| (IO.eprintln s!"unresolved named delivery {repr row.ack}: {cause}").toBaseIO
      counts := { counts with unresolved := counts.unresolved + 1 }
  return counts

end Hydra.Controller.NamedDelivery.Command
