module

public import HydraElasticity.WarmPool
public import HydraElasticity.WarmPool.Lifecycle
public import HydraWorkerRecovery.WorkerInstance
public import Lean.Data.Json

/-! One protected host and systemd service. The actuator is the only writer.
No automatic restart, competing manager, unit alias, boot activation, reused
InvocationID, journal rollback or lock replacement. The operator supplies a
private directory and a permanent regular lock file. Same-directory rename
and flush cover process loss only. An ambiguous effect requires independent
fencing before repair. Physical retirement is the caller's responsibility. -/

namespace Hydra.Controller.WarmPool.Systemd

open Hydra.Agent (WorkerInstance)
open Hydra.Semantics.FencedCell

open Lifecycle

open Lean (Json FromJson ToJson fromJson? toJson)

/-- The installation ID must be unique and retained independently. -/
public structure Config where
  /-- Fresh operator-issued identity for this installation. -/
  installation : String
  /-- Stable worker key for this service. -/
  claimant : UInt64
  /-- Canonical systemd service name including its suffix. -/
  unit : String
  /-- Absolute protected path with companion .lock and .new files. -/
  journal : System.FilePath
  /-- Absolute path to the trusted synchronous manager client. -/
  systemctl : System.FilePath
  deriving FromJson

private def Config.identity (c : Config) :=
  (toJson (c.installation, c.unit)).compress

private structure Stamp where
  installation : String
  claimant : UInt64
  owner : Nat
  revision : Nat
  actor : Option String
  deriving FromJson, ToJson

/-- Canonical comparison token returned by inspection. -/
public def encode (v : Version) : String :=
  (toJson (⟨v.value.installation, v.value.claimant, v.owner, v.revision,
    v.value.actor.map (·.text)⟩ : Stamp)).compress

private def decode (text : String) : IO Version := do
  let v : Stamp ← IO.ofExcept ((Json.parse text).bind fromJson?)
  let actor ← v.actor.mapM fun value => IO.ofExcept (WorkerInstance.parse value)
  let version : Version := ⟨v.owner, v.revision, ⟨v.installation, v.claimant, actor⟩⟩
  unless encode version == text do throw (IO.userError "noncanonical worker version")
  return version

private structure Record where
  version : String
  pending : Option Bool
  prior : Option (String × Bool)
  deriving FromJson, ToJson

private def record : State → Record
  | .pending _ r => ⟨encode r.before, some r.desired, none⟩
  | .stable v prior => ⟨encode v, none, prior.map fun r => (encode r.before, r.desired)⟩

private def regular (path : System.FilePath) : IO Bool := do
  match ← path.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return false
  | .error error => throw error
  | .ok info =>
    unless info.type == .file do throw (IO.userError "expected a regular actuator file")
    return true

-- The actuator holds this descriptor itself, including through acknowledgment.

private def withLock (c : Config) (act : IO α) : IO α := do
  let lock := System.FilePath.mk (c.journal.toString ++ ".lock")
  unless !c.installation.isEmpty && c.systemctl.isAbsolute && c.journal.isAbsolute &&
      c.unit.endsWith ".service" && !c.unit.startsWith "-" &&
      c.unit.toList.all (fun ch => ch.isAlphanum || "._-".toList.contains ch) &&
      (← regular lock) do throw (IO.userError "invalid fixed worker installation or lock")
  IO.FS.withFile lock .append fun handle => do
    unless ← handle.tryLock do throw (IO.userError "worker actuator busy")
    try act finally handle.unlock

private def save (c : Config) (s : State) : IO Unit := do
  let staging := System.FilePath.mk (c.journal.toString ++ ".new")
  discard <| regular staging
  IO.FS.withFile staging .write fun file => do
    file.putStr (toJson (record s)).compress
    file.flush
  IO.FS.rename staging c.journal

private def readStable (c : Config) : IO (Version × Option Request) := do
  unless ← regular c.journal do throw (IO.userError "missing worker journal")
  let bytes ← IO.FS.readFile c.journal
  let row : Record ← IO.ofExcept ((Json.parse bytes).bind fromJson?)
  unless (toJson row).compress == bytes && row.pending.isNone do
    throw (IO.userError "invalid or unresolved worker journal")
  let v ← decode row.version
  unless v.value.installation == c.identity && v.value.claimant == c.claimant do
    throw (IO.userError "crossed worker installation")
  let some (text, desired) := row.prior | return (v, none)
  let r := Request.mk (← decode text) desired
  unless acknowledge r v.value.actor == some (.stable v (some r)) do
    throw (IO.userError "invalid worker receipt")
  return (v, some r)

private def control (c : Config) (args : Array String) : IO String :=
  IO.Process.run { cmd := c.systemctl.toString, args := args.push c.unit }

-- Only the supervised process is observed here. Neither routing nor execution
-- boundary quiescence follows from these properties.

private def sample (c : Config) : IO (Option WorkerInstance × Nat × String) := do
  let output ← control c #["show", "--all", "-p", "Id,LoadState,Restart,ActiveState,MainPID,InvocationID,ControlGroup"]
  let field (name : String) : IO String := do
    let key := name ++ "="
    let [line] := (output.splitOn "\n").filter (·.startsWith key)
      | throw (IO.userError s!"missing or duplicate systemd property {name}")
    return (line.dropPrefix key).toString
  unless (← field "Id") == c.unit && (← field "LoadState") == "loaded" &&
      (← field "Restart") == "no" do throw (IO.userError "unexpected worker unit or restart policy")
  let some pid := (← field "MainPID").toNat? | throw (IO.userError "invalid worker PID")
  match ← field "ActiveState" with
  | "inactive" => if pid == 0 then return (none, 0, "")
  | "active" =>
    let id ← field "InvocationID"
    if pid > 0 && id.length == 32 && id.toList.all (fun x => x.isDigit || ('a' ≤ x && x ≤ 'f')) &&
        id.toList.any (· != '0') then
      return (some (← IO.ofExcept (WorkerInstance.parse id)), pid, ← field "ControlGroup")
  | _ => pure ()
  throw (IO.userError "unconfirmed worker occurrence")

private def current (c : Config) : IO (Option WorkerInstance) :=
  Prod.fst <$> sample c

/-- Require one wildcard IPv4 listener owned by this exact MainPID in
the unit's cgroup. Recheck both observations around the caller's probe.
Assume exclusive custody of the listener and pinned routes. -/
public def serving (c : Config) (actor : WorkerInstance) (ss : System.FilePath)
    (port : Nat) (probe : IO Bool) : IO Bool := do
  unless ss.isAbsolute && 0 < port && port < UInt16.size do
    throw (IO.userError "invalid managed host listener configuration")
  let observe : IO (Option (Nat × String)) := do
    let (observed, pid, group) ← sample c
    unless observed == some actor && group.startsWith "/" && group != "/" do
      throw (IO.userError "unconfirmed managed worker unit")
    let members ← IO.FS.readFile s!"/sys/fs/cgroup{group}/cgroup.procs"
    unless (members.splitOn "\n").contains (toString pid) do
      throw (IO.userError "managed worker outside the observed control group")
    let raw ← IO.Process.run {
      cmd := ss.toString
      args := #["-H", "-4", "-lntp", s!"sport = :{port}"]}
    let [row] := raw.trimAscii.toString.splitOn "\n" | return none
    let fields := (row.splitOn " ").filter (!·.isEmpty)
    let [_, owner] := row.splitOn "pid=" | return none
    unless fields[3]? == some s!"0.0.0.0:{port}" && owner.startsWith s!"{pid}," do return none
    return some (pid, group)
  let some before ← observe | return false
  if !(← probe) then return false
  return (← observe) == some before

private def confirm (c : Config) (v : Version) : IO Unit := do
  unless (← current c) == v.value.actor do throw (IO.userError "worker occurrence changed")

/-- Explicit, one-time installation for an inactive unit with a fresh ID. -/
public def install (c : Config) : IO Unit := withLock c do
  if (← regular c.journal) || (← current c).isSome then
    throw (IO.userError "worker installation is not empty")
  save c (.stable ⟨0, 0, ⟨c.identity, c.claimant, none⟩⟩ none)

/-- Independently reread the live occurrence and the retained comparison token. -/
public def inspect (c : Config) : IO String := withLock c do
  let (v, _) ← readStable c
  confirm c v
  return encode v

/-- A replacement controller must present the observed token. Delayed
handoffs cannot silently supersede a newer controller. -/
public def acquire (c : Config) (expected : String) : IO Nat := withLock c do
  let (v, prior) ← readStable c
  let some next := TwoPhaseCAS.replace (.stable v prior) (← decode expected)
    | throw (IO.userError "superseded worker owner")
  confirm c v
  save c next
  return v.owner + 1

/-- Exact last acknowledgment, independently of the live unit. No new effect. -/
public def acknowledged (c : Config) (expected : String) (desired : Bool) : IO Bool := withLock c do
  let (v, prior) ← readStable c
  return (TwoPhaseCAS.receipt (.stable v prior) ⟨← decode expected, desired⟩).isSome

private def owned (c : Config) (owner : Nat) (claimant : UInt64) : IO (Version × Option Request) := do
  let (v, prior) ← readStable c
  unless owner > 0 && owner == v.owner && claimant == v.value.claimant do
    throw (IO.userError "stale worker owner or wrong claimant")
  return (v, prior)

private def applyLocked (c : Config) (v : Version) (prior : Option Request) (r : Request)
    (authorize : Request → IO Unit) : IO Unit := do
  let desired := r.desired
  let some pending := TwoPhaseCAS.beginWrite (.stable v prior) r.before r
    | throw (IO.userError "stale worker version")
  authorize r
  confirm c v
  save c pending
  if desired != v.value.actor.isSome then
    discard <| control c #[if desired then "start" else "stop"]
  let some next := acknowledge r (← current c)
    | throw (IO.userError "unconfirmed worker transition")
  save c next

/-- Consume one observation and hold the actuator lock across handoff,
the caller's whole decision and any manager effect. The decision must
check authority for this precise occurrence. Pending records cannot even
enter the callback. A no-effect turn still fences the previous owner. -/
public def turn (c : Config) (expected : String)
    (decide : Version → IO (Option Bool × α)) : IO α := withLock c do
  let (v, prior) ← readStable c
  let some (.stable next none) := TwoPhaseCAS.replace (.stable v prior) (← decode expected)
    | throw (IO.userError "superseded worker turn")
  confirm c v
  save c (.stable next none)
  let (effect, result) ← decide next
  if let some desired := effect then
    applyLocked c next none ⟨next, desired⟩ (fun _ => pure ())
  else
    confirm c next
  return result

/-- The caller authenticates readiness for the observed lifetime and
authorizes each effect under the same lock. An acknowledgment is recorded
only after synchronous completion and a second observation. -/
public def provider (c : Config) (owner : Nat) (ready : WorkerInstance → IO Bool)
    (authorize : Request → IO Unit) : Provider where
  observe claimant := withLock c do
    let (v, _) ← owned c owner claimant
    confirm c v
    let some actor := v.value.actor | return ⟨encode v, false, none⟩
    let serving ← ready actor
    confirm c v
    return ⟨encode v, true, if serving then some actor else none⟩
  set claimant expected desired := withLock c do
    let (v, prior) ← owned c owner claimant
    let r := Request.mk (← decode expected) desired
    applyLocked c v prior r authorize

end Hydra.Controller.WarmPool.Systemd
