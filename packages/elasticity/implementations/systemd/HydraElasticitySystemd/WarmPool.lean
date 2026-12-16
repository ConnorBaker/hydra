module

public import HydraElasticity.WarmPool
public import HydraElasticity.WarmPool.Lifecycle
import all HydraElasticity.WarmPool.Lifecycle
public import HydraWorkerRecovery.WorkerInstance
public import Lean.Data.Json
import all Init.System.IO
import all Init.System.ST

/-! One protected host and systemd service. The actuator is the only writer.
No automatic restart, competing manager, unit alias, boot activation, reused
InvocationID, journal rollback or lock replacement. The operator supplies a
private directory and a permanent regular lock file. Same-directory rename
and flush cover process loss only. An ambiguous effect requires independent
fencing before repair. Physical retirement is the caller's responsibility. -/

namespace Hydra.Controller.WarmPool.Systemd

open Hydra.Agent (WorkerInstance)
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
  (toJson (⟨v.installation, v.claimant, v.owner, v.revision,
    v.actor.map (·.text)⟩ : Stamp)).compress

private def decode (text : String) : IO Version := do
  let v : Stamp ← IO.ofExcept ((Json.parse text).bind fromJson?)
  let actor ← v.actor.mapM fun value => IO.ofExcept (WorkerInstance.parse value)
  let version := Version.mk v.installation v.claimant v.owner v.revision actor
  unless encode version == text do throw (IO.userError "noncanonical worker version")
  return version

private structure Record where
  version : String
  pending : Option Bool
  prior : Option (String × Bool)
  deriving FromJson, ToJson

private def record : State → Record
  | .pending r => ⟨encode r.before, some r.desired, none⟩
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
  unless v.installation == c.identity && v.claimant == c.claimant do
    throw (IO.userError "crossed worker installation")
  let some (text, desired) := row.prior | return (v, none)
  let r := Request.mk (← decode text) desired
  unless acknowledge r v.actor == some (.stable v (some r)) do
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
  unless (← current c) == v.actor do throw (IO.userError "worker occurrence changed")

/-- Explicit, one-time installation for an inactive unit with a fresh ID. -/
public def install (c : Config) : IO Unit := withLock c do
  if (← regular c.journal) || (← current c).isSome then
    throw (IO.userError "worker installation is not empty")
  save c (.stable ⟨c.identity, c.claimant, 0, 0, none⟩ none)

/-- Independently reread the live occurrence and the retained comparison token. -/
public def inspect (c : Config) : IO String := withLock c do
  let (v, _) ← readStable c
  confirm c v
  return encode v

/-- A replacement controller must present the observed token. Delayed
handoffs cannot silently supersede a newer controller. -/
public def acquire (c : Config) (expected : String) : IO Nat := withLock c do
  let (v, prior) ← readStable c
  let some next := replace (.stable v prior) (← decode expected)
    | throw (IO.userError "superseded worker owner")
  confirm c v
  save c next
  return v.owner + 1

/-- Exact last acknowledgment, independently of the live unit. No new effect. -/
public def acknowledged (c : Config) (expected : String) (desired : Bool) : IO Bool := withLock c do
  let (v, prior) ← readStable c
  return (receipt (.stable v prior) ⟨← decode expected, desired⟩).isSome

private def owned (c : Config) (owner : Nat) (claimant : UInt64) : IO (Version × Option Request) := do
  let (v, prior) ← readStable c
  unless owner > 0 && owner == v.owner && claimant == v.claimant do
    throw (IO.userError "stale worker owner or wrong claimant")
  return (v, prior)

private def applyLocked (c : Config) (v : Version) (prior : Option Request) (r : Request)
    (authorize : Request → IO Unit) : IO Unit := do
  let desired := r.desired
  let some pending := beginWrite (.stable v prior) r
    | throw (IO.userError "stale worker version")
  authorize r
  confirm c v
  save c pending
  if desired != v.actor.isSome then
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
  let some (.stable next none) := replace (.stable v prior) (← decode expected)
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
    let some actor := v.actor | return ⟨encode v, false, none⟩
    let serving ← ready actor
    confirm c v
    return ⟨encode v, true, if serving then some actor else none⟩
  set claimant expected desired := withLock c do
    let (v, prior) ← owned c owner claimant
    let r := Request.mk (← decode expected) desired
    applyLocked c v prior r authorize

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {c : Config} {s t : Token} {α : Type} {result : α}

private theorem finally_ok {x : IO α} {cleanup : IO Unit}
    (ok : tryFinally x cleanup s = .ok result t) :
    ∃ u, x s = .ok result u ∧ cleanup u = .ok () t := by
  change (tryFinally' x (fun _ => cleanup) >>= fun r => pure r.1 : IO α) s = _ at ok
  obtain ⟨⟨v, _⟩, w, fin, eq⟩ := EST.bind_ok.mp ok
  change EST.Out.ok v w = _ at eq
  cases eq
  conv at fin => lhs; whnf
  split at fin <;> split at fin <;> cases fin
  exact ⟨_, by assumption, by assumption⟩

/-- The initial file check precedes opening the permanent lock. -/
public def LockChecked (c : Config) (s t : Token) : Prop :=
  regular (System.FilePath.mk (c.journal.toString ++ ".lock")) s = .ok true t

private theorem locked {x : IO α} (ok : withLock c x s = .ok result t) :
    ∃ h a b d e,
      LockChecked c s a ∧
      IO.FS.Handle.mk (System.FilePath.mk (c.journal.toString ++ ".lock")) .append a = .ok h b ∧
      h.tryLock true b = .ok true d ∧ x d = .ok result e ∧ h.unlock e = .ok () t := by
  unfold withLock IO.FS.withFile at ok
  obtain ⟨valid, _, regularFile, checked⟩ := EST.bind_ok.mp ok
  split at checked
  · rename_i configured
    have validFile := (Bool.and_eq_true_iff.mp configured).2
    subst valid
    obtain ⟨h, b, opened, body⟩ := EST.bind_ok.mp checked
    obtain ⟨yes, d, locked, rest⟩ := EST.bind_ok.mp body
    cases yes
    · cases rest
    obtain ⟨e, run, unlock⟩ := finally_ok rest
    exact ⟨h, _, b, d, e, regularFile, opened, locked, run, unlock⟩
  · cases checked

/-- The observed version is compared and confirmed before any caller IO.
The owner changes while the worker lifetime and revision stay fixed. -/
public def Comparison (c : Config) (expected : String) (v : Version)
    (s t : Token) : Prop :=
  ∃ prior a b d, readStable c s = .ok (v, prior) a ∧
    decode expected a = .ok v b ∧ confirm c v b = .ok () d ∧
    save c (.stable {v with owner := v.owner + 1} none) d = .ok () t

/-- The decision token is consumed exactly once within this turn.
A no-effect callback still has to confirm the observed lifetime. -/
public def Applied (c : Config) (v : Version) (effect : Option Bool) (s t : Token) : Prop :=
  match effect with
  | none => confirm c v s = .ok () t
  | some desired => applyLocked c v none ⟨v, desired⟩ (fun _ => pure ()) s = .ok () t

/-- A successful turn connects the exact callback and its effect under
the same lock. Lock integrity and exclusive manager custody are external. -/
public theorem turn_ok {expected : String} {choose : Version → IO (Option Bool × α)}
    (ok : turn c expected choose s = .ok result t) :
    ∃ h a b d v u effect w e,
      LockChecked c s a ∧
      IO.FS.Handle.mk (System.FilePath.mk (c.journal.toString ++ ".lock")) .append a = .ok h b ∧
      h.tryLock true b = .ok true d ∧ Comparison c expected v d u ∧
      choose {v with owner := v.owner + 1} u = .ok (effect, result) w ∧
      Applied c {v with owner := v.owner + 1} effect w e ∧ h.unlock e = .ok () t := by
  unfold turn at ok
  obtain ⟨h, a, b, d, e, checkedFile, opened, enter, body, unlock⟩ := locked ok
  obtain ⟨⟨v, prior⟩, p, observed, step⟩ := EST.bind_ok.mp body
  obtain ⟨request, q, decoded, cmp⟩ := EST.bind_ok.mp step
  by_cases same : v = request
  · subst request
    simp only [replace, ↓reduceIte] at cmp
    obtain ⟨_, r, current, checked⟩ := EST.bind_ok.mp cmp
    obtain ⟨_, u, saved, ready⟩ := EST.bind_ok.mp checked
    obtain ⟨⟨effect, answer⟩, w, callback, act⟩ := EST.bind_ok.mp ready
    refine ⟨h, a, b, d, v, u, effect, w, e, checkedFile, opened, enter,
      ⟨prior, p, q, r, observed, decoded, current, saved⟩, ?_⟩
    cases effect <;> obtain ⟨_, _, applied, endState⟩ := EST.bind_ok.mp act <;>
      cases endState <;> exact ⟨callback, applied, unlock⟩
  · simp only [replace, same, ↓reduceIte] at cmp; cases cmp

/-- The synchronous manager command lies between a recorded pending
request and the observation of absence. Only then is the receipt saved. -/
public def Stopped (c : Config) (v : Version) (s t : Token) : Prop :=
  let r : Request := ⟨v, false⟩
  let after := {v with revision := v.revision + 1, actor := none}
  ∃ a b output d e, confirm c v s = .ok () a ∧
    save c (.pending r) a = .ok () b ∧
    IO.Process.run {cmd := c.systemctl.toString, args := #["stop", c.unit]} none b = .ok output d ∧
    current c d = .ok none e ∧ acknowledge r none = some (.stable after (some r)) ∧
    save c (.stable after (some r)) e = .ok () t

/-- Specialize only to a live version and an actual Stop decision. A
pending record alone cannot establish command delivery or completion. -/
public theorem Applied.stopped {v : Version} {live : WorkerInstance}
    (applied : Applied c v (some false) s t) (present : v.actor = some live) :
    Stopped c v s t := by
  simp only [Applied, applyLocked, beginWrite, ↓reduceIte, present, Option.isSome_some,
    Bool.false_eq_true, ne_eq, not_false_eq_true, bne_iff_ne] at applied
  obtain ⟨_, _, pureOk, step⟩ := EST.bind_ok.mp applied
  cases pureOk
  obtain ⟨_, a, same, next⟩ := EST.bind_ok.mp step
  obtain ⟨_, b, saved, manager⟩ := EST.bind_ok.mp next
  obtain ⟨_, d, call, observe⟩ := EST.bind_ok.mp manager
  obtain ⟨output, _, ran, done⟩ := EST.bind_ok.mp call
  cases done
  obtain ⟨actor, e, current, ack⟩ := EST.bind_ok.mp observe
  cases actor with
  | none => exact ⟨a, b, output, d, e, same, saved, ran, current, rfl, ack⟩
  | some actor => cases ack

/-- The protected comparison pins the configured claimant as well as
the entire observed version. -/
public theorem Comparison.version {expected v}
    (h : Comparison c expected v s t) : encode v = expected ∧
    v.installation = (toJson (c.installation, c.unit)).compress ∧ v.claimant = c.claimant := by
  obtain ⟨prior, a, _, _, read, parsed, _⟩ := h
  constructor
  · unfold decode at parsed
    obtain ⟨_, _, _, parsing⟩ := EST.bind_ok.mp parsed
    obtain ⟨_, _, _, canonical⟩ := EST.bind_ok.mp parsing
    split at canonical
    · rename_i eq
      cases canonical
      exact eq_of_beq eq
    · cases canonical
  unfold readStable at read
  obtain ⟨b, _, _, file⟩ := EST.bind_ok.mp read
  cases b
  · cases file
  obtain ⟨_, _, _, raw⟩ := EST.bind_ok.mp file
  obtain ⟨_, _, _, row⟩ := EST.bind_ok.mp raw
  split at row
  · obtain ⟨seen, _, _, installation⟩ := EST.bind_ok.mp row
    split at installation
    · rename_i id
      obtain ⟨identity, who⟩ := Bool.and_eq_true_iff.mp id
      split at installation
      · obtain ⟨_, _, _, final⟩ := EST.bind_ok.mp installation
        split at final <;> cases final
        exact ⟨eq_of_beq identity, eq_of_beq who⟩
      · cases installation; exact ⟨eq_of_beq identity, eq_of_beq who⟩
    · cases installation
  · cases row

end Hydra.Controller.WarmPool.Systemd
