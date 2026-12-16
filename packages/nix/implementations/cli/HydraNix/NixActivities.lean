module

public import HydraJobsetApi.Store.Realization.Activity.Types
import HydraNix.Nix.Path
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet.Basic

/-! Observe paths from one Nix build's internal JSON log. A separate
opt-in sink receives only the selected build's log lines. Neither activity
observer receives message text, builder output or connection details.
The trusted Nix client supplies the activity stream and its ID discipline. -/

namespace Hydra.Agent.NixActivities

open Lean Hydra.Store.Realization

/-- Called once after the process returns if its stderr supplied usable evidence. -/
public abbrev Observer := Hydra.Store.Realization.Observer

private def subject? (dir : System.FilePath) (kind : ActivityKind) (event : Json) : Option String := do
  let fields ← (event.getObjValAs? (Array Json) "fields").toOption
  let path ← (← fields[0]?).getStr?.toOption
  let name ← Hydra.Store.Nix.pathName? dir path
  guard (kind != .build || name.endsWith ".drv")
  return path

private def activityKind : Nat → Option ActivityKind
  | 105 => some .build
  | 108 => some .substitute
  | 100 => some .copy
  | _ => none

private structure Trace where
  seen : Std.HashSet Nat := {}
  openRows : Std.HashMap Nat (Nat × Option Nat) := {}
  rows : Array Activity := #[]
  scope : Bool := false

private def Trace.next (trace : Trace) (dir : System.FilePath) (line : String)
    (received : Option Nat := none) : Option Trace := do
  -- The normal Nix encoding puts the action first. Avoid decoding builder
  -- output and progress records. Other key orders take the JSON path.
  unless line.startsWith "@nix " do return trace
  if line.startsWith "@nix {\"action\":\"result\"," || line.startsWith "@nix {\"action\":\"msg\"," then
    return trace
  let event ← (Json.parse (line.drop 5).toString).toOption
  let action ← (event.getObjValAs? String "action").toOption
  unless action == "start" || action == "stop" do return trace
  let id ← (event.getObjValAs? Nat "id").toOption
  let ⟨seen, openRows, rows, scope⟩ := trace
  if action == "stop" then
    let some (i, started) := openRows[id]? | return trace
    let observedElapsedMs := do
      let first ← started
      let last ← received
      guard (first ≤ last)
      return last - first
    let closed := rows.modify i fun row => { row with closed := true, observedElapsedMs }
    return ⟨seen, openRows.erase id, closed, scope⟩
  guard (!seen.contains id)
  let seen := seen.insert id
  let code ← (event.getObjValAs? Nat "type").toOption
  let some kind := activityKind code | return ⟨seen, openRows, rows, scope || code == 102⟩
  let subject ← subject? dir kind event
  return ⟨seen, openRows.insert id (rows.size, received), rows.push { kind, subject, closed := false }, scope⟩

private def Trace.observed (trace : Trace) : Option (Array Activity) :=
  if trace.scope || !trace.rows.isEmpty then some trace.rows else none

/-- Observe build, substitution and copy starts in order, preserving repetitions.
A stop closes only its own ID. It says nothing about success. A realization
scope without these starts can yield an empty array, even on failure. A
start without a stop remains open in the observation. -/
public def parse (dir : System.FilePath) (stderr : String) : Option (Array Activity) := do
  let mut trace : Trace := {}
  for line in stderr.split '\n' do
    trace ← trace.next dir line.toString
  trace.observed

/-- Starts append one row and matching stops remove one open ID. A scope
alone can change absence to an observed empty array. Skip unrelated records
without comparing every row or exposing diagnostic text. -/
private def Trace.changed (old next : Trace) : Bool :=
  old.rows.size != next.rows.size || old.openRows.size != next.openRows.size ||
    (old.rows.isEmpty && old.scope != next.scope)

/-- The caller supplies an independent, fresh identity for this one Nix
invocation. Nix activity IDs are meaningful only inside that stream. -/
public structure Target where
  /-- Fresh caller identity for the observed command. -/
  invocation : String
  /-- Derivation selected for this request. -/
  derivationPath : String
  /-- Requested output within the derivation. -/
  output : String
  deriving DecidableEq

/-- A selected build activity in one trusted internal JSON stream. The
ordinal refers to the final activity trace. The requested output identifies
the demand. Builder messages can concern the whole derivation. Nix supplies
the activity identity and may share physical work between calls. -/
public structure Transcript where
  private mk ::
  /-- Original invocation and selection. -/
  target : Target
  /-- Identifier on the matching start, log lines and stop. -/
  activityId : Nat
  /-- Zero-based position in the final activity trace. -/
  ordinal : Nat
  /-- Observed type-101 lines, each followed by a newline. -/
  text : String

/-- Look up an explicitly retained occurrence without a current-log fallback. -/
public def Transcript.read? (capture : Transcript) (expected : Target) (id ordinal : Nat) :
    Option String :=
  if capture.target = expected ∧ capture.activityId = id ∧ capture.ordinal = ordinal then
    some capture.text
  else none

/-- A repeated derivation, even with reused activity IDs and equal bytes,
cannot answer for a distinct invocation. -/
public theorem Transcript.read_iff (capture : Transcript) (expected : Target) (id ordinal : Nat)
    (text : String) :
    capture.read? expected id ordinal = some text ↔
      capture.target = expected ∧ capture.activityId = id ∧ capture.ordinal = ordinal ∧
      capture.text = text := by
  simp [read?, and_assoc]

/-- An opt-in, private sink. The process exit code is independent of
transcript availability and is not the outcome of an individual activity. -/
public abbrev Record := UInt32 → Option Transcript → BaseIO Unit

private structure Collector where
  target : Target
  selected : Option (Nat × Nat) := none
  text : String := ""

private def limit := 64 * 1024

-- Use the same open IDs and ordinals as the path observer. Never assign an
-- anonymous message or a dependency's output to the selected derivation.
private def Collector.next (c : Collector) (before after : Trace) (line : String) :
    Option Collector := do
  unless line.startsWith "@nix " do return c
  guard (line.endsWith "\n")
  let event ← (Json.parse (line.drop 5).toString).toOption
  match ← (event.getObjValAs? String "action").toOption with
  | "start" =>
    let ordinal := before.rows.size
    let some row := after.rows[ordinal]? | return c
    unless row.kind == .build && row.subject == c.target.derivationPath do return c
    guard c.selected.isNone
    let id ← (event.getObjValAs? Nat "id").toOption
    return { c with selected := some (id, ordinal) }
  | "stop" =>
    let id ← (event.getObjValAs? Nat "id").toOption
    guard (before.seen.contains id)
    if c.selected.any (·.1 == id) then guard (before.openRows.contains id)
    return c
  | "result" =>
    let kind ← (event.getObjValAs? Nat "type").toOption
    unless kind == 101 do return c
    let id ← (event.getObjValAs? Nat "id").toOption
    let (ordinal, _) ← before.openRows[id]?
    let row ← before.rows[ordinal]?
    guard (row.kind == .build)
    let #[text] ← (event.getObjValAs? (Array String) "fields").toOption | none
    unless c.selected == some (id, ordinal) do return c
    guard (c.text.utf8ByteSize + text.utf8ByteSize + 1 ≤ limit)
    return { c with text := c.text ++ text ++ "\n" }
  | "msg" => return c
  | _ => none

private def Collector.finish (c : Collector) (rows : Array Activity) : Option Transcript := do
  let (id, ordinal) ← c.selected
  let row ← rows[ordinal]?
  guard (row.closed && row.kind == .build && row.subject == c.target.derivationPath)
  guard (!c.target.invocation.trimAscii.isEmpty && !c.target.output.isEmpty && !c.text.isEmpty)
  return ⟨c.target, id, ordinal, c.text⟩

private def readTrace (dir : System.FilePath) (stderr : IO.FS.Handle)
    (progress : Option Progress) (target : Option Target) :
    IO (Option (Array Activity × Option Transcript)) := do
  let mut capture := target.map fun target => ({ target } : Collector)
  let mut trace := some ({} : Trace)
  repeat
    let line ← stderr.getLine
    if line.isEmpty then
      let some rows := trace.bind Trace.observed | return none
      return some (rows, capture.bind (·.finish rows))
    -- Keep draining the pipe even when a malformed trace supplied no evidence.
    let received ← IO.monoMsNow
    if let some state := trace then
      trace := state.next dir line (some received)
      if let some collector := capture then
        capture := trace.bind fun next => collector.next state next line
      if let some publish := progress then
        match trace with
        | some next => if state.changed next then publish next.observed
        | none => if state.observed.isSome then publish none
  return none

/-- Drain stderr one record at a time while concurrently consuming the
original build report. Measure only intervals between receipt of paired
records on this live stream. Offline parsing has no receipt times. Preserve
the process exit code even when the activity evidence is unavailable.

The optional sink trusts the caller to pin this command's invocation
and selected target. The sink receives normalized type-101 lines with a
newline after each one. No matching log lines, a missing stop, multiple
matching starts, malformed log events or more than 64 KiB including
newlines leave the transcript unavailable. Completeness relies on the
trusted Nix stream. A missing intermediate line can go undetected.
This limit applies to retained text. Individual input records can be
larger. The sink owns further retention. -/
public def output (args : IO.Process.SpawnArgs) (dir : System.FilePath)
    (observe : Observer) (progress : Option Progress := none)
    (record : Option (Target × Record) := none) : IO IO.Process.Output := do
  let child ← IO.Process.spawn { args with stdin := .null, stdout := .piped, stderr := .piped }
  let stdout ← IO.asTask child.stdout.readToEnd (prio := .dedicated)
  let rows ← (readTrace dir child.stderr progress (record.map Prod.fst)).toBaseIO
  let code ← child.wait
  let report ← IO.ofExcept stdout.get
  let observed ← IO.ofExcept rows
  if let some (activities, _) := observed then observe activities
  if let some (_, save) := record then save code (observed.bind Prod.snd)
  return { exitCode := code, stdout := report, stderr := "" }

end Hydra.Agent.NixActivities
