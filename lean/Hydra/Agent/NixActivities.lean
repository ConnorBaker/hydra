module

public import Hydra.Store.Realization.Activity
import Std.Data.HashMap
import Std.Data.HashSet.Basic

/-! Retain only path observations from one Nix build's internal JSON log.
Messages, builder output, store selectors and machine addresses stay private.
The trusted Nix client supplies the activity stream and its ID discipline. -/

namespace Hydra.Agent.NixActivities

open Lean Hydra.Store.Realization

/-- Called once after the process returns if its stderr supplied usable evidence. -/
public abbrev Observer := Hydra.Store.Realization.Observer

private def subject? (dir : System.FilePath) (kind : ActivityKind) (event : Json) : Option String := do
  let fields ← (event.getObjValAs? (Array Json) "fields").toOption
  let path ← (← fields[0]?).getStr?.toOption
  let name ← (System.FilePath.mk path).fileName
  guard (dir.isAbsolute && (dir / name).toString == path && name.utf8ByteSize ≤ 255)
  let hash := (name.take 32).toString
  guard (hash.length == 32 && hash.toList.all ("0123456789abcdfghijklmnpqrsvwxyz".contains ·))
  guard ((name.drop 32).startsWith "-" && name.length > 33 &&
    name.toList.all (fun c => c.isAlphanum || "+-._?=".contains c))
  guard (kind != .build || name.endsWith ".drv")
  return path

private def activityKind : Nat → Option ActivityKind
  | 105 => some .build
  | 108 => some .substitute
  | 100 => some .copy
  | _ => none

private structure Trace where
  seen : Std.HashSet Nat := {}
  openRows : Std.HashMap Nat Nat := {}
  rows : Array Activity := #[]
  scope : Bool := false

private def Trace.next (trace : Trace) (dir : System.FilePath) (line : String) : Option Trace := do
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
    let some i := openRows[id]? | return trace
    return ⟨seen, openRows.erase id, rows.modify i (fun row => { row with closed := true }), scope⟩
  guard (!seen.contains id)
  let seen := seen.insert id
  let code ← (event.getObjValAs? Nat "type").toOption
  let some kind := activityKind code | return ⟨seen, openRows, rows, scope || code == 102⟩
  let subject ← subject? dir kind event
  return ⟨seen, openRows.insert id rows.size, rows.push { kind, subject, closed := false }, scope⟩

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

private def readTrace (dir : System.FilePath) (stderr : IO.FS.Handle) : IO (Option (Array Activity)) := do
  let mut trace := some ({} : Trace)
  repeat
    let line ← stderr.getLine
    if line.isEmpty then return trace.bind Trace.observed
    -- Keep draining the pipe even when a malformed trace supplied no evidence.
    trace := trace.bind fun state => state.next dir line
  return none

/-- Drain stderr one record at a time while concurrently consuming the
original build report. Only recognized activities leave this call. Preserve
the process exit code even when the activity evidence is unavailable. -/
public def output (args : IO.Process.SpawnArgs) (dir : System.FilePath)
    (observe : Observer) : IO IO.Process.Output := do
  let child ← IO.Process.spawn { args with stdin := .null, stdout := .piped, stderr := .piped }
  let stdout ← IO.asTask child.stdout.readToEnd (prio := .dedicated)
  let rows ← (readTrace dir child.stderr).toBaseIO
  let code ← child.wait
  let report ← IO.ofExcept stdout.get
  if let some activities ← IO.ofExcept rows then observe activities
  return { exitCode := code, stdout := report, stderr := "" }

end Hydra.Agent.NixActivities
