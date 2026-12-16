module

public import HydraEvaluation.IetsInventory
public import HydraEvaluation.IetsJournal.Reader
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Mixed Iets journals

The opt-in collector emits ordinary job and diagnostic rows alongside branch
inventories. The physical journal retains the original bytes and one ordinal
sequence for all three. Resolve the producer at its trusted journal authority.
This adapter checks a bounded replay, and exposes branch exclusions only after
successful completion and structural consistency checks. It supplies no web
jobset coverage policy and makes no claim about unobserved branches.
-/

namespace Hydra.Evaluator.IetsInventoryJournal

open Lean
open Journal (Reader ReportAt Terminal)
open IetsInventory (Frame Producer)
open ShardPlanner (Geometry)

/-- The exact resolved producer and partition whose journal will be read. -/
public structure Invocation (geometry : Geometry) where
  /-- Retained journal authority, attempt, and evaluator binding. -/
  producer : Producer
  /-- The assigned slice in the bound evaluator profile. -/
  chunk : Fin geometry.count

/-- An observed job or diagnostic, or a collector branch inventory. -/
public inductive Event (geometry : Geometry) where
  | report (report : Iets.Report)
  | inventory (frame : Frame geometry)

public def Event.path {geometry : Geometry} : Event geometry → List String
  | .report observed => observed.name
  | .inventory frame => frame.request.path

/-- One physical journal row, carrying its original bytes and full attribution. -/
public structure Row (geometry : Geometry) where
  /-- The trusted producer serving this row. -/
  producer : Producer
  /-- The original position in the mixed stream. -/
  ordinal : Nat
  /-- The exact stored JSONL bytes. -/
  raw : ByteArray
  /-- The checked interpretation at that position. -/
  event : Event geometry

/-- Interpret one marked mixed-stream row. The native collector checks the
outstanding command before exporting its branch path. Check its declared
partition and bind the frame to the same producer as the job stream. -/
public def decode {geometry : Geometry} (invocation : Invocation geometry) (raw : ByteArray) :
    Except String (Event geometry) := do
  let some line := String.fromUTF8? raw | throw "mixed Iets row is not UTF-8"
  let json ← Json.parse line
  if (json.getObjVal? "kind").isOk || (json.getObjVal? "attrs").isOk then
    let path ← json.getObjValAs? (List String) "attrPath"
    let request : IetsInventory.Request geometry := ⟨invocation.producer, invocation.chunk, path⟩
    let some frame ← IetsInventory.decodeCollector request invocation.producer line
      | throw "mixed Iets row has an unrecognized inventory marker"
    if geometry.depth.toNat ≤ path.length && geometry.owner path != invocation.chunk then
      throw "Iets inventory appeared outside the worker's partition"
    return .inventory frame
  let report ← Iets.decodeReport json
  if !(report.name.isEmpty && !report.result.isOk) && geometry.owner report.name != invocation.chunk then
    throw "Iets report appeared outside the worker's partition"
  return .report report

/-- Location routing is supplied by the deployment. It must attach the reader
to the immutable authority named by the producer. -/
public abbrev Resolve := Producer → IO (Option (Reader ByteArray ByteArray ByteArray))

/-- Local obstacles to exact replay. None of these establishes a failed
evaluation or the absence of a job. -/
public inductive ReplayError where
  | unavailable
  | journal (cause : Remote.Error)
  | incomplete
  | exceedsBound (bound : Nat)
  | invalidRow (ordinal : Nat) (cause : String)
  | invalidTerminal (cause : String)
  deriving Repr

/-- The every-ordinal view of a single retained terminal journal. -/
public structure Sealed (geometry : Geometry) where
  private mk ::
  /-- The trusted expected binding of the replay. -/
  invocation : Invocation geometry
  /-- The observed evaluator outcome and exclusive bound. -/
  terminal : Terminal IetsJournal.TerminalOutcome
  private retained : Array (ByteArray × Event geometry)
  private exactCount : retained.size = terminal.reportCount

public def Sealed.rows {geometry : Geometry} (sealed : Sealed geometry) : Array (Row geometry) :=
  sealed.retained.mapIdx fun ordinal (raw, event) => ⟨sealed.invocation.producer, ordinal, raw, event⟩

/-- The replay accounts for every committed position, including inventories
and diagnostics. Filtering rows before this check would change the bound. -/
public theorem Sealed.rows_count {geometry : Geometry} (sealed : Sealed geometry) :
    sealed.rows.size = sealed.terminal.reportCount := by
  simpa [rows] using sealed.exactCount

/-- Reading a retained position recovers its original ordinal and producer. -/
public theorem Sealed.row_identity {geometry : Geometry} (sealed : Sealed geometry)
    (position : Nat) (within : position < sealed.rows.size) :
    sealed.rows[position].ordinal = position ∧ sealed.rows[position].producer = sealed.invocation.producer := by
  simp [rows]

private def finishReplay {geometry : Geometry} (invocation : Invocation geometry)
    (cursor : Remote.Cursor ByteArray ByteArray ByteArray) : Except ReplayError (Sealed geometry) := do
  let some terminal := cursor.terminal | throw .incomplete
  unless cursor.next == terminal.reportCount do throw .incomplete
  let observed ← (IetsJournal.decodeObservedTerminal invocation.producer.attempt
    invocation.producer.binding terminal.outcome).mapError ReplayError.invalidTerminal
  let outcome := observed.outcome
  unless outcome.validReportCount terminal.reportCount do throw (.invalidTerminal "invalid Iets terminal report count")
  let rows ← cursor.received.mapIdxM fun ordinal bytes => do
    let event ← (decode invocation bytes).mapError (ReplayError.invalidRow ordinal)
    return (bytes, event)
  if count : rows.size = terminal.reportCount then
    return ⟨invocation, ⟨terminal.reportCount, outcome⟩, rows, count⟩
  else throw .incomplete

/-- Replay from zero, keeping branch inventories in the same sequence as job
rows. The cap is per entire replay, and an empty running page yields no seal.
Transport I/O errors propagate to the caller. -/
public def replay {geometry : Geometry} (invocation : Invocation geometry) (resolve : Resolve)
    (pageLimit replayBound : Nat) : IO (Except ReplayError (Sealed geometry)) := do
  let some reader ← resolve invocation.producer | return .error .unavailable
  let mut cursor := Remote.Cursor.initial invocation.producer.attempt invocation.producer.binding
  repeat
    let limit := min pageLimit (replayBound - cursor.next + 1)
    let progress ← match ← Remote.poll reader cursor limit with
      | .ok progress => pure progress
      | .error cause => return .error (.journal cause)
    cursor := progress.cursor
    if replayBound < cursor.next || cursor.terminal.any (fun terminal => replayBound < terminal.reportCount) then
      return .error (.exceedsBound replayBound)
    if cursor.outcome.isSome then return finishReplay invocation cursor
    if progress.reports.isEmpty then return .error .incomplete
  return .error .incomplete

/-- Inconsistent observations fail closed before producing coverage. -/
public inductive ProjectionError where
  | unsuccessful (outcome : IetsJournal.TerminalOutcome)
  | fatalDiagnostic (ordinal : Nat)
  | duplicatePath (first second : Nat)
  | invalidChild (ordinal : Nat) (child : String)
  | disagreesWithAncestor (ancestor row : Nat)
  deriving Repr

/-- A successful exact replay with at most one observation per path and no
structural contradiction in any observed ancestor. -/
public structure Projection (geometry : Geometry) where
  private mk ::
  /-- The original sealed mixed journal. -/
  replay : Sealed geometry
  private byPath : Std.HashMap (List String) (Row geometry)

private def indexConsistentRows {geometry : Geometry} (rows : Array (Row geometry)) :
    Except ProjectionError (Std.HashMap (List String) (Row geometry)) := do
  let mut byPath : Std.HashMap (List String) (Row geometry) := {}
  for row in rows do
    let path := row.event.path
    if let some prior := byPath[path]? then throw (.duplicatePath prior.ordinal row.ordinal)
    match row.event with
    | .report observed =>
      if let .error diagnostic := observed.result then
        if diagnostic.fatal then throw (.fatalDiagnostic row.ordinal)
    | .inventory frame =>
      let mut children : Std.HashSet String := {}
      for child in frame.children do
        let (alreadySeen, next) := children.containsThenInsert child
        if alreadySeen || !frame.coversChild child then throw (.invalidChild row.ordinal child)
        children := next
    byPath := byPath.insert path row
  for row in rows do
    let mut stem := []
    for child in row.event.path do
      if let some prior := byPath[stem]? then
        let .inventory frame := prior.event | throw (.disagreesWithAncestor prior.ordinal row.ordinal)
        unless frame.children.contains child do throw (.disagreesWithAncestor prior.ordinal row.ordinal)
      stem := stem ++ [child]
  return byPath

/-- Check compatibility of the observations in one fully read mixed stream.
This check supplies no coverage outside the enumerated branches. -/
public def checkStructure {geometry : Geometry} (rows : Array (Row geometry)) : Except ProjectionError Unit :=
  discard (indexConsistentRows rows)

/-- Check all recorded paths and observed branch inventories before making an
exclusion available. Missing inventories are left open for queries. -/
public def Sealed.project {geometry : Geometry} (sealed : Sealed geometry) :
    Except ProjectionError (Projection geometry) := do
  unless sealed.terminal.outcome == .completed do throw (.unsuccessful sealed.terminal.outcome)
  return ⟨sealed, ← indexConsistentRows sealed.rows⟩

/-- The original positive or diagnostic at an exact name, if one was retained. -/
public def Projection.reportAt {geometry : Geometry} (projection : Projection geometry) (name : List String) :
    Option (Row geometry) := do
  let row ← projection.byPath[name]?
  let .report _ := row.event | none
  return row

/-- The exact structural row witnessing an omission at a requested path. -/
public structure Omission (geometry : Geometry) (name : List String) where
  private mk ::
  /-- The physical evidence, including its original bytes and ordinal. -/
  row : Row geometry
  /-- The branch inventory cited by the observation. -/
  frame : Frame geometry
  /-- The cited observation is the retained frame. -/
  retainsFrame : row.event = .inventory frame
  /-- The frame excludes the requested descendant within its declared slice. -/
  checked : frame.excludes name = true

/-- Walk the retained ancestry of a requested name. A diagnostic, missing
inventory, or unowned slice leaves the query without an exclusion. -/
public def Projection.omission {geometry : Geometry} (projection : Projection geometry) (name : List String) :
    Option (Omission geometry name) := Id.run do
  let mut stem : List String := []
  for child in name do
    let current : Option (Row geometry) := projection.byPath[stem]?
    let some row := current | return none
    match event : row.event with
    | .report _ => return none
    | .inventory frame =>
      if !frame.children.contains child then
        if checked : frame.excludes name = true then return some ⟨row, frame, event, checked⟩
        return none
    stem := stem ++ [child]
  return none

/-- A retained omission is a genuinely missing next edge if the trusted
collector inventory describes the actual children of its observed branch. -/
public theorem Omission.sound {geometry : Geometry} {name : List String} (omission : Omission geometry name)
    {children : Set String} (valid : omission.frame.Represents children) :
    ∃ child suffix, name = omission.frame.request.path ++ (child :: suffix) ∧ child ∉ children :=
  omission.frame.coverage_sound valid ((omission.frame.mem_coverage_iff name).mpr omission.checked)

/-- The answer reported at this exact segmented name. A structural row
cannot supply a job or a diagnostic. -/
public def Projection.answer {geometry : Geometry} (projection : Projection geometry)
    (name : List String) : Option (Except Iets.Diagnostic Iets.Job) := do
  let row ← projection.reportAt name
  let .report report := row.event | none
  if report.name = name then some report.result else none

/-- Each answer comes from a report row for the same segmented name. -/
public theorem Projection.answer_row {geometry : Geometry} {projection : Projection geometry}
    {name : List String} {result : Except Iets.Diagnostic Iets.Job}
    (answered : projection.answer name = some result) :
    ∃ row, projection.reportAt name = some row ∧ row.event = .report ⟨name, result⟩ := by
  cases found : projection.reportAt name with
  | none => simp [answer, found] at answered
  | some row =>
    refine ⟨row, rfl, ?_⟩
    cases event : row.event with
    | inventory frame => simp [answer, found, event] at answered
    | report report =>
      simp [answer, found, event] at answered
      rw [← answered.1, ← answered.2]

/-- Interpret this mixed journal in the ordinary discovery interface.
Only a witnessed missing edge supplies negative coverage. -/
public def Projection.discovery {geometry : Geometry} (projection : Projection geometry) :
    Hydra.Evaluation.Discovery (List String) Iets.Job Iets.Diagnostic :=
  ⟨projection.answer, {name | (projection.omission name).isSome}⟩

/-- Require a job or an in-slice omission at every requested name.
A named diagnostic remains observable but does not decide job membership.
Check the complete stream before inspecting any requested name. -/
public def Sealed.cover {geometry : Geometry} (sealed : Sealed geometry)
    (names : List (List String)) : Option (Projection geometry) := do
  let .ok projection := sealed.project | none
  if names.all (fun name =>
      match projection.answer name with
      | some result => result.isOk
      | none => (projection.omission name).isSome) then some projection else none

/-- Agreement on a finite request requires genuine positive observations,
faithful cited slices and the path edges of actual jobs in the same tree.
There is no premise that all jobs were emitted. -/
public theorem Sealed.cover_sound {geometry : Geometry} {sealed : Sealed geometry}
    {names : List (List String)} {projection : Projection geometry}
    (checked : sealed.cover names = some projection)
    (actual : List String → Option Iets.Job) (children : List String → Set String)
    (positive : ∀ name ∈ names, ∀ row job, projection.reportAt name = some row →
      row.event = .report ⟨name, .ok job⟩ → actual name = some job)
    (inventory : ∀ name ∈ names, ∀ omission, projection.omission name = some omission →
      omission.frame.Represents (children omission.frame.request.path))
    (edge : ∀ path child suffix job, path ++ child :: suffix ∈ names →
      actual (path ++ child :: suffix) = some job → child ∈ children path) :
    sealed.project = .ok projection ∧
      Set.EqOn projection.discovery.lookup
        (fun name => (actual name).elim .absent .present) {name | name ∈ names} := by
  unfold cover at checked
  cases projected : sealed.project with
  | error cause => simp [projected] at checked
  | ok view =>
    simp [projected, List.all_eq_true] at checked
    obtain ⟨complete, rfl⟩ := checked
    refine ⟨rfl, ?_⟩
    intro name requested
    dsimp only
    have decided := complete name requested
    cases reported : view.answer name with
    | some result =>
      cases result with
      | error diagnostic => simp [reported, Except.isOk, Except.toBool] at decided
      | ok job =>
        obtain ⟨row, found, event⟩ := Projection.answer_row reported
        rw [positive name requested row job found event]
        exact (Hydra.Evaluation.Discovery.lookup_present_iff _ _ _).mpr reported
    | none =>
      have cited : (view.omission name).isSome := by simpa [reported] using decided
      obtain ⟨omission, found⟩ := Option.isSome_iff_exists.mp cited
      obtain ⟨child, suffix, path, missing⟩ := omission.sound (inventory name requested omission found)
      cases answer : actual name with
      | none => exact (Hydra.Evaluation.Discovery.lookup_absent_iff _ _).mpr ⟨reported, cited⟩
      | some job =>
        rw [path] at answer requested
        exact False.elim (missing (edge _ _ _ job requested answer))

end Hydra.Evaluator.IetsInventoryJournal
