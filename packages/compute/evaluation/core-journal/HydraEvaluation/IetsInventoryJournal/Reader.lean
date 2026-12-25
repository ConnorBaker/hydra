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
  if json.getObj?.toOption.any (fun obj => obj.contains "kind" || obj.contains "attrs") then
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
  private retained : Array { pair : ByteArray × Event geometry // decode invocation pair.1 = .ok pair.2 }
  private exactCount : retained.size = terminal.reportCount

public def Sealed.rows {geometry : Geometry} (sealed : Sealed geometry) : Array (Row geometry) :=
  sealed.retained.mapIdx fun ordinal pair => ⟨sealed.invocation.producer, ordinal, pair.val.1, pair.val.2⟩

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

public def decodeRows {geometry : Geometry} (invocation : Invocation geometry)
    (terminal : Terminal IetsJournal.TerminalOutcome) (received : Array ByteArray) :
    Except ReplayError (Sealed geometry) := do
  let rows ← received.mapIdxM fun ordinal bytes => do
    match decoded : decode invocation bytes with
    | .error cause => throw (.invalidRow ordinal cause)
    | .ok event => return (⟨(bytes, event), decoded⟩ :
        { pair : ByteArray × Event geometry // decode invocation pair.1 = .ok pair.2 })
  if count : rows.size = terminal.reportCount then
    return ⟨invocation, terminal, rows, count⟩
  else throw .incomplete

private def finishReplay {geometry : Geometry} (invocation : Invocation geometry)
    (cursor : Remote.Cursor ByteArray ByteArray ByteArray) : Except ReplayError (Sealed geometry) := do
  let some terminal := cursor.terminal | throw .incomplete
  unless cursor.next == terminal.reportCount do throw .incomplete
  let observed ← (IetsJournal.decodeObservedTerminal invocation.producer.attempt
    invocation.producer.binding terminal.outcome).mapError ReplayError.invalidTerminal
  let outcome := observed.outcome
  unless outcome.validReportCount terminal.reportCount do throw (.invalidTerminal "invalid Iets terminal report count")
  decodeRows invocation ⟨terminal.reportCount, outcome⟩ cursor.received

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
  private byPath : Std.HashMap (List String) { row // row ∈ replay.rows }

private def indexConsistentRows {geometry : Geometry} (rows : Array (Row geometry)) :
    Except ProjectionError (Std.HashMap (List String) { row // row ∈ rows }) := do
  let mut byPath : Std.HashMap (List String) { row // row ∈ rows } := {}
  for entry in rows.attach do
    let row := entry.val
    let path := row.event.path
    if let some prior := byPath[path]? then throw (.duplicatePath prior.val.ordinal row.ordinal)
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
    byPath := byPath.insert path entry
  for row in rows do
    let mut stem := []
    for child in row.event.path do
      if let some prior := byPath[stem]? then
        let .inventory frame := prior.val.event | throw (.disagreesWithAncestor prior.val.ordinal row.ordinal)
        unless frame.children.contains child do throw (.disagreesWithAncestor prior.val.ordinal row.ordinal)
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
  let .report _ := row.val.event | none
  return row.val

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

private def Projection.findOmission {geometry : Geometry} (projection : Projection geometry) (name : List String) :
    Option { omission : Omission geometry name // omission.row ∈ projection.replay.rows } := Id.run do
  let mut stem : List String := []
  for child in name do
    let current : Option { row // row ∈ projection.replay.rows } := projection.byPath[stem]?
    let some row := current | return none
    match event : row.val.event with
    | .report _ => return none
    | .inventory frame =>
      if !frame.children.contains child then
        if checked : frame.excludes name = true then return some ⟨⟨row.val, frame, event, checked⟩, row.property⟩
        return none
    stem := stem ++ [child]
  return none

/-- Walk the retained ancestry of a requested name. A diagnostic, missing
inventory, or unowned slice leaves the query without an exclusion. -/
public def Projection.omission {geometry : Geometry} (projection : Projection geometry) (name : List String) :
    Option (Omission geometry name) :=
  (projection.findOmission name).map Subtype.val

/-- A retained omission is a genuinely missing next edge if the trusted
collector inventory describes the actual children of its observed branch. -/
public theorem Omission.sound {geometry : Geometry} {name : List String} (omission : Omission geometry name)
    {children : Set String} (valid : omission.frame.Represents children) :
    ∃ child suffix, name = omission.frame.request.path ++ (child :: suffix) ∧ child ∉ children :=
  omission.frame.coverage_sound valid ((omission.frame.mem_coverage_iff name).mpr omission.checked)

/-- The answer reported at this exact segmented name. A structural row
cannot supply a job or a diagnostic. -/
@[expose] public def Projection.answer {geometry : Geometry} (projection : Projection geometry)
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
@[expose] public def Projection.discovery {geometry : Geometry} (projection : Projection geometry) :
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

variable {geometry : Geometry} {sealed : Sealed geometry} {projection : Projection geometry}
  {row : Row geometry} {name : List String}

/-- The cited row is readable at its original ordinal, and its raw
collector bytes decode to the reported event under this exact invocation. -/
public def Sealed.Cites (sealed : Sealed geometry) (row : Row geometry) : Prop :=
  row.producer = sealed.invocation.producer ∧ row.ordinal < sealed.terminal.reportCount ∧
  sealed.rows[row.ordinal]? = some row ∧ decode sealed.invocation row.raw = .ok row.event

private theorem Sealed.cites_of_mem (member : row ∈ sealed.rows) : sealed.Cites row := by
  obtain ⟨i, within, rfl⟩ := Array.mem_iff_getElem.mp member
  obtain ⟨ordinal, producer⟩ := sealed.row_identity i within
  refine ⟨producer, by rwa [ordinal, ← sealed.rows_count], ?_, ?_⟩
  · rw [ordinal, Array.getElem?_eq_getElem within]
  · simp only [Sealed.rows, Array.getElem_mapIdx]
    exact (sealed.retained[i]'(by simpa [Sealed.rows] using within)).property

/-- An early callback can retain a positive before the evaluator exits.
If those physical bytes are a prefix of this replay, the same ordinal
still denotes the same event, even on an unsuccessful terminal. -/
public theorem Sealed.prefix_event {before : List ByteArray} {ordinal : Nat} {raw : ByteArray}
    {event : Event geometry} (extendsRows : before <+: sealed.rows.toList.map Row.raw)
    (early : before[ordinal]? = some raw)
    (accepted : decode sealed.invocation raw = .ok event) :
    ∃ row, sealed.rows[ordinal]? = some row ∧ sealed.Cites row ∧ row.raw = raw ∧ row.event = event := by
  obtain ⟨within, eq⟩ := List.getElem?_eq_some_iff.mp early
  have found : (sealed.rows.toList.map Row.raw)[ordinal]? = some raw := by
    rw [List.getElem?_eq_getElem (within.trans_le extendsRows.length_le), ← extendsRows.getElem within, eq]
  rw [List.getElem?_map, Array.getElem?_toList] at found
  obtain ⟨row, atIndex, rfl⟩ := Option.map_eq_some_iff.mp found
  have cited := sealed.cites_of_mem (Array.mem_of_getElem? atIndex)
  exact ⟨row, atIndex, cited, rfl, Except.ok.inj (cited.2.2.2.symm.trans accepted)⟩

/-- Successful projection keeps the same mixed journal. -/
public theorem Sealed.project_replay (ok : sealed.project = .ok projection) :
    projection.replay = sealed := by
  unfold project at ok
  split at ok
  · cases parsed : indexConsistentRows sealed.rows with
    | error => rw [parsed] at ok; cases ok
    | ok => rw [parsed] at ok; cases ok; rfl
  · cases ok

/-- The path index cannot fabricate a positive or diagnostic. -/
public theorem Projection.report_cited (found : projection.reportAt name = some row) :
    projection.replay.Cites row := by
  unfold reportAt at found
  cases hit : projection.byPath[name]? with
  | none => rw [hit] at found; cases found
  | some entry =>
    rw [hit] at found
    have eq : entry.val = row := by
      cases event : entry.val.event <;> simp [event] at found
      exact found
    exact eq ▸ Sealed.cites_of_mem entry.property

/-- The exclusion cites a decoded inventory at its physical stream
position, including any earlier diagnostics and structural rows. -/
public theorem Projection.omission_cited {omission : Omission geometry name}
    (found : projection.omission name = some omission) :
    projection.replay.Cites omission.row := by
  obtain ⟨entry, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact Sealed.cites_of_mem entry.property

/-- If a requested name lacks a decision, the projected discovery
cannot agree there with any assignment of jobs and absences. -/
public theorem Sealed.cover_of_eqOn (projected : sealed.project = .ok projection)
    {names : List (List String)} {actual : List String → Option Iets.Job}
    (agrees : Set.EqOn projection.discovery.lookup
      (fun name => (actual name).elim .absent .present) {name | name ∈ names}) :
    sealed.cover names = some projection := by
  simp [cover, projected, List.all_eq_true]
  intro target requested
  have same := agrees (x := target) requested
  dsimp only at same
  cases answer : actual target with
  | none =>
    rw [answer] at same
    obtain ⟨missing, covered⟩ := (Hydra.Evaluation.Discovery.lookup_absent_iff _ _).mp same
    change projection.answer target = none at missing
    rw [missing]
    exact covered
  | some job =>
    rw [answer] at same
    have hit := (Hydra.Evaluation.Discovery.lookup_present_iff _ _ job).mp same
    change projection.answer target = some (.ok job) at hit
    rw [hit]
    rfl
/-- For one successful projection the finite checker accepts exactly the
requests where discovery agrees with the given job tree. The semantic
premises apply to cited bytes of this replay, never to missing reports.
The reverse implication needs no fidelity assumptions. -/
public theorem Sealed.cover_iff_eqOn (projected : sealed.project = .ok projection)
    (names : List (List String))
    (actual : List String → Option Iets.Job) (children : List String → Set String)
    (positive : ∀ name ∈ names, ∀ row job, sealed.Cites row →
      row.event = .report ⟨name, .ok job⟩ → actual name = some job)
    (inventory : ∀ name ∈ names, ∀ omission : Omission geometry name,
      sealed.Cites omission.row → omission.frame.Represents (children omission.frame.request.path))
    (edge : ∀ path child suffix job, path ++ child :: suffix ∈ names →
      actual (path ++ child :: suffix) = some job → child ∈ children path) :
    sealed.cover names = some projection ↔
      Set.EqOn projection.discovery.lookup
        (fun name => (actual name).elim .absent .present) {name | name ∈ names} := by
  constructor
  · intro checked
    have same := project_replay projected
    refine (cover_sound checked actual children ?_ ?_ edge).2
    · intro target requested found job hit event
      exact positive target requested found job (same ▸ Projection.report_cited hit) event
    · intro target requested omission hit
      exact inventory target requested omission (same ▸ Projection.omission_cited hit)
  · exact cover_of_eqOn projected

/-- One job and every constituent path required for it. The caller supplies
these segmented paths independently of the collector's named reports. -/
public structure JobRequirement where
  /-- The requested job, which can itself be an aggregate. -/
  target : List String
  /-- Required job paths, including any transitive dependencies in scope. -/
  members : List (List String)

/-- Each group includes its target even when no members are specified. -/
public def requiredPaths (requirements : List JobRequirement) : List (List String) :=
  requirements.flatMap fun request => request.target :: request.members

/-- The checked domain includes exactly the listed targets and their supplied members. -/
public theorem mem_requiredPaths {requirements : List JobRequirement} {path : List String} :
    path ∈ requiredPaths requirements ↔
      ∃ request ∈ requirements, path = request.target ∨ path ∈ request.members := by
  simp [requiredPaths]

/-- After checking the entire journal and deciding every requested path,
exclude witnessed absences. Diagnostics already fail the coverage check. -/
public def Sealed.requireJobs (sealed : Sealed geometry) (requirements : List JobRequirement) :
    Option (Projection geometry) := do
  let paths := requiredPaths requirements
  let some p := sealed.cover paths | none
  if paths.all (fun path => (p.answer path).isSome) then some p else none

/-- Inspect the exact rows of a caller's already drained cursor. The caller
checks the producer, terminal and count. Return no observation for an invalid
stream, and keep a missing positive distinct from a structural error. This
does not issue a journal seal from caller-supplied bytes. -/
public def inspectCompleted (invocation : Invocation geometry) (received : Array ByteArray)
    (outcome : IetsJournal.TerminalOutcome) (requirements : List JobRequirement) :
    Option (Array (IetsInventory.Frame geometry) × Bool) := do
  let sealed ← (decodeRows invocation ⟨received.size, outcome⟩ received).toOption
  let satisfied := (sealed.requireJobs requirements).isSome
  unless satisfied do
    let () ← (checkStructure sealed.rows).toOption
  let frames := sealed.rows.filterMap fun row => match row.event with
    | .inventory frame => some frame
    | .report _ => none
  return (frames, satisfied)

variable {requirements : List JobRequirement}

/-- Every required path has a positive at its precise physical position
in the same completed replay, including the members of each aggregate. -/
public theorem Sealed.requireJobs_cited (checked : sealed.requireJobs requirements = some projection) :
    sealed.project = .ok projection ∧
      ∀ path ∈ requiredPaths requirements, ∃ job row, projection.answer path = some (.ok job) ∧
        sealed.Cites row ∧ row.event = .report ⟨path, .ok job⟩ := by
  unfold requireJobs at checked
  cases covered : sealed.cover (requiredPaths requirements) with
  | none => simp [covered] at checked
  | some p =>
    simp [covered, List.all_eq_true] at checked
    obtain ⟨present, rfl⟩ := checked
    unfold cover at covered
    cases projected : sealed.project with
    | error => simp [projected] at covered
    | ok view =>
      simp [projected, List.all_eq_true] at covered
      obtain ⟨complete, rfl⟩ := covered
      refine ⟨rfl, ?_⟩
      intro path requested
      have good := complete path requested
      obtain ⟨answer, hit⟩ := Option.isSome_iff_exists.mp (present path requested)
      cases answer with
      | error => simp [hit, Except.isOk, Except.toBool] at good
      | ok job =>
        obtain ⟨row, found, event⟩ := Projection.answer_row hit
        exact ⟨job, row, hit, project_replay projected ▸ Projection.report_cited found, event⟩

/-- Check a finite dependency table bound to this producer and slice.
Every listed target is required, including explicit rows for leaves. A
missing member row never defaults to an empty member list. -/
@[expose] public def Sealed.requireClosure (sealed : Sealed geometry) (expected : Invocation geometry)
    (root : List String) (table : List JobRequirement) : Option (Projection geometry) :=
  let names := table.map JobRequirement.target
  if sealed.invocation.producer = expected.producer ∧ sealed.invocation.chunk = expected.chunk ∧
      names.Nodup ∧ root ∈ names ∧ ∀ row ∈ table, row.members ⊆ names then
    sealed.requireJobs table
  else none

/-- Every reachable job has a row of its own in the supplied table.
Membership alone does not identify a collector report. -/
public theorem Sealed.requireClosure_listed {expected : Invocation geometry}
    {root : List String} {table : List JobRequirement}
    (checked : sealed.requireClosure expected root table = some projection)
    (edge : List String → List String → Prop)
    (complete : ∀ row ∈ table, ∀ child, edge row.target child → child ∈ row.members) :
    ∀ path, Relation.ReflTransGen edge root path → path ∈ table.map JobRequirement.target := by
  simp only [requireClosure] at checked
  split at checked
  · rename_i h
    obtain ⟨_, _, _, initial, closed⟩ := h
    intro path walk
    induction walk with
    | refl => exact initial
    | tail _ step ih =>
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp ih
      exact closed row member (complete row member _ step)
  · cases checked

/-- Supply the actual direct dependencies independently. If every listed
row covers its outgoing edges, every job reachable from the requested root
has a positive citation in this replay. Cycles need no special traversal. -/
public theorem Sealed.requireClosure_cited {expected : Invocation geometry}
    {root : List String} {table : List JobRequirement}
    (checked : sealed.requireClosure expected root table = some projection)
    (edge : List String → List String → Prop)
    (complete : ∀ row ∈ table, ∀ child, edge row.target child → child ∈ row.members) :
    sealed.invocation.producer = expected.producer ∧ sealed.invocation.chunk = expected.chunk ∧
    sealed.project = .ok projection ∧
    ∀ path, Relation.ReflTransGen edge root path →
      ∃ job row, projection.answer path = some (.ok job) ∧
        sealed.Cites row ∧ row.event = .report ⟨path, .ok job⟩ := by
  have listed := requireClosure_listed checked edge complete
  simp only [requireClosure] at checked
  split at checked
  · rename_i h
    obtain ⟨producer, chunk, _, _, _⟩ := h
    obtain ⟨projected, cited⟩ := requireJobs_cited checked
    refine ⟨producer, chunk, projected, ?_⟩
    intro path walk
    obtain ⟨row, member, eq⟩ := List.mem_map.mp (listed path walk)
    exact cited path (mem_requiredPaths.mpr ⟨row, member, .inl eq.symm⟩)
  · cases checked

/-- Under fidelity of cited positives alone, success means discovery agrees
on the supplied paths and every one is a job. Actual presence by itself
cannot certify that the traversal observed the job. -/
public theorem Sealed.requireJobs_iff (projected : sealed.project = .ok projection)
    (requirements : List JobRequirement) (actual : List String → Option Iets.Job)
    (positive : ∀ path ∈ requiredPaths requirements, ∀ row job, sealed.Cites row →
      row.event = .report ⟨path, .ok job⟩ → actual path = some job) :
    sealed.requireJobs requirements = some projection ↔
      Set.EqOn projection.discovery.lookup (fun path => (actual path).elim .absent .present)
        {path | path ∈ requiredPaths requirements} ∧
      ∀ path ∈ requiredPaths requirements, ∃ job, actual path = some job := by
  constructor
  · intro checked
    have observed := (requireJobs_cited checked).2
    constructor
    · intro path requested
      obtain ⟨job, row, hit, cited, event⟩ := observed path requested
      dsimp only
      rw [positive path requested row job cited event]
      exact (Hydra.Evaluation.Discovery.lookup_present_iff _ _ _).mpr hit
    · intro path requested
      obtain ⟨job, row, _, cited, event⟩ := observed path requested
      exact ⟨job, positive path requested row job cited event⟩
  · rintro ⟨agrees, present⟩
    have covered := cover_of_eqOn projected agrees
    simp [requireJobs, covered, List.all_eq_true]
    intro path requested
    obtain ⟨job, found⟩ := present path requested
    have same := agrees (x := path) requested
    dsimp only at same
    rw [found] at same
    have hit := (Hydra.Evaluation.Discovery.lookup_present_iff _ _ job).mp same
    change projection.answer path = some (.ok job) at hit
    simp [hit]

private def Projection.indexed (p : Projection geometry) (path : List String) : Bool :=
  match p.byPath[path]? with
  | some found => found.val.event.path == path
  | none => false

/-- Check closure of the whole named report tree in one unpartitioned
journal. Every enumerated child needs its own observation. A skipped node
leaves the tree open. Diagnostics are reports, never branch inventories. -/
public def Sealed.reportTree (sealed : Sealed geometry) : Option (Projection geometry) := do
  let .ok p := sealed.project | none
  if (geometry.count == 1 && p.indexed [] && p.replay.rows.all fun row =>
    match row.event with
    | .report _ => true
    | .inventory frame => frame.children.all fun child => p.indexed (frame.request.path ++ [child])) then
    some p else none

/-- Shared induction kernel for tree-closure soundness proofs: if the root is
observed, every observed answer is genuine, and every observed node either
answers the path directly or exposes the next child edge, then the observed
answers coincide with `actual` on every segmented path. -/
public theorem tree_closure_sound
    {seen : List String → Bool}
    {hasAnswer : List String → Except Iets.Diagnostic Iets.Job → Prop}
    {actual : List String → Option (Except Iets.Diagnostic Iets.Job)}
    (root : seen [] = true)
    (sound : ∀ name result, hasAnswer name result → actual name = some result)
    (step : ∀ path, seen path = true →
      (∀ result, actual path = some result → hasAnswer path result) ∧
      (∀ child suffix result, actual (path ++ child :: suffix) = some result →
        seen (path ++ [child]) = true))
    (name : List String) (result : Except Iets.Diagnostic Iets.Job) :
    hasAnswer name result ↔ actual name = some result := by
  constructor
  · exact sound name result
  · have walk : ∀ path suffix, seen path = true →
        actual (path ++ suffix) = some result → hasAnswer (path ++ suffix) result := by
      intro path suffix observed wanted
      induction suffix generalizing path with
      | nil => simpa using (step path observed).1 result (by simpa using wanted)
      | cons child suffix ih =>
        have next := (step path observed).2 child suffix result wanted
        rw [List.append_cons] at wanted ⊢
        exact ih _ next wanted
    intro wanted
    simpa using walk [] name root (by simpa using wanted)

/-- The returned projection agrees on every segmented name with the
traversal's report tree. Require faithful cited leaves, faithful branch
inventories and a tree whose reports are leaves reached through actual
edges. No assumption says that every expected report was emitted.
This describes reports, including diagnostics, not aggregate membership. -/
public theorem Sealed.reportTree_sound (checked : sealed.reportTree = some projection)
    (actual : List String → Option (Except Iets.Diagnostic Iets.Job))
    (children : List String → Set String)
    (report : ∀ row observed, sealed.Cites row → row.event = .report observed →
      actual observed.name = some observed.result)
    (inventory : ∀ row frame, sealed.Cites row → row.event = .inventory frame →
      actual frame.request.path = none ∧ frame.Represents (children frame.request.path))
    (leaf : ∀ path result, actual path = some result → ∀ child suffix,
      actual (path ++ child :: suffix) = none)
    (edge : ∀ path child suffix result, actual (path ++ child :: suffix) = some result →
      child ∈ children path) :
    sealed.project = .ok projection ∧ projection.answer = actual := by
  unfold reportTree at checked
  cases projected : sealed.project with
  | error => simp [projected] at checked
  | ok p =>
    simp [projected] at checked
    obtain ⟨⟨⟨one, root⟩, closed⟩, rfl⟩ := checked
    have same := project_replay projected
    refine ⟨rfl, ?_⟩
    have equiv := tree_closure_sound (seen := p.indexed)
      (hasAnswer := fun path result => p.answer path = some result)
      (actual := actual) root
      (fun name _ found => by
        obtain ⟨row, hit, event⟩ := Projection.answer_row found
        exact report _ _ (same ▸ Projection.report_cited hit) event)
      (fun path indexed => by
        unfold Projection.indexed at indexed
        cases hit : p.byPath[path]? with
        | none => simp [hit] at indexed
        | some entry =>
          simp [hit] at indexed
          have cited : sealed.Cites entry.val := same ▸ Sealed.cites_of_mem entry.property
          cases event : entry.val.event with
          | report observed =>
            have answer := report _ _ cited event
            simp [event, Event.path] at indexed
            subst path
            refine ⟨fun result expected => ?_, fun child suffix result expected => ?_⟩
            · rw [answer] at expected
              simp [Projection.answer, Projection.reportAt, hit, event, expected]
            · rw [leaf _ _ answer] at expected
              contradiction
          | inventory frame =>
            obtain ⟨branch, faithful⟩ := inventory _ _ cited event
            simp [event, Event.path] at indexed
            subst path
            refine ⟨fun result expected => by simp [branch] at expected,
              fun child suffix result expected => ?_⟩
            have present := (faithful.mem_iff one child).mpr (edge _ _ _ _ expected)
            obtain ⟨i, hi, atRow⟩ := Array.mem_iff_getElem.mp entry.property
            have all := closed i hi
            rw [atRow, event] at all
            exact (Array.all_eq_true_iff_forall_mem.mp all) child present)
    funext name
    cases result : actual name with
    | some value => exact (equiv name value).mpr result
    | none =>
      cases found : p.answer name with
      | none => rfl
      | some value =>
        have contra := (equiv name value).mp found
        simp [result] at contra

end Hydra.Evaluator.IetsInventoryJournal
