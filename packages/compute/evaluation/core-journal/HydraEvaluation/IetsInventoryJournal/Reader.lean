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

-- Intern each segmented path by parent and child, with root 0. A missing
-- observation can still have descendants; a missing edge cannot.
private structure Paths (α : Type) where
  edges : Std.HashMap (Nat × String) Nat
  entries : Std.HashMap Nat α

private def Paths.find? {α} (paths : Paths α) (path : List String) : Option α := do
  let mut node := 0
  for child in path do node ← paths.edges[(node, child)]?
  paths.entries[node]?

-- The first ancestor that prohibits descent is either a report (including
-- a diagnostic) or a branch that didn't list this child. A peer only
-- constrains its own slice. Omissions require an unbroken observation chain.
private def obstruction {g : Geometry} {rows : Array (Row g)} (paths : Paths { row // row ∈ rows })
    (path : List String) (continuous := false) (peer := false) : Option { row // row ∈ rows } := Id.run do
  let mut node := 0
  for child in path do
    match paths.entries[node]? with
    | none => if continuous then return none
    | some entry => match entry.val.event with
      | .report _ => return some entry
      | .inventory frame =>
        if !frame.hasChild child && (!peer || frame.request.coversChild child) then return some entry
    let some next := paths.edges[(node, child)]? | return none
    node := next
  return none

/-- A successful exact replay with at most one observation per path and no
structural contradiction in any observed ancestor. -/
public structure Projection (geometry : Geometry) where
  private mk ::
  /-- The original sealed mixed journal. -/
  replay : Sealed geometry
  private byPath : Paths { row // row ∈ replay.rows }

private def indexConsistentRows {geometry : Geometry} (rows : Array (Row geometry)) :
    Except ProjectionError (Paths { row // row ∈ rows }) := do
  let mut edges : Std.HashMap (Nat × String) Nat := .emptyWithCapacity rows.size
  let mut entries : Std.HashMap Nat { row // row ∈ rows } := .emptyWithCapacity rows.size
  for entry in rows.attach do
    let row := entry.val
    let mut node := 0
    for child in row.event.path do
      let fresh := edges.size + 1
      let (old, next) := edges.getThenInsertIfNew? (node, child) fresh
      node := old.getD fresh
      edges := next
    let (old, next) := entries.getThenInsertIfNew? node entry
    if let some prior := old then throw (.duplicatePath prior.val.ordinal row.ordinal)
    entries := next
    match row.event with
    | .report observed =>
      if let .error diagnostic := observed.result then
        if diagnostic.fatal then throw (.fatalDiagnostic row.ordinal)
    | .inventory frame =>
      if let some child := frame.invalidChild? then throw (.invalidChild row.ordinal child)
  let paths : Paths _ := ⟨edges, entries⟩
  for row in rows do
    if let some ancestor := obstruction paths row.event.path then
      throw (.disagreesWithAncestor ancestor.val.ordinal row.ordinal)
  return paths

/-- Check all recorded paths and observed branch inventories before making an
exclusion available. Missing inventories are left open for queries. -/
public def Sealed.project {geometry : Geometry} (sealed : Sealed geometry) :
    Except ProjectionError (Projection geometry) := do
  unless sealed.terminal.outcome == .completed do throw (.unsuccessful sealed.terminal.outcome)
  return ⟨sealed, ← indexConsistentRows sealed.rows⟩

/-- The original positive or diagnostic at an exact name, if one was retained. -/
public def Projection.reportAt {geometry : Geometry} (projection : Projection geometry) (name : List String) :
    Option (Row geometry) := do
  let row ← projection.byPath.find? name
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
    Option { omission : Omission geometry name // omission.row ∈ projection.replay.rows } := do
  let row ← obstruction projection.byPath name (continuous := true)
  match event : row.val.event with
  | .report _ => none
  | .inventory frame =>
    if checked : frame.excludes name = true then some ⟨⟨row.val, frame, event, checked⟩, row.property⟩ else none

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
  obtain ⟨row, found, hit⟩ := Option.bind_eq_some_iff.mp answered
  refine ⟨row, found, ?_⟩
  cases event : row.event <;> simp [event] at hit
  rw [← hit.1, ← hit.2]

/-- Interpret this mixed journal in the ordinary discovery interface.
Only a witnessed missing edge supplies negative coverage. -/
@[expose] public def Projection.discovery {geometry : Geometry} (projection : Projection geometry) :
    Hydra.Evaluation.Discovery (List String) Iets.Job Iets.Diagnostic :=
  ⟨projection.answer, {name | (projection.omission name).isSome}⟩

variable {geometry : Geometry} {sealed : Sealed geometry} {projection : Projection geometry}
  {row : Row geometry} {name : List String}

private theorem Sealed.filter_project (p : Projection geometry → Bool) :
    sealed.project.toOption.filter p = some projection ↔ sealed.project = .ok projection ∧ p projection := by
  rw [Option.filter_eq_some_iff]
  cases sealed.project <;> simp [Except.toOption]

/-- Require a job or an in-slice omission at every requested name.
A named diagnostic remains observable but does not decide job membership.
Check the complete stream before inspecting any requested name. -/
public def Sealed.cover {geometry : Geometry} (sealed : Sealed geometry)
    (names : List (List String)) : Option (Projection geometry) :=
  sealed.project.toOption.filter fun projection => names.all fun name =>
    match projection.answer name with
    | some result => result.isOk
    | none => (projection.omission name).isSome

/-- Agreement on a finite request requires genuine positive observations,
faithful cited slices and the path edges of actual jobs in the same tree.
There is no premise that all jobs were emitted. -/
public theorem Sealed.cover_sound {names : List (List String)}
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
  obtain ⟨projected, complete⟩ := (filter_project _).mp checked
  refine ⟨projected, ?_⟩
  intro name requested
  dsimp only
  have decided := List.all_eq_true.mp complete name requested
  cases reported : projection.answer name with
  | some result =>
    cases result with
    | error diagnostic => simp [reported, Except.isOk, Except.toBool] at decided
    | ok job =>
      obtain ⟨row, found, event⟩ := Projection.answer_row reported
      rw [positive name requested row job found event]
      exact (Hydra.Evaluation.Discovery.lookup_present_iff _ _ _).mpr reported
  | none =>
    have cited : (projection.omission name).isSome := by simpa [reported] using decided
    obtain ⟨omission, found⟩ := Option.isSome_iff_exists.mp cited
    obtain ⟨child, suffix, path, missing⟩ := omission.sound (inventory name requested omission found)
    cases answer : actual name with
    | none => exact (Hydra.Evaluation.Discovery.lookup_absent_iff _ _).mpr ⟨reported, cited⟩
    | some job =>
      rw [path] at answer requested
      exact False.elim (missing (edge _ _ _ job requested answer))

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
  split at ok <;> try contradiction
  cases e : indexConsistentRows sealed.rows <;> rw [e] at ok <;> cases ok
  rfl

/-- The path index cannot fabricate a positive or diagnostic. -/
public theorem Projection.report_cited (found : projection.reportAt name = some row) :
    projection.replay.Cites row := by
  obtain ⟨entry, _, hit⟩ := Option.bind_eq_some_iff.mp found
  cases event : entry.val.event <;> simp [event] at hit
  exact hit ▸ Sealed.cites_of_mem entry.property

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
  refine (filter_project _).mpr ⟨projected, List.all_eq_true.mpr ?_⟩
  intro target requested
  have same := agrees (x := target) requested
  cases answer : actual target <;> simp only [answer, Option.elim, Hydra.Evaluation.Discovery.lookup_present_iff,
    Hydra.Evaluation.Discovery.lookup_absent_iff, Projection.discovery, Set.mem_ofPred_eq] at same
  · rw [same.1]
    exact same.2
  · rw [same]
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

private def Projection.satisfies (p : Projection geometry) (requirements : List JobRequirement) : Bool :=
  let positive := fun path => (p.answer path).any Except.isOk
  requirements.all fun request => positive request.target && request.members.all positive

private theorem Projection.satisfies_iff : projection.satisfies requirements = true ↔
    ∀ path ∈ requiredPaths requirements, ∃ job, projection.answer path = some (.ok job) := by
  have positive (path : List String) : (projection.answer path).any Except.isOk = true ↔
      ∃ job, projection.answer path = some (.ok job) := by
    cases projection.answer path with
    | none => simp
    | some result => cases result <;> simp [Except.isOk, Except.toBool]
  simp only [← positive, ← List.all_eq_true, requiredPaths, List.all_flatMap]
  rfl

/-- After checking the entire journal require a positive at each requested
path. Neither a diagnostic nor a witnessed absence can satisfy this check. -/
public def Sealed.requireJobs (sealed : Sealed geometry) (requirements : List JobRequirement) :
    Option (Projection geometry) :=
  sealed.project.toOption.filter (·.satisfies requirements)

/-- Inspect the exact rows of a caller's already drained cursor. The caller
checks the producer, terminal and count. Return no observation for an invalid
stream, and keep a missing positive distinct from a structural error. This
does not issue a journal seal from caller-supplied bytes. -/
public def inspectCompleted (invocation : Invocation geometry) (received : Array ByteArray)
    (outcome : IetsJournal.TerminalOutcome) (requirements : List JobRequirement) :
    Option (Array (IetsInventory.Frame geometry) × Bool) := do
  let sealed ← (decodeRows invocation ⟨received.size, outcome⟩ received).toOption
  let rows := sealed.rows
  let paths ← (indexConsistentRows rows).toOption
  let satisfied := outcome == .completed && (Projection.mk sealed paths).satisfies requirements
  let frames := rows.filterMap fun row => match row.event with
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
  obtain ⟨projected, present⟩ := (filter_project _).mp checked
  refine ⟨projected, fun path requested => ?_⟩
  obtain ⟨job, hit⟩ := Projection.satisfies_iff.mp present path requested
  obtain ⟨row, found, event⟩ := Projection.answer_row hit
  exact ⟨job, row, hit, project_replay projected ▸ Projection.report_cited found, event⟩

/-- Check a finite dependency table bound to this producer and slice.
Every listed target is required, including explicit rows for leaves. A
missing member row never defaults to an empty member list. -/
public def Sealed.requireClosure (sealed : Sealed geometry) (expected : Invocation geometry)
    (root : List String) (table : List JobRequirement) : Option (Projection geometry) :=
  let names := table.map JobRequirement.target
  let listed := Std.HashSet.ofList names
  if sealed.invocation.producer = expected.producer ∧ sealed.invocation.chunk = expected.chunk ∧
      listed.size = names.length ∧ listed.contains root ∧
      table.all (fun row => row.members.all listed.contains) then
    sealed.requireJobs table
  else none

open Std.HashSet in
private theorem distinct_targets (names : List (List String)) :
    (ofList names).size = names.length ↔ names.Nodup := by
  induction names with
  | nil => simp
  | cons x xs ih =>
    have eq : (ofList (x :: xs)).size = ((ofList xs).insert x).size :=
      (equiv_iff_forall_mem_iff.mpr (by intro k; simp [mem_ofList, eq_comm (a := x)])).size_eq
    rw [eq, size_insert]
    have bound : (ofList xs).size ≤ xs.length := size_ofList_le
    by_cases h : x ∈ xs <;> simp [mem_ofList, h, ih]
    omega

variable {expected : Invocation geometry} {root : List String} {table : List JobRequirement}

/-- The target index checks exactly distinctness, root membership and closure under all listed members. -/
public theorem Sealed.requireClosure_iff : sealed.requireClosure expected root table = some projection ↔
    sealed.invocation.producer = expected.producer ∧ sealed.invocation.chunk = expected.chunk ∧
    (table.map JobRequirement.target).Nodup ∧ root ∈ table.map JobRequirement.target ∧
    (∀ row ∈ table, row.members ⊆ table.map JobRequirement.target) ∧
    sealed.requireJobs table = some projection := by
  simp [requireClosure, distinct_targets, and_assoc, -List.length_map, List.all_eq_true, List.subset_def]

/-- Every reachable job has a row of its own in the supplied table.
Membership alone does not identify a collector report. -/
public theorem Sealed.requireClosure_listed
    (checked : sealed.requireClosure expected root table = some projection)
    (edge : List String → List String → Prop)
    (complete : ∀ row ∈ table, ∀ child, edge row.target child → child ∈ row.members) :
    ∀ path, Relation.ReflTransGen edge root path → path ∈ table.map JobRequirement.target := by
  obtain ⟨_, _, _, initial, closed, _⟩ := requireClosure_iff.mp checked
  intro path walk
  induction walk with
  | refl => exact initial
  | tail _ step ih =>
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp ih
    exact closed row member (complete row member _ step)

/-- Supply the actual direct dependencies independently. If every listed
row covers its outgoing edges, every job reachable from the requested root
has a positive citation in this replay. Cycles need no special traversal. -/
public theorem Sealed.requireClosure_cited
    (checked : sealed.requireClosure expected root table = some projection)
    (edge : List String → List String → Prop)
    (complete : ∀ row ∈ table, ∀ child, edge row.target child → child ∈ row.members) :
    sealed.invocation.producer = expected.producer ∧ sealed.invocation.chunk = expected.chunk ∧
    sealed.project = .ok projection ∧
    ∀ path, Relation.ReflTransGen edge root path →
      ∃ job row, projection.answer path = some (.ok job) ∧
        sealed.Cites row ∧ row.event = .report ⟨path, .ok job⟩ := by
  have listed := requireClosure_listed checked edge complete
  obtain ⟨producer, chunk, _, _, _, jobs⟩ := requireClosure_iff.mp checked
  obtain ⟨projected, cited⟩ := requireJobs_cited jobs
  refine ⟨producer, chunk, projected, fun path walk => ?_⟩
  obtain ⟨row, member, eq⟩ := List.mem_map.mp (listed path walk)
  exact cited path (mem_requiredPaths.mpr ⟨row, member, .inl eq.symm⟩)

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
    constructor <;> intro path requested <;>
      obtain ⟨job, row, hit, cited, event⟩ := observed path requested <;>
      have found := positive path requested row job cited event
    · dsimp only
      rw [found]
      exact (Hydra.Evaluation.Discovery.lookup_present_iff _ _ _).mpr hit
    · exact ⟨job, found⟩
  · rintro ⟨agrees, present⟩
    refine (filter_project _).mpr ⟨projected, Projection.satisfies_iff.mpr ?_⟩
    intro path requested
    obtain ⟨job, found⟩ := present path requested
    refine ⟨job, (Hydra.Evaluation.Discovery.lookup_present_iff projection.discovery path job).mp ?_⟩
    simpa [found] using agrees (x := path) requested

private def Projection.indexed (p : Projection geometry) (path : List String) : Bool :=
  (p.byPath.find? path).any fun found => found.val.event.path == path

/-- Check closure of the whole named report tree in one unpartitioned
journal. Every enumerated child needs its own observation. A skipped node
leaves the tree open. Diagnostics are reports, never branch inventories. -/
public def Sealed.reportTree (sealed : Sealed geometry) : Option (Projection geometry) :=
  sealed.project.toOption.filter fun p =>
    geometry.count == 1 && p.indexed [] && p.replay.rows.all fun row =>
      match row.event with
      | .report _ => true
      | .inventory frame => frame.children.all fun child => p.indexed (frame.request.path ++ [child])

/-- A single projection and a static partition share the same path induction.
Only the rule for finding an observed child differs. -/
private def seen (views : List (Projection geometry)) (path : List String) : Bool :=
  views.any fun p => p.indexed path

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

private theorem projections_sound {views : List (Projection geometry)}
    (actual : List String → Option (Except Iets.Diagnostic Iets.Job))
    (children : List String → Set String)
    (root : seen views [] = true)
    (report : ∀ p ∈ views, ∀ row observed, p.replay.Cites row → row.event = .report observed →
      actual observed.name = some observed.result)
    (inventory : ∀ p ∈ views, ∀ row frame, p.replay.Cites row → row.event = .inventory frame →
      actual frame.request.path = none)
    (leaf : ∀ path result, actual path = some result → ∀ child suffix,
      actual (path ++ child :: suffix) = none)
    (edge : ∀ path child suffix result, actual (path ++ child :: suffix) = some result →
      child ∈ children path)
    (expanded : ∀ p ∈ views, ∀ row ∈ p.replay.rows, ∀ frame, row.event = .inventory frame →
      ∀ child ∈ children frame.request.path, seen views (frame.request.path ++ [child]) = true)
    (name : List String) (result : Except Iets.Diagnostic Iets.Job) :
    (∃ p ∈ views, p.answer name = some result) ↔ actual name = some result := by
  refine tree_closure_sound (seen := seen views) (actual := actual)
    (hasAnswer := fun path answer => ∃ p ∈ views, p.answer path = some answer) root ?_ ?_ name result
  · rintro _ _ ⟨p, member, found⟩
    obtain ⟨row, hit, event⟩ := Projection.answer_row found
    exact report p member _ _ (Projection.report_cited hit) event
  intro path reached
  obtain ⟨p, member, indexed⟩ := List.any_eq_true.mp reached
  obtain ⟨entry, hit, eq⟩ := (Option.any_eq_true _ _).mp indexed
  have cited := Sealed.cites_of_mem entry.property
  cases event : entry.val.event <;> simp [event, Event.path] at eq <;> subst path
  · have valid := report p member _ _ cited event
    constructor
    · intro value wanted
      simp [valid] at wanted
      exact ⟨p, member, by simp [Projection.answer, Projection.reportAt, hit, event, wanted]⟩
    · simp [leaf _ _ valid]
  · exact ⟨by simp [inventory p member _ _ cited event], fun child _ _ wanted =>
      expanded p member _ entry.property _ event child (edge _ _ _ _ wanted)⟩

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
  obtain ⟨projected, valid⟩ := (filter_project _).mp checked
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at valid
  obtain ⟨⟨one, root⟩, closed⟩ := valid
  have same := project_replay projected
  refine ⟨projected, funext fun name => Option.ext fun result => ?_⟩
  have sound := projections_sound (views := [projection]) actual children (by simpa [seen] using root)
    (by simpa [same] using report)
    (by simpa [same] using fun r f cited event => (inventory r f cited event).1)
    leaf edge (by
      intro p member r present frame event child listed
      obtain rfl := List.mem_singleton.mp member
      have valid := closed r present
      rw [event] at valid
      have faithful := (inventory r frame (same ▸ Sealed.cites_of_mem present) event).2
      simpa [seen] using Array.all_eq_true_iff_forall_mem.mp valid child
        ((faithful.mem_iff one child).mpr listed)) name result
  simpa using sound

end Hydra.Evaluator.IetsInventoryJournal
