module

public import HydraEvaluationShardSQLite.Registry
public import HydraEvaluationShards.ShardAuthority.JournalBinding
public import HydraEvaluationShardSQLite.ReplayCheckpoint
public import HydraStoreApi.Evaluation
public import HydraIngestion.Remote
import HydraSqlSQLite.Client

/-!
# Parent evaluation closure

The authority refuses to close an active frontier. Once all obligations retire,
their commands and all accepted reports are stable under the ledger interface.
A successful seal also requires replay of every settled child journal and a
certificate covering the exact root request. The same replay check permits a
policy to close a completed request whose eligibility requirement was unmet.
An abandoned obligation permits only partial failure, even when its scope
denotes an empty set.
-/

namespace Hydra.Controller.ShardAuthority.Sealing

open Lean (FromJson ToJson)
open SQLite (Assignment Command Entry Obligation Parent Report Snapshot blob decode)
open Hydra.Sql.SQLite (absoluteDatabasePath query)
open Hydra.Evaluator.Journal (Reader)
open JournalBinding (Identity)

/-- Retained identity and exclusive bound of a fully read producer journal. -/
public structure Citation where
  shard : String
  assignment : Assignment
  invocation : UInt64
  attempt : UInt64
  reportCount : Nat
  deriving DecidableEq, Repr, FromJson, ToJson

/-- A successful replay matched the provisioned attempt and its immutable
source binding from ordinal zero through the terminal count. -/
public structure ChildReplay where
  private mk ::
  parent : Parent
  obligation : Obligation
  citation : Citation
  positives : Array Report

/-- A validated page establishes that this shard exceeds the controller's
configured replay budget. The terminal count may give a greater lower bound. -/
public structure ReplayBudgetExceeded where
  /-- The retained obligation whose journal could not be drained within the budget. -/
  shard : String
  /-- The number of physical rows this controller is configured to retain. -/
  limit : Nat
  /-- The observed lower bound on the number of physical rows. -/
  minimumRows : Nat
  deriving DecidableEq, Repr

/-- Obstacles to obtaining an exact seal witness. -/
public inductive ReplayObstacle where
  /-- No exact, complete, validated witness is available. -/
  | uncertified
  /-- A validated page exceeds the requested resource budget. -/
  | budget (detail : ReplayBudgetExceeded)
  /-- The next pass can resume a verified prefix. -/
  | progress (shard : String) (checked : ReplayCheckpoint.Progress)

/-- Resolve and read the whole terminal journal named by the assigned worker.
The trusted resolver attaches its configured authority. The paging interface
requires the provisioned attempt and source on each page. `complete` checks the
outcome and full reports, including diagnostics, and may retain extra evidence
from these same rows. `project` normalizes every positive observation. A
bounded read requests at most one row beyond the available budget to detect
exhaustion even when the next page has no terminal marker. -/
public def replayWithin [DecidableEq Event] [DecidableEq Outcome]
    (resolve : Identity → IO (Option (Reader ByteArray Event Outcome)))
    (parent : Parent) (obligation : Obligation) (assignment : Assignment) (limit : Nat)
    (complete : Array Event → Outcome → Option Evidence) (project : Event → Option (List String × String))
    (maxReports : Option Nat := none) :
    IO (Except ReplayObstacle (ChildReplay × Evidence)) := do
  let .ok identity := Identity.parse assignment.worker | return .error .uncertified
  let some source := identity.source | return .error .uncertified
  let some reader ← resolve identity | return .error .uncertified
  let attempt := identity.producerAttempt
  let mut cursor := Hydra.Evaluator.Remote.Cursor.initial attempt source
  let mut positives := #[]
  repeat
    let remaining := maxReports.elim limit (fun bound => min limit (bound - cursor.next + 1))
    let .ok progress ← Hydra.Evaluator.Remote.poll reader cursor remaining | return .error .uncertified
    if let some bound := maxReports then
      let observed := progress.cursor.terminal.elim progress.cursor.next (·.reportCount)
      if bound < observed then return .error (.budget ⟨obligation.id, bound, observed⟩)
    for row in progress.reports do
      if let some (name, fact) := project row.report then
        positives := positives.push ⟨parent, obligation.id, assignment, row.ordinal, name, fact⟩
    cursor := progress.cursor
    if let some outcome := cursor.outcome then
      let some checked := complete cursor.received outcome | return .error .uncertified
      return .ok (⟨parent, obligation, ⟨obligation.id, assignment, attempt.invocation, attempt.number,
        cursor.next⟩, positives⟩, checked)
    if progress.reports.isEmpty then return .error .uncertified
  return .error .uncertified

/-- Obtain a checked witness when the caller needs only successful evidence. -/
public def replayWith [DecidableEq Event] [DecidableEq Outcome]
    (resolve : Identity → IO (Option (Reader ByteArray Event Outcome)))
    (parent : Parent) (obligation : Obligation) (assignment : Assignment) (limit : Nat)
    (complete : Array Event → Outcome → Option Evidence) (project : Event → Option (List String × String))
    (maxReports : Option Nat := none) :
    IO (Option (ChildReplay × Evidence)) :=
  Except.toOption <$> replayWithin resolve parent obligation assignment limit complete project maxReports

/-- Check the exact assigned producer's terminal replay and retain its citation
and positive observations. -/
public def replay [DecidableEq Event] [DecidableEq Outcome]
    (resolve : Identity → IO (Option (Reader ByteArray Event Outcome)))
    (parent : Parent) (obligation : Obligation) (assignment : Assignment) (limit : Nat)
    (complete : Array Event → Outcome → Bool) (project : Event → Option (List String × String))
    (maxReports : Option Nat := none) : IO (Option ChildReplay) :=
  (·.map Prod.fst) <$> replayWith resolve parent obligation assignment limit
    (fun rows outcome => if complete rows outcome then some () else none) project maxReports

/-- The policy's whole-root certificate and exact replay references retained
with a successful seal. The positive facts remain in the report ledger. -/
public structure CertifiedCoverage where
  evidence : String
  children : Array Citation
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Terminal result of the accepted parent request. -/
public inductive Outcome where
  /-- The supplied coverage certificate can justify name absence. -/
  | succeeded (coverage : CertifiedCoverage)
  /-- An outstanding obligation failed and its names remain unresolved. -/
  | partialFailure
  /-- The completed journals did not meet a request policy. They certify no absence. -/
  | unsatisfied (reason : String) (children : Array Citation)
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Immutable terminal observation for one exact accepted parent binding. -/
public structure Receipt where
  parent : Parent
  outcome : Outcome
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Frontier, compatible first reports, all accepted physical report receipts,
and the terminal receipt, read together from one committed SQLite statement. -/
public structure Observation where
  frontier : Snapshot
  canonical : Array Report
  physical : Array Report
  receipt : Option Receipt
  deriving Repr, FromJson

/-- Recover a completed child witness from verified ranges of its frozen
ledger. The parent will reconcile these rows again before writing any seal. -/
public def Observation.checkpointReplay (observation : Observation) (witness : ReplayCheckpoint.Verified) :
    Option ChildReplay := do
  let request := witness.request
  guard (observation.frontier.parent == request.parent && observation.frontier.entries.any fun entry =>
    entry.obligation == request.obligation && entry.terminal == some request.settlement &&
      entry.epoch == request.assignment.epoch && entry.worker == some request.assignment.worker)
  let identity ← (Identity.parse request.assignment.worker).toOption
  return ⟨request.parent, request.obligation, ⟨request.obligation.id, request.assignment,
    identity.invocation, identity.attempt, witness.count⟩, witness.positives⟩

public abbrev Lookup := Hydra.Evaluation.Outcome Report Empty

private def covers (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String) : Bool :=
  match observation.receipt with
  | some ⟨parent, .succeeded coverage⟩ => member parent coverage.evidence name
  | _ => false

/-- Interpret this runtime observation as the named discovery model. The
positive ledger records only jobs, while the replay checker handles diagnostics. -/
public def Observation.discovery (observation : Observation)
    (member : Parent → String → List String → Bool) :
    Hydra.Evaluation.Discovery (List String) Report Empty where
  report name := (observation.canonical.find? (·.name == name)).map Except.ok
  coverage := {name | covers observation member name = true}

/-- Negative observations are available only inside a certified request scope.
Interpret membership with the same policy and certificate used at closure. -/
public def Observation.lookup (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String) : Lookup :=
  match observation.canonical.find? (·.name == name) with
  | some report => .present report
  | none => if covers observation member name then .absent else .unknown

/-- The executable lookup presents exactly the report and coverage semantics
of its observation. -/
public theorem Observation.lookup_denotes (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String) :
    observation.lookup member name = (observation.discovery member).lookup name := by
  classical
  let discovery := observation.discovery member
  have foundReport : discovery.report name =
      (observation.canonical.find? (·.name == name)).map Except.ok := rfl
  have covered : name ∈ discovery.coverage ↔ covers observation member name = true := Iff.rfl
  cases found : observation.canonical.find? (·.name == name) with
  | some report =>
    have present := (discovery.lookup_present_iff name report).mpr (by simp [foundReport, found])
    simp [lookup, found, discovery, ← present]
  | none =>
    have unreported : discovery.report name = none := by simp [foundReport, found]
    have absent := discovery.lookup_absent_iff name
    by_cases hasCoverage : covers observation member name = true
    · have lookupAbsent := absent.mpr ⟨unreported, covered.mpr hasCoverage⟩
      change observation.lookup member name = discovery.lookup name
      simp [lookup, found, hasCoverage, lookupAbsent]
    · change observation.lookup member name = discovery.lookup name
      cases observed : discovery.lookup name with
      | present report =>
        have reported := (discovery.lookup_present_iff name report).mp observed
        simp [unreported] at reported
      | absent => exact (hasCoverage (covered.mp (absent.mp observed).2)).elim
      | error diagnostic => exact diagnostic.elim
      | unknown => simp [lookup, found, hasCoverage]

/-- Within this observation API an absence entails both successful coverage
of the queried name and lack of any retained positive citation for that name. -/
public theorem Observation.lookup_absent_iff (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String) :
    observation.lookup member name = .absent ↔
      observation.canonical.find? (·.name == name) = none ∧
        ∃ parent coverage, observation.receipt = some ⟨parent, .succeeded coverage⟩ ∧
          member parent coverage.evidence name = true := by
  rw [lookup_denotes, Hydra.Evaluation.Discovery.lookup_absent_iff]
  simp only [discovery, Option.map_eq_none_iff, Set.mem_ofPred_eq]
  cases receipt : observation.receipt with
  | none => simp [covers, receipt]
  | some value =>
    rcases value with ⟨parent, outcome⟩
    cases outcome <;> simp [covers, receipt, and_assoc]

/-- An unmet request policy preserves uncertainty about any unreported name. -/
public theorem Observation.lookup_unsatisfied_unknown (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String)
    {parent : Parent} {reason : String} {children : Array Citation}
    (receipt : observation.receipt = some ⟨parent, .unsatisfied reason children⟩)
    (unreported : observation.canonical.find? (·.name == name) = none) :
    observation.lookup member name = .unknown := by
  simp [lookup, covers, receipt, unreported]

/-- The policy certifies the exact parent input and root scope from the retained
settlement evidence and the full canonical inventory, including positives from
superseded assignments. Supply successful replay witnesses under that same
policy with a projection defined for every positive. The closure transaction
checks those positives against the accepted physical ledger. -/
public structure Coverage where
  evidence : String
  children : Array ChildReplay

public abbrev CheckSuccess := Observation → IO (Option Coverage)

/-- A policy can explain a completed request in terms of exact replay, or
leave it open when it lacks a terminal observation. -/
public inductive Decision where
  /-- A journal or decision input is unavailable or unfinished. -/
  | pending
  /-- The retained child can be replayed with a larger resource allowance. -/
  | replayBudgetExceeded (detail : ReplayBudgetExceeded)
  /-- A bounded pass verified part of this journal and left the parent open. -/
  | replayProgress (shard : String) (checked : ReplayCheckpoint.Progress)
  /-- The policy's certificate justifies name coverage. -/
  | covered (coverage : Coverage)
  /-- Exact replay established that the request did not meet its eligibility rule. -/
  | unsatisfied (reason : String) (children : Array ChildReplay)

/-- Determine the request policy from one committed view and exact journals. -/
public abbrev CheckDecision := Observation → IO Decision

public inductive Result where
  | sealed (receipt : Receipt)
  | replayed (receipt : Receipt)
  | conflict
  | unknownParent
  | notReady
  | uncertified
  | replayBudgetExceeded (detail : ReplayBudgetExceeded)
  | replayProgress (shard : String) (checked : ReplayCheckpoint.Progress)
  deriving DecidableEq, Repr

public structure Store where
  «seal» : Parent → IO Result
  observe : String → IO (Option Observation)

private def observeWith (read : String → IO String) (roster : Option Ledger.Roster) (parent : String) :
    IO (Option Observation) := do
  let key := blob parent
  let answer ← read s!"
    WITH frontier(value) AS ({SQLite.snapshotSql parent})
    SELECT CASE WHEN {SQLite.matchesRoster parent roster} THEN json_object(
      'frontier', json(frontier.value),
      'canonical', json(({SQLite.reportInventorySql parent})),
      'physical', json((
        SELECT json_group_array(json(CAST(report AS TEXT)) ORDER BY shard, epoch, worker, ordinal)
        FROM hydra_shard_report_receipts WHERE parent = {key})),
      'receipt', json((SELECT CAST(receipt AS TEXT) FROM hydra_shard_seals WHERE parent = {key})))
    ELSE 'mismatch' END FROM frontier;"
  if answer == "mismatch" then throw (IO.userError "different shard roster")
  if answer.isEmpty then return none
  let observation ← decode (α := Observation) answer
  if let some receipt := observation.receipt then
    unless receipt.parent = observation.frontier.parent do
      throw (IO.userError "seal does not match the retained parent binding")
  return some observation

private def observe (executable database : System.FilePath) (roster : Option Ledger.Roster) (parent : String) :
    IO (Option Observation) :=
  observeWith (fun sql => query executable database sql) roster parent

/-- Observe a parent through a read-only connection to an existing database.
No registry initialization, seal or receipt replay takes place. -/
public def observeExisting (executable database : System.FilePath) (parent : String)
    (roster : Option Ledger.Roster := none) : IO (Option Observation) :=
  observeWith (Hydra.Sql.readOnlySQLite executable database) roster parent

private def settledUnder (entry : Entry) : Option (String × Assignment) :=
  match entry.terminal with
  | some (.settle id assignment ..) =>
    if id == entry.obligation.id && assignment.epoch == entry.epoch &&
        some assignment.worker == entry.worker then
      some (id, assignment)
    else none
  | _ => none

private theorem settlementBinding {entry : Entry} {shard : String} {assignment : Assignment}
    (found : settledUnder entry = some (shard, assignment)) :
    shard = entry.obligation.id ∧ assignment.epoch = entry.epoch ∧
      some assignment.worker = entry.worker ∧
      ∃ covered evidence successors,
        entry.terminal = some (.settle shard assignment covered evidence successors) := by
  cases terminal : entry.terminal with
  | none => simp [settledUnder, terminal] at found
  | some command =>
    cases command with
    | claim => simp [settledUnder, terminal] at found
    | abandon => simp [settledUnder, terminal] at found
    | settle id authority covered evidence successors =>
      simp only [settledUnder, terminal] at found
      split at found <;> simp_all

private def isAbandoned (entry : Entry) : Bool :=
  match entry.terminal with
  | some (.abandon ..) => true
  | _ => false

private def sameChild (shard : String) (assignment : Assignment) (child : ChildReplay) : Bool :=
  child.citation.shard == shard && child.citation.assignment == assignment

private def matchesChild (observation : Observation) (entry : Entry) (child : ChildReplay) : Bool :=
  let physical := observation.physical.filter fun report =>
    report.shard == child.citation.shard && report.assignment == child.citation.assignment
  child.parent == observation.frontier.parent && child.obligation == entry.obligation &&
    physical.mergeSort (fun left right => left.ordinal ≤ right.ordinal) == child.positives

private def matchesEntry (observation : Observation) (coverage : Coverage) (entry : Entry) : Bool :=
  match settledUnder entry with
  | some (shard, assignment) =>
    (coverage.children.find? (sameChild shard assignment)).any (matchesChild observation entry)
  | none => false

/-- Compare proposed replay evidence with every exact settled assignment and
its physical positive receipts in the committed view. -/
public def Observation.certify (observation : Observation) (coverage : Coverage) :
    Option CertifiedCoverage := do
  let entries := observation.frontier.entries
  if entries.size == coverage.children.size && entries.all (matchesEntry observation coverage) then
    let citations := (coverage.children.map (·.citation)).mergeSort (fun left right => left.shard ≤ right.shard)
    return ⟨coverage.evidence, citations⟩
  else none

private theorem checked_entry {observation : Observation}
    {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) :
    matchesEntry observation coverage entry = true := by
  have checked : observation.frontier.entries.all (matchesEntry observation coverage) = true := by
    simp only [Observation.certify] at accepted
    split at accepted
    · exact (Bool.and_eq_true_iff.mp (by assumption)).2
    · contradiction
  obtain ⟨i, bound, atIndex⟩ := Array.mem_iff_getElem.mp retained
  rw [← atIndex]
  exact Array.all_eq_true.mp checked i bound

/-- A checked candidate witnessed a settlement for each retained obligation.
An unresolved obligation or abandonment cannot count as coverage. -/
public theorem Observation.certify_requires_settlement {observation : Observation}
    {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) :
    ∃ id assignment covered evidence successors,
      entry.terminal = some (.settle id assignment covered evidence successors) := by
  have matched := checked_entry accepted retained
  cases settlement : settledUnder entry with
  | none => simp [matchesEntry, settlement] at matched
  | some scope =>
    obtain ⟨_, _, _, covered, evidence, successors, terminal⟩ := settlementBinding settlement
    exact ⟨scope.1, scope.2, covered, evidence, successors, terminal⟩

/-- Each retained obligation has an exact replay candidate with precisely the
positive reports accepted for that physical authority. -/
public theorem Observation.certify_reconciles_positives {observation : Observation}
    {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) :
    ∃ child ∈ coverage.children, child.parent = observation.frontier.parent ∧
      child.obligation = entry.obligation ∧ child.citation.shard = entry.obligation.id ∧
      child.citation.assignment.epoch = entry.epoch ∧
      some child.citation.assignment.worker = entry.worker ∧
      ∀ report, report ∈ child.positives ↔ report ∈ observation.physical ∧
        report.shard = child.citation.shard ∧ report.assignment = child.citation.assignment := by
  have matched := checked_entry accepted retained
  cases settlement : settledUnder entry with
  | none => simp [matchesEntry, settlement] at matched
  | some assignment =>
    let candidates := coverage.children.find? (sameChild assignment.1 assignment.2)
    have found : candidates.any (matchesChild observation entry) = true := by
      simpa [matchesEntry, settlement, candidates] using matched
    obtain ⟨child, witness, exactMatch⟩ := (Option.any_eq_true _ _).mp found
    have fields := Bool.and_eq_true_iff.mp exactMatch
    have binding := Bool.and_eq_true_iff.mp fields.1
    have exactChild := Array.find?_some witness
    simp only [sameChild, Bool.and_eq_true_iff, beq_iff_eq] at exactChild
    obtain ⟨shard, epoch, worker, _⟩ := settlementBinding settlement
    refine ⟨child, Array.mem_of_find?_eq_some witness, beq_iff_eq.mp binding.1,
      beq_iff_eq.mp binding.2, exactChild.1.trans shard, exactChild.2 ▸ epoch,
      exactChild.2 ▸ worker, fun report => ?_⟩
    rw [← beq_iff_eq.mp fields.2, Array.mem_mergeSort, Array.mem_filter]
    simp only [Bool.and_eq_true_iff, beq_iff_eq]

private def commit (executable database : System.FilePath) (roster : Option Ledger.Roster) (observation : Observation)
    (outcome : Outcome) : IO Result := do
  let parent := observation.frontier.parent
  let key := blob parent.id
  let receipt : Receipt := ⟨parent, outcome⟩
  let expectsAbandonment := match outcome with | .partialFailure => 1 | _ => 0
  -- A terminal frontier cannot be extended or publish fresh physical reports.
  -- Compare its shape and inventories again in the same write transaction as the seal.
  let answer ← query executable database s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_shard_seals (parent, receipt)
    SELECT p.parent, {blob receipt} FROM hydra_shard_parents AS p
    WHERE p.parent = {key} AND p.description = {blob parent} AND {SQLite.matchesRoster parent.id roster}
      AND NOT EXISTS (SELECT 1 FROM hydra_shard_obligations WHERE parent = p.parent AND terminal IS NULL)
      AND (SELECT count(*) FROM hydra_shard_obligations WHERE parent = p.parent)
        = {observation.frontier.entries.size}
      AND (SELECT count(*) FROM hydra_shard_reports WHERE parent = p.parent)
        = {observation.canonical.size}
      AND (SELECT count(*) FROM hydra_shard_report_receipts WHERE parent = p.parent)
        = {observation.physical.size}
      AND EXISTS (SELECT 1 FROM hydra_shard_obligations AS o JOIN hydra_shard_receipts AS r
        ON r.parent = o.parent AND r.operation = o.terminal
        WHERE o.parent = p.parent AND r.result = 'abandoned') = {expectsAbandonment}
    ON CONFLICT (parent) DO NOTHING;
    SELECT json_array(changes() = 1, json(CAST(receipt AS TEXT)))
      FROM hydra_shard_seals WHERE parent = {key} AND {SQLite.matchesRoster parent.id roster};
    COMMIT;"
  if answer.isEmpty then return .notReady
  let (inserted, retained) ← decode (α := Nat × Receipt) answer
  unless retained.parent = parent do
    throw (IO.userError "seal does not match the requested parent binding")
  return if inserted == 1 then .sealed retained else .replayed retained

private def closeParent (executable database : System.FilePath) (roster : Option Ledger.Roster) (check : CheckDecision) (parent : Parent) :
    IO Result := do
  let some view ← observe executable database roster parent.id | return .unknownParent
  unless view.frontier.parent = parent do return .conflict
  if let some prior := view.receipt then return .replayed prior
  if view.frontier.entries.any (·.terminal.isNone) then return .notReady
  if view.frontier.entries.any isAbandoned then return ← commit executable database roster view .partialFailure
  match ← check view with
  | .pending => return .uncertified
  | .replayBudgetExceeded detail => return .replayBudgetExceeded detail
  | .replayProgress shard checked => return .replayProgress shard checked
  | .covered coverage =>
    let some certified := view.certify coverage | return .uncertified
    commit executable database roster view (.succeeded certified)
  | .unsatisfied reason children =>
    let some verified := view.certify ⟨reason, children⟩ | return .uncertified
    commit executable database roster view (.unsatisfied reason verified.children)

/-- Open an adapter for coverage and final eligibility decisions on an existing
registry. The checker can read independent journals without holding the write
lock. A retry recovers the first terminal receipt without invoking the checker.
After upgrading, run the current SQLite.openRegistry on the retained database
first to install the roster tables. Keep earlier writer binaries fenced. -/
public def openDecisionStore (executable database : System.FilePath) (check : CheckDecision)
    (roster : Option Ledger.Roster := none) : IO Store := do
  let database ← absoluteDatabasePath database
  return ⟨closeParent executable database roster check, observe executable database roster⟩

/-- Open an adapter for policies that determine coverage or leave the request
open. The database must have been initialized by `SQLite.openRegistry`. -/
public def openStore (executable database : System.FilePath) (check : CheckSuccess)
    (roster : Option Ledger.Roster := none) : IO Store :=
  openDecisionStore executable database (roster := roster) fun observation => do
    return (← check observation).elim .pending .covered

end Hydra.Controller.ShardAuthority.Sealing
