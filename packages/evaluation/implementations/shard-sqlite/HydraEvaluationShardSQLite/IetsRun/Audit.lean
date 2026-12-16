module

public import HydraEvaluationShardSQLite.IetsRun
import all HydraEvaluationShardSQLite.IetsRun
import HydraEvaluation.IetsInventoryJournal.Partition
import all HydraEvaluation.IetsInventoryJournal.Reader
import Std.Data.HashSet.Basic

/-! Recheck the named report tree of a settled static partition. This
observation never enlarges or replaces the finite request receipt. -/

namespace Hydra.Controller.ShardAuthority.IetsRun

open Hydra.Evaluator
open IetsInventoryJournal (Invocation Sealed)

/-- Counts from one fresh terminal replay. A diagnostic stops traversal.
The counts describe reports and do not resolve aggregate membership. -/
public structure Audit where
  chunks : Nat
  jobs : Nat
  diagnostics : Nat
  deriving DecidableEq, Lean.ToJson

-- Only expose counts. Reconstruct each mixed stream inside the successful
-- replay callback, after the cursor has checked the exact source and count.
private def auditRows (config : Config StartFailure) (manifest : IetsCoverage.Manifest)
    (scope : SQLite.Obligation) (invocation : Invocation config.geometry)
    (rows : Array ParallelEvaluation.Row) (outcome : IetsJournal.TerminalOutcome) :
    Option (Sealed config.geometry) := do
  guard (manifest.complete config.parent scope (rows.filterMap ParallelEvaluation.Row.report?) outcome)
  let bytes := rows.map fun
    | .report _ line => line.toUTF8
    | .inventory raw => raw
  let journal ← (IetsInventoryJournal.decodeRows invocation ⟨bytes.size, outcome⟩ bytes).toOption
  guard (journal.requireJobs (selectedJobs config.geometry invocation.chunk manifest)).isSome
  return journal

private def audit (config : Config StartFailure) (observation : Sealing.Observation) :
    IO (Option Audit) := do
  let some limit := config.input.inventoryRowLimit | return none
  let some manifest := config.mixedManifest | return none
  let some scopes := config.initialScopes | return none
  let some initial := SQLite.initialPartition scopes | return none
  let some ⟨parent, .succeeded prior⟩ := observation.receipt | return none
  let frontier := observation.frontier
  unless parent == config.parent && frontier.matchesInitial parent initial &&
      frontier.entries.size == scopes.size && config.validPartition scopes &&
      config.input.operation.any Profiles.validOperation && manifest.certify observation == some prior.evidence &&
      config.compatibleHistory observation do return none
  let mut children := #[]
  let mut slices := #[]
  let mut facts : Std.HashSet (List String × String) := {}
  for entry in frontier.entries do
    let scope := entry.obligation
    let some (.settle shard assignment covered evidence successors) := entry.terminal | return none
    unless shard == scope.id && covered == scope.scope && successors.isEmpty &&
        (← config.settle parent scope assignment covered evidence successors) do return none
    let .ok route := config.route scope assignment | return none
    let some calls ← config.connect route.identity | return none
    let origin := route.origin
    let invocation : Invocation config.geometry :=
      ⟨⟨origin.authority, origin.attempt, origin.binding⟩, route.chunk⟩
    let reader := ParallelEvaluation.readerFor config.input route.chunk origin calls.reader
    let resolve := fun identity => pure (if identity == route.identity then some reader else none)
    let page := min config.pageReports (calls.maxPageReports.getD config.pageReports)
    if page == 0 then return none
    let .ok (child, journal) ← Sealing.replayWithin resolve parent scope assignment page
        (auditRows config manifest scope invocation)
        (fun row => row.report?.bind (Materialize.positiveProjection ∘ Prod.fst))
        (maxReports := some (min limit config.replayReports)) | return none
    children := children.push child
    slices := slices.push (invocation, journal)
    for positive in child.positives do
      facts := facts.insert (positive.name, positive.fact)
  -- A superseded citation can survive finite selection. Require it to agree
  -- with the current replay even when the current row is at another ordinal.
  unless observation.certify ⟨prior.evidence, children⟩ == some prior &&
      observation.canonical.all (fun report => facts.contains (report.name, report.fact)) do return none
  let ordered := (slices.mergeSort fun a b => a.1.chunk.val ≤ b.1.chunk.val).toList
  let some views := IetsInventoryJournal.partitionTree
      (ordered.map fun pair => pair.1.producer) (ordered.map Prod.snd) | return none
  let mut jobs := 0
  let mut diagnostics := 0
  for view in views do
    for row in view.replay.rows do
      if let .report report := row.event then
        match report.result with
        | .ok _ => jobs := jobs + 1
        | .error _ => diagnostics := diagnostics + 1
  return some ⟨views.length, jobs, diagnostics⟩

/-- Audit the existing parent without opening a controller or provisioning
a database. The configured resolver and settlement check must be read-only.
A missing witness supplies no conclusion about report absence. -/
public def Config.auditExisting (config : Config StartFailure) (sqlite database : System.FilePath) :
    IO (Option Audit) := do
  let some observation ← Sealing.observeExisting sqlite database config.parent.id | return none
  audit config observation

/-- Recheck the observed parent without starting a child, registering a
realization or attempting another seal. The serving histories must remain
faithful across the separate parent and journal reads. -/
public def Service.auditPartition (controller : Service StartFailure) : IO (Option Audit) := do
  let some observation ← controller.seals.observe controller.config.parent.id | return none
  audit controller.config observation

end Hydra.Controller.ShardAuthority.IetsRun
