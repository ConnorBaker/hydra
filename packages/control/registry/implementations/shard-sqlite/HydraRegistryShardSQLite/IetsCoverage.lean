module

public import HydraRegistryShards.ShardAuthority.Materialize
public import HydraRegistryShardSQLite.Sealing
import Std.Data.HashSet.Basic

/-!
# Completion of a finite Iets request

An independently supplied manifest fixes required names before evaluation. It can
require exact positive facts, or use facts observed under the provisioned input.
It can be satisfied from accepted reports and exact settled journals.
The checked domain is the finite request, so this policy makes no inference about
unreported jobs. Provisioning remains responsible for the immutable source closure,
effective evaluator configuration, and identity of every assigned journal.
-/

namespace Hydra.Controller.ShardAuthority.IetsCoverage

open Lean
open Hydra.Evaluator
open SQLite (Entry Obligation Parent Report)

/-- A required name with an optional fact fixed under live admission's normalization. -/
public structure Expected where
  name : List String
  fact : Option String
  deriving ToJson

/-- A nonempty finite request with one expected positive fact per segmented name. -/
public structure Manifest where
  private mk ::
  required : Array Expected

private def manifestOf (required : Array Expected) : Except String Manifest := do
  if required.isEmpty then throw "no Iets jobs were requested"
  let mut names : Std.HashSet (List String) := {}
  for job in required do
    let (duplicate, next) := names.containsThenInsert job.name
    if duplicate then throw "duplicate required Iets job name"
    names := next
  return ⟨required.mergeSort (fun left right => compare left.name right.name != .gt)⟩

/-- Bind the requested names and exact positive facts before launching any shard. -/
public def Manifest.create (jobs : Array (List String × Iets.Job)) : Except String Manifest :=
  manifestOf (jobs.map fun (name, job) => ⟨name, some (Materialize.positiveFact job)⟩)

/-- Require just the named positives, using the facts observed under the
parent's provisioned input. Current settled replays must preserve these facts. -/
public def Manifest.named (names : Array (List String)) : Except String Manifest :=
  manifestOf (names.map fun name => ⟨name, none⟩)

/-- The retained root scope and evidence use the same versioned manifest. -/
public def Manifest.evidence (manifest : Manifest) : String :=
  (toJson ("hydra.iets.required-positive.v1", manifest.required)).compress

public def Manifest.root (manifest : Manifest) (id : String) : Obligation :=
  ⟨id, manifest.evidence⟩

/-- Coverage membership is limited to the exact recorded request. -/
public def Manifest.member (manifest : Manifest) (parent : Parent) (evidence : String)
    (name : List String) : Bool :=
  parent.root.scope == manifest.evidence && evidence == manifest.evidence &&
    manifest.required.any (·.name == name)

/-- A fatal diagnostic or a failed prefix of a required name blocks the
manifest, including when the name is assigned to another shard. -/
public def Manifest.allowsReport (manifest : Manifest) (report : Iets.Report) : Bool :=
  match report.result with
  | .ok _ => true
  | .error diagnostic => !diagnostic.fatal &&
    !(manifest.required.any fun expected => report.name.isPrefixOf expected.name)

/-- Check the completed producer and each retained report. -/
public def Manifest.complete (manifest : Manifest) (parent : Parent) (_ : Obligation)
    (rows : Array (Iets.Report × String)) (outcome : IetsJournal.TerminalOutcome) : Bool :=
  parent.root.scope == manifest.evidence && outcome == .completed &&
    rows.all (manifest.allowsReport ∘ Prod.fst)

private def settledFor (report : Report) (entry : Entry) : Bool :=
  match entry.terminal with
  | some (.settle id assignment ..) =>
    id == report.shard && id == entry.obligation.id && assignment == report.assignment &&
      assignment.epoch == entry.epoch && some assignment.worker == entry.worker
  | _ => false

private def retained (observation : Sealing.Observation) (expected : Expected) : Bool :=
  match observation.canonical.find? (·.name == expected.name) with
  | none => false
  | some canonical =>
    canonical.parent == observation.frontier.parent && expected.fact.all (· == canonical.fact) &&
      observation.physical.any fun report =>
        report.parent == observation.frontier.parent && report.name == expected.name &&
          report.fact == canonical.fact && observation.frontier.entries.any (settledFor report)

/-- Match both the first accepted citation and an exact settled assignment's
positive receipt for every required fact. Generic sealing independently checks
that these settled physical receipts agree with retained journal pages. -/
public def Manifest.certify (manifest : Manifest) (observation : Sealing.Observation) : Option String :=
  if observation.frontier.parent.root.scope == manifest.evidence &&
      manifest.required.all (retained observation) then
    some manifest.evidence
  else none

/-- Identify the first required name whose positive evidence is insufficient.
This is an inventory decision. The controller can close the request with it
only after reconciling successful exact journal replays for every settled child. -/
public def Manifest.unsatisfied (manifest : Manifest) (observation : Sealing.Observation) :
    Option (List String) :=
  if observation.frontier.parent.root.scope == manifest.evidence then
    (manifest.required.find? fun expected => !retained observation expected).map (·.name)
  else none

end Hydra.Controller.ShardAuthority.IetsCoverage
