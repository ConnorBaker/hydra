module

public import HydraRegistryShards.ShardAuthority.Materialize
public import HydraRegistryShardSQLite.Sealing
import all HydraRegistryShardSQLite.Sealing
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
open SQLite (Obligation Parent)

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

-- A single request can stop at the first hit. For repeated queries, index
-- only actual bindings; a stale or unrelated row contributes no key.
private def withMembership {α Key β : Type} [BEq Key] [Hashable Key]
    (rows : Array α) (key : α → Option Key) (queries : Nat) (use : (Key → Bool) → β) : β :=
  if queries ≤ 1 then use fun k => rows.any (key · == some k)
  else
    let index := Thunk.mk fun _ => Std.HashSet.ofArray (rows.filterMap key)
    use fun k => index.get.contains k

-- An unrelated scope has neither a certificate nor a failure. Otherwise
-- the first missing job is decisive. Only settled receipts may justify a
-- canonical fact; the citation itself may predate a replacement.
private def Manifest.assess (manifest : Manifest) (observation : Sealing.Observation) :
    Option (String ⊕ List String) := do
  let parent := observation.frontier.parent
  let evidence := manifest.evidence
  guard (parent.root.scope == evidence)
  let missing := Sealing.withFirst observation.canonical (·.name) manifest.required.size fun first =>
    withMembership observation.frontier.entries Sealing.settledUnder observation.physical.size fun current =>
    let positive (r : SQLite.Report) :=
      if current (r.shard, r.assignment) && r.parent == parent then some (r.name, r.fact) else none
    withMembership observation.physical positive manifest.required.size fun retained =>
    manifest.required.find? fun job => !(first job.name).any fun r =>
      r.parent == parent && job.fact.all (r.fact == ·) && retained (job.name, r.fact)
  return missing.elim (.inl evidence) fun job => .inr job.name

/-- Match both the first accepted citation and an exact settled assignment's
positive receipt for every required fact. Generic sealing independently checks
that these settled physical receipts agree with retained journal pages. -/
public def Manifest.certify (manifest : Manifest) (observation : Sealing.Observation) : Option String :=
  (manifest.assess observation).bind Sum.getLeft?

/-- Identify the first required name whose positive evidence is insufficient.
This is an inventory decision. The controller can close the request with it
only after reconciling successful exact journal replays for every settled child. -/
public def Manifest.unsatisfied (manifest : Manifest) (observation : Sealing.Observation) :
    Option (List String) :=
  (manifest.assess observation).bind Sum.getRight?

end Hydra.Controller.ShardAuthority.IetsCoverage
