module

public import HydraAdmission.LiveAdmission
public import HydraFoundation.Hex
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraRegistryShards.ShardAuthority.Materialize
public import HydraWeb.Jobsets.Durable
public import HydraWeb.Jobsets.NativeWorker
public import HydraWebLocal.Jobsets.Definition
public import Std.Data.ExtTreeMap
public import Std.Data.ExtTreeSet
import HydraFoundation.Config
import HydraFoundation.Distinct

/-! Planner admission for a fixed native realization pool. Evaluation and
worker launch use separate authorities. -/

public section

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller
open Hydra.Controller.RealizationHandoff (SelectedIntent)

structure WorkEvidence where
  derivationPath : String
  outputs : Array (String × Option String)
  originStore : Option String := none
  deriving FromJson

def WorkEvidence.encode (derivationPath : String) (outputs : Array (String × Option String)) : ByteArray :=
  (Json.mkObj [("derivationPath", toJson derivationPath), ("outputs", toJson outputs)]).compress.toUTF8

def WorkEvidence.decode (intent : SelectedIntent) : IO WorkEvidence := do
  let some text := String.fromUTF8? intent.evidence | throw (IO.userError "invalid registered work evidence")
  let json ← IO.ofExcept (Json.parse text)
  let fields ← IO.ofExcept json.getObj?
  if fields.contains "parent" then
    let report ← IO.ofExcept (ShardAuthority.Materialize.SelectedIntent.report? intent)
    let producer ← IO.ofExcept (ShardAuthority.Materialize.Report.producer report)
    let job ← IO.ofExcept (ShardAuthority.Materialize.Report.job report)
    return ⟨job.drvPath, job.outputs, some producer.originStore⟩
  let evidence : WorkEvidence ← IO.ofExcept (fromJson? json)
  return { evidence with originStore := none }

namespace NativeAdmission

abbrev Planner := Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan)

structure Controller where
  private mk ::
  private journal : GrantProposalJournal.Journal UInt64 UInt64 String
  private worker : NativeWorker.Pool
  private pool : String
  private slots : Nat
  private planner : Planner

/-- All controllers of this pool use the same protected registration,
proposal and launch histories under the same fixed policy. -/
def openWith (journal : GrantProposalJournal.Journal UInt64 UInt64 String)
    (pool : String) (slots : Nat)
    (worker : NativeWorker.Pool) (planner : Planner) : IO Controller := do
  return ⟨journal, worker, pool, slots, planner⟩

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd

private abbrev SelectionKey := UInt64 × UInt64 × List String × String

private def selections (durable : DurableService) (scopes : Array Scope)
    (available : DurableReceipt → Bool) : IO (Std.ExtTreeSet SelectionKey lexOrd.compare) := do
  let mut selected := ∅
  for run in ← durable.inventoryScopes scopes do
    if run.binding.producer.shards.isSome || !available run then continue
    for pick in run.binding.selections do
      selected := selected.insert (run.attempt.invocation, run.attempt.number, pick.name, pick.output)
  return selected

private def selection (selected : Std.ExtTreeSet SelectionKey lexOrd.compare) (intent : SelectedIntent) :
    IO (Option Hydra.Evaluator.Iets.Job) := do
  let ⟨attempt, name, output⟩ := intent.origin
  unless selected.contains (attempt.invocation, attempt.number, name, output) do return none
  let .ok evidence ← (WorkEvidence.decode intent).toBaseIO | return none
  unless intent.evidence == WorkEvidence.encode evidence.derivationPath evidence.outputs do return none
  return some ⟨evidence.derivationPath, evidence.outputs⟩

private def verify (reply : Hydra.Completion.GrantRecovery.Result) : IO Unit := do
  unless reply matches .recorded _ do
    throw (IO.userError "native realization grant disagrees with the prepared call")

private def observe (events : Array (AdmissionLoop.Observation UInt64 UInt64 String)) : IO Unit := do
  for event in events do
    match event with
    | .pendingReadFailed cause | .candidateReadFailed cause | .authorizationFailed _ cause
    | .submission _ (.preparationUncertain cause)
    | .submission _ (.submitted _ (some (.error cause)))
    | .recovered _ (.journalReadFailed cause)
    | .recovered _ (.lookedUp (.error cause) _)
    | .recovered _ (.lookedUp _ (some (.error cause))) => throw cause
    | .submission _ .preparationConflict | .recovered _ .preparationConflict
    | .submission _ (.submitted _ (some (.ok .conflict)))
    | .recovered _ (.lookedUp _ (some (.ok .conflict))) =>
      throw (IO.userError "conflicting native realization proposal or receipt")
    | .submission _ (.submitted trace _) =>
      if let .grant reply ← IO.ofExcept trace.result then verify reply
    | .recovered _ (.lookedUp (.ok (some reply)) _) => verify reply
    | _ => pure ()

/-- Reconcile once from selected registrations. The materializer owns
report attribution. Both the registrations and the worker policy
must remain valid through grant. The planner only selects fresh calls.
A previous choice can be retried after an empty receipt lookup. -/
def Controller.run (controller : Controller) (durable : DurableService) (scopes : Array Scope)
    (intents : RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt (List String) String ByteArray)
    (available : DurableReceipt → Bool := fun _ => true) : IO Unit := do
  let selected ← selections durable scopes available
  let id ← Hydra.Hex.randomHex 16
  controller.worker.admit controller.journal controller.pool controller.slots id
    intents (selection selected) controller.planner observe

end NativeAdmission

/-! Current availability for multiple outputs of one native job. -/

namespace NativeFamily

open Hydra.Controller Hydra.Jobset
open Hydra.Controller.RealizationHandoff (SelectedIntent)

/-- Retain the original registration and its winning observation through the family read. -/
public structure Row where
  /-- The exact report registration. -/
  intent : SelectedIntent
  /-- The dispatch key selected from that inventory. -/
  key : Completion.Key
  /-- The scalar response before the joint check. -/
  build : Build
  /-- The checked winning reference when retention was confirmed. -/
  member : Option NativePublication.Member

private def aligned (first row : Row) : Bool := Id.run do
  let some member := row.member | return false
  let result := member.result.receipt.result
  return row.intent.origin.attempt == first.intent.origin.attempt &&
    row.intent.ordinal == first.intent.ordinal && row.intent.evidence == first.intent.evidence &&
    row.intent.origin.name == row.build.selection.name &&
    row.intent.origin.selection == row.build.selection.output &&
    row.key == member.result.handle.key &&
    row.build.derivationPath == first.build.derivationPath &&
    row.build.derivationPath == result.derivationPath &&
    row.build.selection.output == result.outputName &&
    row.build.status == .succeeded && row.build.outputPath == some result.path &&
    row.build.publication.any (fun info => info.retained && info.destination == member.destination.name)

/-- Absence or a failed receiving operation withholds the whole family.
Use registration order only to pair each handle with its own artifact. -/
public def observe (destination : NativePublication.Destination) (requested : Array Selection)
    (rows : Array Row) : IO Bool := do
  let some first := rows[0]? | return false
  unless exactSelections requested (rows.map (·.build)) &&
      requested.allDistinctBy (·.output) &&
      rows.allDistinctBy (fun row => (row.key.request, row.key.generation)) &&
      rows.all (aligned first) do return false
  let live ← (destination.observeFamily (rows.filterMap (·.member))).toBaseIO
  return live.toOption.join.isSome

-- Traverse job names in key order. Let `alter` release the previous bucket
-- before appending, retaining registration order without a shared push.
private def groups (name : α → List String) (xs : Array α) :
    Std.ExtTreeMap (List String) (Array α) compare :=
  xs.foldl (fun m x => m.alter (name x) (some <| ·.getD #[] |>.push x)) {}

/-- Group by the segmented names from the durable request. A missing
registration cannot turn a multiple-output request into a singleton. -/
public def unavailable (destination : Option NativePublication.Destination)
    (requested : Array Selection) (rows : Array Row) : IO (Std.ExtTreeSet (List String) compare) := do
  let some destination := destination | return {}
  let inventory := groups (·.build.selection.name) rows
  (groups (·.name) requested).toList.foldlM (fun withheld (name, selections) => do
    if selections.size ≤ 1 then return withheld
    if ← observe destination selections (inventory.getD name #[]) then return withheld
    return withheld.insert name) {}

/-- Preserve the worker outcome and any earlier explanation of an
unavailable path. A failed joint read can only remove publication. -/
public def display (withheld : Std.ExtTreeSet (List String) compare) (build : Build) : Build :=
  match build.publication with
  | some info =>
    if info.retained && withheld.contains build.selection.name then
      { build with outputPath := none, publication := some { info with
          retained := false, message := some "selected outputs unavailable together" } }
    else build
  | none => build

end NativeFamily

end Hydra.Web.Jobsets
