module

public import HydraAdmission.LiveAdmission
public import HydraFoundation.Hex
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraRegistryShards.ShardAuthority.Materialize
public import HydraWeb.Jobsets.Durable
public import HydraWeb.Jobsets.NativeWorker
import HydraFoundation.Config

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

private abbrev SelectionKey := UInt64 × UInt64 × List String × String

private def selections (durable : DurableService) (scopes : Array Scope)
    (available : DurableReceipt → Bool) : IO (Std.HashSet SelectionKey) := do
  let mut selected := ∅
  for scope in scopes do
    for run in ← durable.inventory scope do
      if run.binding.producer.shards.isSome || !available run then continue
      for pick in run.binding.selections do
        selected := selected.insert (run.attempt.invocation, run.attempt.number, pick.name, pick.output)
  return selected

private def selection (selected : Std.HashSet SelectionKey) (intent : SelectedIntent) :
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
  let id := Hydra.Hex.encode (← IO.getRandomBytes 16)
  controller.worker.admit controller.journal controller.pool controller.slots id
    intents (selection selected) controller.planner observe

end NativeAdmission
end Hydra.Web.Jobsets
