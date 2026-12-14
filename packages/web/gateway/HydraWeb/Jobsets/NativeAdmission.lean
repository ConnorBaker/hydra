import HydraAdmission.LiveAdmission
import HydraAdmission.PostgresGrantProposalJournal
import HydraFoundation.Hex
import HydraRegistryRealizationApi.RealizationRegistration
import HydraEvaluationShards.ShardAuthority.Materialize
import HydraWeb.Jobsets.Durable
import HydraWeb.Jobsets.NativeWorker

/-! Planner admission for a fixed native realization pool. Evaluation and
worker launch use separate authorities. -/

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
  if (json.getObjVal? "parent").isOk then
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
  private authority : Hydra.Completion.ReservedStore
  private worker : NativeWorker.Pool
  private pool : String
  private slots : Nat
  private planner : Planner

/-- All controllers of this pool use the same protected registration,
proposal and managed launch histories under the same fixed policy. -/
def openWith (execute : Hydra.Completion.Postgres.Transaction) (pool : String) (slots : Nat)
    (worker : NativeWorker.Pool) (planner : Planner) : IO Controller := do
  let authority ← IO.ofExcept worker.authority
  let journal ← PostgresGrantProposalJournal.openWith execute ("native-realization/" ++ pool)
  return ⟨journal, authority, worker, pool, slots, planner⟩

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

private def placements (worker : NativeWorker.Pool) (selected : Std.HashSet SelectionKey)
    (intent : SelectedIntent) : IO (Array (LiveAdmission.Placement UInt64 UInt64 String)) := do
  let ⟨attempt, name, output⟩ := intent.origin
  unless selected.contains (attempt.invocation, attempt.number, name, output) do return #[]
  let .ok evidence ← (WorkEvidence.decode intent).toBaseIO | return #[]
  unless intent.evidence == WorkEvidence.encode evidence.derivationPath evidence.outputs do return #[]
  let .ok offer := worker.offer ⟨evidence.derivationPath, evidence.outputs⟩ output | return #[]
  return #[offer]

/-- Pending submissions, like fresh calls, must match a current first-grant
offer. A prepared call can outlive this controller's configured scope. -/
def authorize (work : Array (LiveAdmission.Work UInt64 UInt64 String)) :
    AdmissionLoop.Authorize UInt64 UInt64 String := fun call submit => do
  if work.any (fun row => decide (row.kind = .realization) &&
      row.placements.any fun offer => decide (offer.firstCall row.key = call))
  then return some (← submit)
  else return none

/-- The authorization callback returns a submission result exactly when
the captured work contains this first call and the action yields that
result. This includes the same final I/O state. -/
theorem authorize_some_iff (work : Array (LiveAdmission.Work UInt64 UInt64 String))
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (submit : BaseIO (PreparedGrant.Result call)) (result : PreparedGrant.Result call)
    (s t : ST.Internal.Void IO.RealWorld) :
    authorize work call submit s = .ok (some result) t ↔
      (∃ row ∈ work, row.kind = .realization ∧
        ∃ offer ∈ row.placements, offer.firstCall row.key = call) ∧
      submit s = ⟨result, t⟩ := by
  unfold authorize
  simp only [Array.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Array.mem_iff_getElem]
  simp
  split <;> rename_i h
  · simp only [h, true_and]
    change EST.Out.ok (some (submit s).val) (submit s).state = EST.Out.ok (some result) t ↔ _
    cases submit s
    simp
  · simp only [h, false_and, iff_false]
    intro bad
    cases bad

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
report attribution. Both the registrations and the fixed profile policy
must remain valid through grant. The planner only selects fresh calls.
A previous choice can be retried after an empty receipt lookup. -/
def Controller.run (controller : Controller) (durable : DurableService) (scopes : Array Scope)
    (intents : RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt (List String) String ByteArray)
    (available : DurableReceipt → Bool := fun _ => true) : IO Unit := do
  let selected ← selections durable scopes available
  let work ← LiveAdmission.realizations intents (placements controller.worker selected)
  let id := Hydra.Hex.encode (← IO.getRandomBytes 16)
  discard <| LiveAdmission.run controller.journal controller.authority controller.pool controller.slots
    (pure ⟨id, work⟩) controller.planner (authorize work) (pure .stop) observe

end NativeAdmission
end Hydra.Web.Jobsets
