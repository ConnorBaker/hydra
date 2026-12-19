module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraQueue.NamedEvaluationMaterialization.Delivery
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueuePostgres.Enrollment
import HydraQueue.DurableQueue.EnrollmentPlacements

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile

open Hydra.Evaluator DurableQueue RemoteEvaluationWork Checkpoint

/-- Enroll and transfer only the named trigger. Admission and held visits each
advance one bounded round for the whole dedicated evaluator roster. Return
true for a confirmed transfer, independently of seal or physical release. -/
public def runOnce (l : ManagedWarm.Link) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Bool := do
  let e := l.evaluator
  ScheduledObservation.verifyTransfer l
  let registry ← Scheduled.registry e
  let some run ← registry.lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let .single enrolled ← IO.ofExcept (Lean.Json.parse text >>= EvaluationEnrollment.Schedule.decode)
    | throw (IO.userError "expected one scheduled evaluator")
  unless Lean.toJson enrolled == Lean.toJson placement do
    throw (IO.userError "changed scheduled evaluation placement")
  let trigger : Scheduled.Trigger := ⟨scope, token, run⟩
  let _ ← Scheduled.enroll l trigger route
  let .stopped ← PostgresAdmission.Identity.runOnce e.source e.writer e.config 8 "evaluation"
      (fun frame => pure frame.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted evaluator admission")
  NamedEvaluationConsumer.Postgres.runOnce e.source e.writer e.config
    #[Endpoint.bound route] decode quiescent 8
  let some grant ← Scheduled.observe l trigger route | return false
  return (← ManagedWarm.deliverIfReady l render grant route).isSome

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

open RealizationHandoff (SelectedIntent)

open Hydra.Completion

/-- Reconstruct only assignment zero. A newer winner is compatible
with this receipt but confers no authority to consume further reports. -/
public def originalGrant (l : ManagedWarm.Transfer grouped) (trigger : Scheduled.Trigger)
    (id : JournalAuthority.Id) (claimant : UInt64) : IO Grant := do
  let (call, original) ← Scheduled.proposalAt l trigger id claimant
  let e := l.evaluator
  let c := e.config
  let view ← ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits call
  unless view.receipt = some (.recorded (.granted 0)) ∧
      (← PostgresAdmission.Identity.checkedEnrollment e.source e.writer c call) = some original do
    throw (IO.userError "missing original evaluator grant or enrollment")
  return ⟨call, 0, id.val⟩

private def restoreWith (l : ManagedWarm.Transfer grouped) (render : Render) (g : Grant)
    (validate : SelectedIntent → IO α) : IO (SelectedIntent × Key × α) :=
  Delivery.Repair.repairM {
    stage := do
      let work ← IO.ofExcept g.work
      let pending ← pendingSelection l.tx l.policy g
      let page ← match pending with
        | some (r, _) => pure r.page
        | none => do
          let sql ← IO.ofExcept (latestStatement l.policy g)
          let snapshot ← IO.ofExcept (parse (← l.tx sql true))
          IO.ofExcept (ManagedWarm.lastPage work snapshot)
      let item ← IO.ofExcept (ManagedWarm.classify l render g page)
      let offer ← validate item
      let before ← ManagedWarm.appendFrom l g item page
      let existing ← match (← ManagedWarm.inventory l work).toList with
        | [] => pure none
        | [(saved, key)] => do
          unless saved = item && firstRealization ≤ key.request && key.request ≤ lastRealization &&
              key.generation == 0 do throw (IO.userError "changed selection registration")
          pure (some key)
        | _ => throw (IO.userError "ambiguous selection registration")
      let status : Delivery.Repair.Status (Range × ByteArray) Unit := match pending with
        | some p => .pending p
        | none => .completed ()
      return ((page, item, offer, before, existing), status)
    confirm := fun (page, item, _, before, existing) (r, citation) => do
      unless before = some r.before ∧ citation = item.evidence do
        throw (IO.userError "changed selection or predecessor")
      checkPending l.tx l.policy g r item.evidence
      let key ← Early.confirm l.destination.source l.destination.config item
      unless existing.all (· == key) do throw (IO.userError "changed managed child key")
      finish l.tx l.policy g (some r.before) page item.evidence
      return key
    reuse := fun (_, _, _, before, existing) _ => do
      let some key := existing | throw (IO.userError "missing registered child")
      unless before.isNone do throw (IO.userError "missing completed checkpoint")
      return key
    deliver := fun (page, item, offer, _, _) key _ => do
      unless (← readback l.tx l.policy g ⟨⟨page.start, none⟩, page⟩).isSome do
        throw (IO.userError "missing recovered report")
      return (item, key, offer)
    complete := fun _ _ => pure ()
  }

private def restore (l : ManagedWarm.Link) (render : Render) (g : Grant) : IO Unit := do
  let d := l.destination
  let (item, key, offer) ← restoreWith l render g (Early.validateOffer d.config l.rule)
  let child := ManagedWarm.proposal key offer
  PostgresAdmission.Identity.retainUsing .managedWarm d.source d.writer d.config child
    (ManagedWarm.expected item offer)

private def checkedTrigger (l : ManagedWarm.Link) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) : IO Scheduled.Trigger := do
  l.verify
  ScheduledObservation.verifyTransfer l
  let registry ← Scheduled.registry l.evaluator
  let some run ← registry.lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let .single enrolled ← IO.ofExcept (Lean.Json.parse text >>= EvaluationEnrollment.Schedule.decode)
    | throw (IO.userError "expected one scheduled evaluator")
  unless Lean.toJson enrolled == Lean.toJson placement do
    throw (IO.userError "changed scheduled evaluation placement")
  return ⟨scope, token, run⟩

/-- Recover one previously accepted transfer. No producer endpoint, launch
permission, new evaluation admission or observation of a fresh row is needed. -/
public def recoverSelection (l : ManagedWarm.Link) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) :
    IO Unit := do
  let trigger ← checkedTrigger l scope token placement
  let grant ← originalGrant l trigger id placement.claimant
  restore l render grant

/-- A superseded trigger can only replay its accepted selection. A
current trigger with an enrolled child still needs ordinary held visits
for settlement. Missing or uncertain history never counts as an empty
selection unless the corresponding read confirms absence. -/
public def needsRecovery (l : ManagedWarm.Link) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) :
    IO Bool := do
  let trigger ← checkedTrigger l scope token placement
  let (call, _) ← Scheduled.proposalAt l trigger id placement.claimant
  let c := l.evaluator.config
  let view ← ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits call
  if view.winner.isNone && view.receipt.isNone then return false
  unless view.receipt = some (.recorded (.granted 0)) do
    throw (IO.userError "unconfirmed scheduled evaluator comparison")
  if view.winner.map (·.row.call) ≠ some call then return true
  let g : Grant := ⟨call, 0, id.val⟩
  let (pending, snapshot) ← selectionStatus l.tx l.policy g
  if pending then return true
  let work ← IO.ofExcept g.work
  let start ← IO.ofExcept (ManagedWarm.resume l work snapshot)
  if start == snapshot.position.next then return false
  let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot)
  let item ← IO.ofExcept (ManagedWarm.classify l render g page)
  let offer ← Early.validateOffer l.destination.config l.rule item
  let [(saved, key)] := (← ManagedWarm.inventory l work).toList
    | throw (IO.userError "missing or ambiguous scheduled registration")
  unless saved = item do throw (IO.userError "changed scheduled registration")
  let child := ManagedWarm.proposal key offer
  let some enrolled ← PostgresAdmission.Enrollment.recover (ManagedWarm.writer l) l.target child
    | return true
  unless enrolled = ManagedWarm.expected item offer do throw (IO.userError "changed scheduled enrollment")
  return false

/-- One exact or roster visit chooses a single action. A failed recovery
is retried from durable history on a later visit. -/
public def visit (l : ManagedWarm.Link) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Bool := do
  if ← needsRecovery l render scope token placement id then
    recoverSelection l render scope token placement id
    return true
  runOnce l render scope token placement route decode quiescent

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile
