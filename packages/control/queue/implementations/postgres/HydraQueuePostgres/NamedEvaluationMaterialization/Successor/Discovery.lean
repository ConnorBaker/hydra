module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraCompletionApi.AuthorizedCompletion

/-! Rediscover the immutable transfer using the original trigger stream.
No operator request file or evaluator endpoint participates in this read.
The recovered attempt is a historical identity, never a dispatch permit. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork

open ManagedWarm (Transfer)

/-- The recorded transfer and a later observation of its own comparison. -/
public structure Discovery where
  /-- Original registration and operator-authorized replacement identities. -/
  intent : Intent
  /-- Exact assignment-zero call, retained reports and replacement call. -/
  receipt : Receipt
  /-- Producer decoded from the recorded conditional grant. -/
  producer : Descriptor
  /-- Current authority and physical charge at the decision read. -/
  decision : ResourceReservedPostgres.Decision.View

/-- Reconstruct an explicit visit request without retaining the submitter's file. -/
public def Discovery.request (d : Discovery) : Request :=
  let call := d.receipt.original.call
  ⟨d.intent.trigger.token, call.key.request, call.key.generation, call.operation,
    d.intent.frontier, d.intent.attempt, d.intent.operation, d.intent.token⟩

/-- A live observation still requires all dispatch and registration checks at use. -/
public def Discovery.active (d : Discovery) : Bool :=
  d.decision.entry == .pending (some 1) && d.decision.charged == some true

-- Anchor the query even before the first grant. An assignment-one grant
-- without a transfer, or a transfer with a missing dependency, is an error.

private def hint (l : Transfer grouped) (call : GrantCall) : IO (Option (Nat × UInt64 × String)) :=
  OptionT.run do
    let response ← OptionT.lift <| l.tx s!"SELECT CASE
        WHEN s.request_id IS NULL AND g.request_id IS NULL
          AND (r.winning_operation IS NULL OR r.winning_operation = {call.operation}) THEN 'ordinary'
        WHEN s.predecessor = {call.operation} AND s.successor = g.operation AND c.frontier BETWEEN 1 AND 256
          THEN concat(c.frontier, ':', s.successor, ':', encode(g.descriptor, 'hex'))
        ELSE 'incomplete' END
      FROM (VALUES ({call.key.request}::numeric, {call.key.generation}::numeric)) AS k(request_id,generation)
      LEFT JOIN hydra_resource_reserved.report_successors s USING (request_id,generation)
      LEFT JOIN hydra_resource_reserved.recoverable_requests r USING (request_id,generation)
      LEFT JOIN hydra_resource_reserved.recoverable_grants g
        ON (g.request_id,g.generation,g.assignment) = (k.request_id,k.generation,1)
      LEFT JOIN hydra_resource_reserved.report_cursor c
        ON (c.request_id,c.generation,c.operation) = (k.request_id,k.generation,s.predecessor)" true
    guard (response != "ordinary")
    let [size, op, encoded] := response.splitOn ":" | OptionT.lift <| throw (IO.userError "incomplete managed successor history")
    let some frontier := size.toNat? | OptionT.lift <| throw (IO.userError "invalid successor frontier")
    let some text := Hydra.Sql.decodeBlob encoded >>= String.fromUTF8?
      | OptionT.lift <| throw (IO.userError "invalid successor descriptor")
    return (frontier, ← OptionT.lift (Hydra.Sql.decodeUInt64 op), text)

/-- Look up this registered parent only. Recompute the exact proposal and
transfer bytes from the protected histories. A child may already exist,
so this read can also identify an interrupted delivery after cancellation. -/
public def discover (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original target : JournalAuthority.Id) (token : ByteArray) : IO (Option Discovery) :=
  OptionT.run do
    let trigger ← OptionT.lift (checkedTrigger l scope token placement)
    let (call, _) ← OptionT.lift (Scheduled.proposalAt l trigger original placement.claimant)
    let (frontier, operation, descriptor) ← OptionT.mk (hint l call)
    let work ← OptionT.lift (IO.ofExcept (NamedCapacity.interpret descriptor))
    let i : Intent := ⟨trigger, original, frontier, work.attempt.number, operation, work.operation⟩
    let g ← OptionT.lift (Reconcile.originalGrant l trigger original placement.claimant)
    let (producer, next) ← OptionT.lift (IO.ofExcept (candidate i g target))
    unless g.call = call ∧ producer = work ∧ next.request.descriptor = descriptor do
      OptionT.lift (throw (IO.userError "crossed successor grant"))
    let receipt := Receipt.mk g (← OptionT.lift (frozenPage l i g)) next
    unless ← OptionT.lift (recorded l i receipt) do
      OptionT.lift (throw (IO.userError "missing successor transfer"))
    let c := l.evaluator.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits next)
    unless view.receipt = some (.recorded (.granted 1)) do
      OptionT.lift (throw (IO.userError "unconfirmed successor comparison"))
    return ⟨i, receipt, producer, view⟩

/-- Resume one authorized group transfer from its original registration alone.
Absence returns none. A historical but inactive transfer cannot authorize Start. -/
public def resumeGroup (l : ManagedWarm.GroupLink) (scope : String)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray) : IO (Option Visit) :=
  OptionT.run do
    let d ← OptionT.mk (discover l scope placement original id token)
    unless d.active do return .skipped
    OptionT.lift (visitScheduled l scope placement original route d.request)

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
