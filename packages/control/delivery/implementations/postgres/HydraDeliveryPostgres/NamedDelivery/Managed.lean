module

public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNix.NamedRetention
public import HydraElasticityPostgres.Managed
public import HydraNixExecution.NixExecutionBoundary.Retained
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraDeliveryFiles.NamedDelivery.Files
import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliveryFiles.NamedDelivery.Issuance
import HydraStore.NamedReceipt

/-! Issue one scheduled delivery on the assigned warm worker. The worker
boundary, source registry, destination policy and protected PostgreSQL
histories are independent deployment inputs. No public order, path or
caller-supplied worker receipt can substitute for these observations. -/

namespace Hydra.Controller.NamedDelivery.Postgres.Managed

open Lean Hydra.Agent Hydra.Completion Hydra.Store

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres

local notation "Proposal" => ResourceReservedPostgres.Decision.Call

/-- Recover the original supervisor instance for the retired occurrence.
A successful assignment alone supplies no evidence of quiescence. -/
public def retired (pool : WarmPool.Postgres.Managed.Pool) (h : Control.DispatchHandle) :
    IO (WorkerInstance × Recovery.Quiescence) := do
  unless (← pool.journal.read h.key h.dispatch) == .retiredClaimed do
    throw (IO.userError "managed launch has not retired")
  let some journal := pool.journal.managed | throw (IO.userError "missing managed journal")
  let some claim ← journal.read h.key h.dispatch | throw (IO.userError "missing original claim")
  let some evidence := claim.quiescence | throw (IO.userError "missing original drain evidence")
  let some actor ← pool.readInstance h.key h.dispatch claim.identity
    | throw (IO.userError "missing assigned worker instance")
  return (actor, ⟨claim.identity, evidence⟩)

/-- The single scheduled occurrence and receipt, together with the
original executor that drained this dispatch. -/
public structure Original where
  private mk ::
  /-- Complete enrolled report and placement. -/
  item : RealizationHandoff.SelectedIntent
  /-- Winning charged comparison. -/
  proposal : Proposal
  /-- Winning assignment number (0 initially, or successor after unused retirement). -/
  assignment : Authorized.Assignment
  /-- Checked receipt indexed by the exact winning dispatch. -/
  receipt : NativeResult.Receipt (ManagedObservation.dispatch proposal assignment) .named
  /-- Worker assigned to that exact managed occurrence. -/
  actor : WorkerInstance
  /-- Quiescence recorded on retirement. -/
  quiet : Recovery.Quiescence

/-- Authenticate the selection and actual winning assignment before reading any
local execution state. Open the pool on the same guarded fleet as the reader. -/
public def original (reader : ScheduledObservation.Reader) (trigger : Scheduled.Trigger)
    (pool : WarmPool.Postgres.Managed.Pool) : IO Original := do
  let some (_, some (item, call)) ← Successor.Observation.inspect reader trigger
    | throw (IO.userError "missing scheduled managed realization")
  let c := reader.destination.config
  let view ← ResourceReservedPostgres.Decision.read reader.results.ledger c.pin c.pool c.limits call .managedWarm
  let some winner := view.winner | throw (IO.userError "missing scheduled managed winner")
  let proposal := winner.row.call
  let assignment := winner.row.assignment
  let some receipt ← ManagedObservation.readResult (fun h b => NativeResult.read h b .named)
      reader.results item proposal assignment
    | throw (IO.userError "missing successful managed terminal receipt")
  let (actor, quiet) ← retired pool (ManagedObservation.dispatch proposal assignment)
  return ⟨item, proposal, assignment, receipt, actor, quiet⟩

private def exportOriginal (o : Original) (q : Publication.Query) (offer : Issue.Offer)
    (domain : String) (verify : IO Unit) (registration : Json)
    (resolve : String → IO ExecutionAuthority.NixSelection)
    (directory : System.FilePath) (worker : Retention.Registry) (destination : Issue.Target)
    (file : System.FilePath) : IO Unit := do
  let target : NamedRetention.Target :=
    ⟨⟨domain, q.citation.history, q.citation.scope⟩, o.proposal, o.assignment⟩
  let recover := NixExecutionBoundary.readProtected directory (domain, q.citation.history) resolve
  let retained ← NamedRetention.retainOriginal target o.quiet recover verify worker directory
    o.receipt.result.artifact
  let first ← IO.ofExcept (NamedReceipt.encode retained)
  let some source := String.fromUTF8? retained.handle.reference | throw (IO.userError "invalid source reference")
  let c := q.citation
  let request : Issuance.Request :=
    ⟨destination.receiver, destination.directory, source, c.history, c.scope, q.selection⟩
  let binding := System.FilePath.mk (file.toString ++ ".issuance")
  let replay ← Command.regular binding
  -- A managed issuance always includes both protected associations. A
  -- legacy export can never establish either of them for this command.
  if replay then
    let prior : Issuance.Stored ← Command.readExact binding
    let some winner := prior.winner? | throw (IO.userError "missing managed issuance winner")
    let order ← IO.ofExcept (Issue.assemble c.job c.output c winner destination source prior.order.receipt)
    unless prior.registration? == some registration && Publication.handle winner == q.winner &&
        order == prior.order && Publication.Managed.permits o.receipt.result.artifact order do
      throw (IO.userError "changed managed issuance event")
  Issuance.run file (if replay then none else some (request, first)) fun expected _ => do
    unless expected == request do throw (IO.userError "changed managed issuance request")
    return {
      selection := pure (c, q.evidence, registration)
      worker := fun key => do
        unless key == o.proposal.key do throw (IO.userError "changed managed issuance key")
        let .retained live ← worker.observeReference retained.handle.reference "managed-issue"
          | throw (IO.userError "missing active worker retention")
        unless live.observation.roots == #[o.receipt.result.artifact] do
          throw (IO.userError "changed managed source")
        return ⟨c.history, c.scope, key.request, key.generation, q.winner.dispatch.assignment, offer,
          c.derivation, c.output, o.receipt.result.path, ← IO.ofExcept (NamedReceipt.encode live)⟩ }

/-- Authenticate the configured policy and look up the single-lane trigger
and registration for `(project, jobset, token, placement)`. -/
public def observeSingleTrigger (reader : ScheduledObservation.Reader)
    (project jobset token : String) (placement : EvaluationEnrollment.Placement) :
    IO (Scheduled.Trigger × Json) := do
  reader.verifyPolicy
  let scope := (toJson (project, jobset)).compress
  let e := reader.evaluator
  let (run, registration) ← Scheduled.lookupPlacement
    ⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩ scope token.toUTF8 placement
  return (⟨scope, token.toUTF8, run⟩, registration)

/-- Reopen a protected trigger, transfer provisional protection to its
worker retention registry and export the scheduled delivery. Replays
preserve the issuer's first report and check active protection again.
The caller must provision the pool and original local boundary together. -/
public def issue (reader : ScheduledObservation.Reader) (pool : WarmPool.Postgres.Managed.Pool)
    (assigned : WorkerInstance) (resolve : String → IO ExecutionAuthority.NixSelection)
    (directory : System.FilePath) (worker : Retention.Registry) (destination : Issue.Target)
    (project jobset token : String) (placement : EvaluationEnrollment.Placement)
    (file : System.FilePath) : IO Unit := do
  let (trigger, registration) ← observeSingleTrigger reader project jobset token placement
  let o ← original reader trigger pool
  unless o.actor == assigned do throw (IO.userError "different assigned worker instance")
  let q ← IO.ofExcept (Publication.Managed.query reader.evaluator.config.origin.evaluation project jobset token
    destination.receiver reader.route registration o.item o.receipt)
  let some pin := pool.store.lineage | throw (IO.userError "missing managed history")
  unless pin.identity == reader.destination.config.pin.identity do throw (IO.userError "wrong managed history")
  let #[offer] := q.citation.offers | throw (IO.userError "expected one managed offer")
  exportOriginal o q offer pin.domain pin.verify registration resolve directory worker destination file

end Hydra.Controller.NamedDelivery.Postgres.Managed
