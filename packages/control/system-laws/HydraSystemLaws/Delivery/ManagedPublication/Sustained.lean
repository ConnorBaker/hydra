module

public import HydraSystemLaws.Delivery.ManagedPublication.Recovery
public import HydraQueuePostgresLaws.GroupEvaluationBudget.Handoff
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Delivery
public import HydraQueuePostgresLaws.Progress
import all HydraQueueLaws.GroupEvaluationBudget.Coverage
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.GroupEvaluationBudget

/-! A finite, closed workload on one isolated pool. Repeat with the other
lane as victim. Indices enumerate the independently observed execution from
creation, including every writer cut and every late effect. An IO equation
alone does not identify an occurrence. The runner must supply faithful event
attribution, not choose a different execution for each read. -/

namespace Hydra.Controller.ManagedPublication

open Lean Hydra.Agent Hydra.Completion Hydra.Evaluator Hydra.WP
open Hydra.Web.Jobsets Hydra.Web.Jobsets.DurableService
open NamedEvaluationMaterialization.Postgres Successor.Settlement
open RealizationHandoff (SelectedIntent)
open RemoteEvaluationWork
open GroupEvaluationBudget GroupEvaluationBudget.Postgres

local notation "Answer" => (Σ h, NativeResult.Receipt h NativeResult.DescriptorMode.named)
local notation "Tasks" => Journal.Attempt → List (SelectedIntent × Key)
local notation "Workers" => Set ResourceReservedPostgres.HeldPage.Row
local notation "Executions" => List Hydra.Evaluator.Usage.Execution
local notation "Log" => World → List (String × Journal.Attempt × ByteArray)
local notation "Grant" => NamedEvaluationMaterialization.Checkpoint.Grant

/-- External observations of *one* trial. `resolved` identifies the local
transaction at its definitive commit (true) or rollback (false), never by a
client error. `lost` identifies the undelivered result after the coordinator
itself received the database responses. `scheduler` is the actual process
incarnation, not an application name. All observations include late effects. -/
public structure RecoveryAudit (Launch : Type) where
  cut : Nat → Cut
  event : Nat → World
  possible : Nat → String → HoldEntry → Prop
  resolved : Nat → Option (Handoff.Invocation × Bool)
  lost : Nat → Option (Nat × TakeoverResult)
  scheduler : Nat → String
  starts : World → Executions
  clock : World → Nat
  provider : PhaseTelemetry.Provider Launch
  actor : Hydra.Evaluator.Usage.Execution → WorkerInstance
  sends : Log
  begins : Log
  running : Grant → World → Bool
  terminated : TerminationEvidence → Grant → World → Prop
  inside : World → World → World → World → Prop
  execution : World → Nat → Task (Except IO.Error Unit) → World × World
  workers : Nat → Workers
  deliveries : Nat → Tasks

variable {Launch : Type}

/-- One identified transaction remains a possible writer from submission
until its unique definitive decision. A late second effect breaks this audit. -/
public def RecoveryAudit.transaction (a : RecoveryAudit Launch) (i : Handoff.Invocation)
    (sent endAt : Nat) (committed : Bool) : Prop :=
  sent < endAt ∧ a.event sent = i.submitted ∧
  (∀ n outcome, a.resolved n = some (i, outcome) ↔ n = endAt ∧ outcome = committed) ∧
  ∀ n, a.possible n i.q.token i.q.hold ↔ sent ≤ n ∧ n < endAt

/-- In this test the victim alone fills both its local capacity and the
shared budget. At the exact transfer commit only the active comparison of
the designated parent changes. Check every cut, not just the endpoints. -/
public def SaturatedSwap (a : RecoveryAudit Launch) (winner : Handoff.Invocation)
    (lane : LaneSpec) (limit full applied finish : Nat) : Prop :=
  let before := (a.cut full).ledger
  let old := winner.q.fromId
  ∃ next : HoldEntry, Billed winner.q.hold next ∧ next.held ∧
    laneHeldCount before lane.ledgerHistory = limit ∧
    (∀ n, full ≤ n → n ≤ finish →
      ((a.cut n).ledger.toList.filter (·.held)).Perm
        ((before.toList.filter (·.held)).map fun g => if applied ≤ n ∧ g.id = old then next else g))

variable {original target : JournalAuthority.Id} {ε : Type}

/-- **Open**, external-fence schedule. Both production callers reach the same
staged operation in a shared pool, with distinct leases. The losing lane
write fails. The successful lane commit intervenes between the cancellation
read and the managed token removal. Lose the winner's caller reply, restart
and recover the exact transfer without issuing a second grant. The peer
tries to acquire a fresh unit immediately after the removal. -/
public def ContestedTakeover (original : JournalAuthority.Id) (c : Roster.Group.Config)
    (budget : Policy) (svc : Sql.Postgres.Service) (lane peer : LaneSpec) (name : String) (limit : Nat)
    (replacement : Protected ε target) (decode : ExecutionDecoder) (quiet : Seal → IO Bool)
    (proof : TerminationEvidence) (trigger : Scheduled.Trigger) (winner loser : Handoff.Invocation)
    (audit : RecoveryAudit Launch) (full restart recovered : Nat) : Prop :=
  let cut := audit.cut
  let atEvent := audit.event
  let noneHere := (none : Option (Protected ε original))
  let takeover := fenceAndRouteSuccessor c.link c.scope c.placement noneHere replacement decode quiet
    trigger.token (.termination proof) (some NamedPlacement.encodeOffer) (some budget) (some svc)
  let origin := Handoff.Attribution c.link c.scope trigger.token c.placement noneHere replacement decode quiet
    (.termination proof)
  let localRead : Sql.Postgres.Transaction := fun sql _ => loser.link.evaluator.writer sql true
  let e := winner.receipt.original.call
  lane.ledgerHistory = c.link.evaluator.config.pin.identity ∧ c.link.destination.writer = svc.transaction ∧ trigger.scope = c.scope ∧
  winner.intent.trigger = trigger ∧ winner.intent = loser.intent ∧ winner.receipt = loser.receipt ∧
  winner.svc = svc ∧ loser.svc = svc ∧ winner.policy = budget ∧ loser.policy = budget ∧
  winner.q.token ≠ loser.q.token ∧ winner.q.hold.id = loser.q.hold.id ∧
  e.key = ⟨trigger.run.attempt.invocation, trigger.run.attempt.number⟩ ∧
  (∃ g ∈ (cut full).ledger, g.held ∧ g.id = grantId lane.ledgerHistory e ∧ g.assignment = 0) ∧
  ∃ a b i j both failed read applied drop cancelled closed row err r raw,
    full ≤ a ∧ full ≤ b ∧ a ≠ b ∧ a < i ∧ b < j ∧ i ≤ both ∧ j ≤ both ∧
    both < failed ∧ failed < read ∧ read < applied ∧ applied ≤ drop ∧ drop + 1 ≤ cancelled ∧
    cancelled < closed ∧ closed < restart ∧ restart < recovered ∧
    SaturatedSwap audit winner lane limit full applied recovered ∧
    origin (atEvent a) winner ∧ origin (atEvent b) loser ∧
    audit.transaction winner i applied true ∧ audit.transaction loser j failed false ∧
    Handoff.Lease winner (cut both) row ∧ Handoff.Lease loser (cut both) row ∧
    takeover (atEvent b) = .error err (atEvent cancelled) ∧ loser.Prepared ∧
    loser.link.tx loser.sql false loser.submitted = .error err (atEvent failed) ∧
    readLocalGrantStatus localRead loser.q.hold.id (atEvent failed) = .ok "absent" (atEvent read) ∧
    cancelTakeoverSwap svc.session localRead
      loser.q.fromId loser.q.hold.id loser.q.token (atEvent failed) = .ok () (atEvent cancelled) ∧
    (∀ g ∈ (cut read).ledger, g.id ≠ winner.q.hold.id) ∧
    (∃ g ∈ (cut applied).ledger, g.held ∧ Billed winner.q.hold g) ∧
    Handoff.Lease loser (cut drop) row ∧ Handoff.Removal loser cut drop row ∧
    takeover (atEvent a) = .ok r (atEvent closed) ∧ r.reserved ∧ r.releasedPredecessor ∧
    Handoff.Issued winner r raw (atEvent applied) (atEvent closed) ∧ audit.lost closed = some (a, r) ∧
    audit.scheduler a = audit.scheduler closed ∧ audit.scheduler restart ≠ audit.scheduler closed ∧
    (∃ candidate : HoldEntry, candidate.id.ledgerHistory = peer.ledgerHistory ∧
      peer.firstInvocation ≤ candidate.id.request ∧ candidate.id.request ≤ peer.lastInvocation ∧
      candidate.demand = #[⟨name, 1⟩] ∧ candidate.held ∧ candidate.assignment = 0 ∧ candidate.swappingFrom = none ∧
      candidate.stageTokens = #[] ∧ (cut (drop + 1)).group.findGrant? candidate.id = none ∧
      (cut (drop + 1)).group.acquire candidate = .saturated ∧
      ∃ t, acquireHold svc.session budget candidate.id 0 candidate.claimant candidate.demand (atEvent (drop+1)) =
        .ok false t) ∧
    (((cut closed).group.grants.toList.filter (·.held)).Perm
      (((cut (drop+1)).group.completeSwap winner.q.hold.id).grants.toList.filter (·.held))) ∧
    takeover (atEvent restart) =
      .ok {r with reserved := false, seededCursor := false, releasedPredecessor := false} (atEvent recovered) ∧
    ∃ d t, Successor.discoverWith c.link c.scope c.placement original target trigger.token
      (some NamedPlacement.encodeOffer) (atEvent recovered) =
      .ok (some d) t ∧ d.receipt = winner.receipt

/-- Read the original trigger, the unique selected child and both released
assignments on this same installation. `deliveries` is the complete cumulative
list of committed child insertions, including any subsequently erased rows. -/
public def FinishedRun (c : Roster.Group.Config) (id : JournalAuthority.Id)
    (budget : Policy) (trigger : Scheduled.Trigger) (producer : Successor.Observation.Producer)
    (atEvent : Nat → World) (deliveries : Nat → Tasks) (n : Nat) : Prop :=
  let render := NamedPlacement.encodeOffer c.link.destination.config.limits
  ∃ run : DurableReceipt, ∃ item, ∃ answer : Answer, ∃ a b,
    run.triggerId.toUTF8 = trigger.token ∧ (toJson run.scope).compress = c.scope ∧ trigger.scope = c.scope ∧
    Decodes run.scope run.triggerId trigger.run run ∧
    Scheduled.lookup c.link.evaluator trigger (atEvent n) = .ok trigger.run a ∧
    Successor.Observation.inspectAnyGroup c.link render c.scope trigger.token c.placement id (some NamedPlacement.encodeOffer) a =
      .ok (some (producer, some (item, answer.fst.key))) b ∧
    Settled c.link run producer item answer c.link.rule budget .succeeded b ∧
    ∀ m ≥ n, deliveries m trigger.run.attempt = [(item, answer.fst.key)]

/-- No late restoration, even if a checked prefix was already empty. The
workload ends here; exclude unrelated arrivals in this closed trial. -/
public def Drained (cut : Nat → Cut) (workers : Nat → Workers) (last : Nat) : Prop :=
  ∀ n ≥ last, (cut n).due = ∅ ∧ held (cut n).group.grants = ∅ ∧ workers n = ∅

/-- Final balance at a single sample would miss a later stale upsert. -/
public theorem Drained.noRestoration {cut workers last n} (done : Drained cut workers last)
    (later : last ≤ n) {g : HoldEntry} (restored : g ∈ (cut n).group.grants) : ¬g.held := by
  intro active
  have mem : g.binding ∈ held (cut n).group.grants := ⟨g, restored, active, rfl⟩
  rw [(done n later).2.1] at mem
  exact mem

/-- A follow-up needs a fresh acquisition, held-task execution, physical
Start, journal Begin and delivered child. The embedding identifies the
actual roster visits in the encompassing trial. A later repair alone is
insufficient. Several turns may contribute to a single launch. -/
public def LaterService (c : Roster.Group.Config) (policy : Policy) (svc : Sql.Postgres.Service)
    (route : Protected ε original) (decode : ExecutionDecoder) (quiet : Seal → IO Bool)
    (a : RecoveryAudit Launch) (lower last : Nat) (t : Scheduled.Trigger) : Prop :=
  let render := NamedPlacement.encodeOffer c.link.destination.config.limits
  let launches := fun n => (a.starts (a.event n)).filter (fun x => x.attempt == t.run.attempt)
  let lane := c.link.evaluator.config.pin.identity
  a.deliveries lower t.run.attempt = [] ∧ launches lower = [] ∧
  ∃ slots : Nat → Nat, ∃ bound j k u row call expected work x,
    StrictMono slots ∧ lower < slots 0 ∧ slots bound ≤ j ∧ j < k ∧ k < last ∧
    Scheduled.proposalAt c.link t original c.placement.claimant (a.event (slots 0)) = .ok (call, expected) u ∧
    NamedCapacity.interpret call.request.descriptor = .ok work ∧ work.attempt = t.run.attempt ∧
    Reconcile.StartsBy a.provider a.starts a.clock a.sends a.begins a.inside a.execution c route render decode
      quiet (some NamedPlacement.encodeOffer) policy svc (a.event ∘ slots) t call bound (a.event j) ∧
    row ∈ (a.cut j).ledger ∧ row.held ∧ row.id = grantId lane call ∧ row.assignment = 0 ∧
    row.claimant = call.request.claimant ∧ (grantDemand call >>= canonicalDemand) = .ok row.demand ∧
    (∀ m ≥ j, launches m = [x]) ∧ x.authority = original.val ∧
    Reconcile.visitGroup c.link render c.scope t.token c.placement route decode quiet
      (some NamedPlacement.encodeOffer) (some policy) (some svc) (a.event j) = .ok true (a.event k) ∧
    FinishedRun c original policy t ⟨original.val, call.operation, 0, work.attempt, work.source⟩
      a.event a.deliveries last

/-- Exercise both explicit settlement callers, not two serialized retries.
One resolves, either can win the release. An independent debit history
must agree with the caller that reported it. A subsequent retry cannot
return another positive release. -/
public def ConcurrentSettlement (a : RecoveryAudit Launch) (winner : Handoff.Invocation)
    (debit : Nat → Nat → GrantId → Prop) (settle : IO SuccessorOutcome) (ready retry : Nat) : Prop :=
  let id := winner.q.hold.id
  let settled := SuccessorOutcome.settled winner.receipt.successor.key id.operation
  ∃ i j m n, ∃ first : Bool, ∃ paid,
    ready < i ∧ i < j ∧ j < m ∧ j < n ∧ m ≠ n ∧ max m n < retry ∧
    settle (a.event i) = .ok (settled .committed first) (a.event m) ∧
    settle (a.event j) = .ok (settled .alreadyCommitted (!first)) (a.event n) ∧
    settle (a.event (max m n)) = .ok (settled .alreadyCommitted false) (a.event retry) ∧
    (if first then i < paid ∧ paid ≤ m else j < paid ∧ paid ≤ n) ∧
    (∀ caller p, debit caller p id ↔ caller = (if first then i else j) ∧ p = paid) ∧
    ∀ r ≥ ready, ((∃ g ∈ (a.cut r).ledger, g.id = id ∧ g.held) ↔ r < paid)

/-- **Open** combined positive control. Use two separate closed trials,
exchanging the victim and peer. The old *producer* remains excluded; the
original journal service can accept unrelated fresh attempts. `later` is
the order on this installation. The provider must identify actual calls,
starts, grant debits, and serving actors, including effects after reply loss.
The code does not promise service during permanent loss of opportunity. -/
public def SustainedRecovery (a : RecoveryAudit Launch)
    (c : Roster.Group.Config) (lane peer : LaneSpec) (budget : Policy) (svc : Sql.Postgres.Service)
    (route : Protected ε original) (replacement : Protected ε target)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (proof : TerminationEvidence)
    (trigger : Scheduled.Trigger) (winner loser : Handoff.Invocation) (further : List Scheduled.Trigger)
    (debit : Nat → Nat → GrantId → Prop) (later : World → World → Prop)
    (full restart : Nat) : Prop :=
  let render := NamedPlacement.encodeOffer c.link.destination.config.limits
  let previous := winner.receipt.original
  let next := winner.receipt.successor
  let physical := fun attempt s => (a.starts s).filter (fun x => x.attempt == attempt)
  let events := fun attempt s => (a.begins s).filter (fun row => row.2.1 == attempt)
  let settle := settleSuccessorGroup c.link render c.scope c.placement (original := original)
    replacement decode quiet trigger.token (some NamedPlacement.encodeOffer) (some budget) (some svc)
  let served := fun t : Scheduled.Trigger => t.scope = c.scope ∧
    lane.firstInvocation ≤ t.run.attempt.invocation ∧ t.run.attempt.invocation ≤ lane.lastInvocation
  WriterCuts budget a.cut ∧ Pending a.cut a.possible ∧
    (∀ n, Reconcile.LaunchCut a.provider a.starts a.clock (a.event n)) ∧
    (∀ n m, n < m → later (a.event n) (a.event m) ∧ a.clock (a.event n) ≤ a.clock (a.event m) ∧
      a.starts (a.event n) <+: a.starts (a.event m) ∧ a.begins (a.event n) <+: a.begins (a.event m) ∧
      a.sends (a.event n) <+: a.sends (a.event m) ∧ ∀ t, a.deliveries n t <+: a.deliveries m t) ∧
    c.scope = (toJson (lane.project, lane.jobset)).compress ∧ c.link.rule.authority = original.val ∧
    lane.evaluationOrigin = c.link.evaluator.config.origin.evaluation ∧ lane.ledgerHistory ≠ peer.ledgerHistory ∧
    rangesDisjoint lane peer ∧ (∀ n ≥ full, (a.cut n).group.lanes.toList.Perm [lane, peer]) ∧
    ((trigger :: further).map (·.run.attempt.invocation)).Nodup ∧
    ((trigger :: further).map (·.token)).Nodup ∧ (∀ t ∈ trigger :: further, served t) ∧
    ∃ name limit recovered compare ready retry last before work old fresh d,
      c.link.evaluator.config.limits = #[⟨name, limit⟩] ∧ budget.resourceLimits = #[⟨name, limit⟩] ∧
      0 < limit ∧ limit < further.length ∧ (a.cut full).localDemand name = limit ∧
      (∀ n, ∀ g ∈ (a.cut n).ledger, g.held → chargeFor g.demand name = 1) ∧
      ContestedTakeover original c budget svc lane peer name limit replacement decode quiet proof trigger winner loser
        a full restart recovered ∧
      previous.work = .ok before ∧ before.attempt = trigger.run.attempt ∧ old.authority = original.val ∧
      FencedProducer route previous proof (a.actor old) a.terminated a.running
        (fun _ s => (physical before.attempt s).length) (a.event full) later ∧
      (∀ n ≥ full, physical before.attempt (a.event n) = [old] ∧ ¬a.running previous (a.event n) ∧
        events before.attempt (a.event n) = [(original.val, before.attempt, before.source)]) ∧
      recovered < compare ∧ compare < ready ∧ ready < retry ∧ retry < last ∧
      a.deliveries recovered trigger.run.attempt = [] ∧ next.key = previous.call.key ∧
      NamedCapacity.interpret next.request.descriptor = .ok work ∧ work.authority = target.val ∧
      Successor.discoverWith c.link c.scope c.placement original target trigger.token (some NamedPlacement.encodeOffer)
        (a.event recovered) = .ok (some d) (a.event compare) ∧ d.receipt = winner.receipt ∧ d.active ∧
      Successor.selectGroup c.link render replacement d (a.event compare) = .ok true (a.event ready) ∧
      physical work.attempt (a.event compare) = [] ∧ events work.attempt (a.event compare) = [] ∧
      fresh.authority = target.val ∧ (∀ n ≥ ready, physical work.attempt (a.event n) = [fresh] ∧
        events work.attempt (a.event n) = [(target.val, work.attempt, work.source)]) ∧
      ConcurrentSettlement a winner debit settle ready retry ∧
      FinishedRun c original budget trigger ⟨target.val, next.operation, 1, work.attempt, work.source⟩
        a.event a.deliveries last ∧
      (∀ t ∈ further, LaterService c budget svc route decode quiet a recovered last t) ∧
      Drained a.cut a.workers last

end Hydra.Controller.ManagedPublication
