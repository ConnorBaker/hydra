module

import Init.Internal.Order.While
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Delivery.Observations
import all HydraQueuePostgresLaws.NamedEvaluationMaterialization.Delivery.Observations
import all HydraQueuePostgresLaws.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.RegistrationAdmission
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.NamedEvaluationMaterialization

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.WP Std.WP Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open ManagedWarm (GroupLink)
set_option experimental.vcgen true

local notation "Report" => Journal.ReportAt (Iets.Report × String)
local notation "Child" => SelectedIntent × Key

namespace Reconcile

/-! These are open acceptance conditions at identified cuts of the real
adapter. No successful visit, empty inventory or unchanged
post-state is assumed. The supplier must exhibit the cut on protected,
current histories. Counters are independent cumulative observations, not
inferred from receipts. Reads below do not authorize writes. -/

/-- Independent ledger read: charge of this *comparison*, not of the
current winner. It remains meaningful after a transfer. -/
public def Compared (l : GroupLink) (call : GrantCall) (assignment : Nat)
    (entry : Authorized.Entry) (held : Bool) (s t : World) : Prop :=
  let e := l.evaluator
  ∃ view, ResourceReservedPostgres.Decision.read e.readTx e.config.pin e.config.pool
    e.config.limits call .ordinary s = .ok view t ∧ view.entry = entry ∧
    view.receipt = some (.recorded (.granted assignment)) ∧ view.charged = some held

/-- Full, ordered row read, not the last row or just the cursor. Also
check for a pending selection. Supply one stable observation interval. -/
public def CheckpointAt (l : GroupLink) (g : Grant) (p : Position) (rows : Rows)
    (pending : Bool) (s t : World) : Prop :=
  ∃ sql reply snap a, statement l.policy g 0 p.next = .ok sql ∧
    l.tx sql true s = .ok reply a ∧ parse reply = .ok ⟨p, rows⟩ ∧
    selectionStatus l.tx l.policy g a = .ok (pending, snap) t ∧ snap.position = p

/-- Confirm the exact logical registration set at the original attempt,
including the empty case, and check the live reader and enrollment. -/
public def Children (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    (id : JournalAuthority.Id) (g : Grant) (child : Option Child) (s t : World) : Prop :=
  ∃ link work a b, verifiedGroup c.link s = .ok link a ∧ g.work = .ok work ∧
    ManagedWarm.inventory link work.attempt a = .ok child.toList.toArray b ∧
    ScheduledObservation.inspectGroup c.link render c.scope token c.placement id none b =
      .ok (some (g, child)) t

/-- A completed journal snapshot of the *same* producer. The marker is
independent of the checkpoint and of the ledger outcome. -/
public def Sealed (work : Descriptor) (log : Page) : Prop :=
  let r : Range := ⟨⟨0, none⟩, log⟩
  r.valid work ∧ canonical r ∧ log.terminal = some ⟨log.reports.size, .completed⟩

/-- Independent journal observations, not copies of checkpoint state.
At a fixed cut, test every possible resume offset in the full-page control,
including a marker-only poll at the end. The authority must preserve this
sealed snapshot during the actual visits. -/
public def Served {id : JournalAuthority.Id} (route : Protected ε id) (g : Grant) (log : Page) (s : World) : Prop :=
  ∃ work, g.work = .ok work ∧ work.authority = id.val ∧ Sealed work log ∧
    ∀ start, start ≤ log.reports.size → ∃ b,
      Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source start none 128 s =
        .ok (.ok {log with start, reports := log.reports.extract start (start + 128)}) b

/-- Full seal **and** first binding (or no match), no pending ticket,
terminal success and no evaluator charge. This never asserts worker release. -/
public def Delivered (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    (id : JournalAuthority.Id) (g : Grant) (log : Page) (child : Option Child) (s t : World) : Prop :=
  let r : Range := ⟨⟨0, none⟩, log⟩
  ∃ work a b, g.work = .ok work ∧ work.authority = id.val ∧ Sealed work log ∧ ManagedWarm.Choice c.link render g log child ∧
    Compared c.link g.call 0 (.terminal 0 .succeeded) false s a ∧
    CheckpointAt c.link g r.after r.rows false a b ∧ Children c render token id g child b t

/-- OPEN. Supply the interruption cut, not an arbitrary successful replay:
`held` distinguishes after resolution/before release from after release,
`initial` the surviving cursor and `prior` any earlier delivery. Counters
are independent, cumulative for this trigger (committed deliveries and
held-to-free transitions, not attempts). Check the first healthy visit
and every revisit, not just an eventual success. Full polls, compatible
reports and an available destination are required. False in general for
an early selection or a final selection committed without the marker. -/
public def SealedDelivery (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    {id : JournalAuthority.Id} (route : Protected ε id) (decode : ExecutionDecoder)
    (quiet : Seal → IO Bool) (g : Grant) (log : Page) (held : Bool) (initial : Position)
    (prior : Option Child) (starts deliveries releases : World → Nat) (s : World) : Prop :=
  let rows := (⟨⟨0, none⟩, log⟩ : Range).rows
  initial.next ≤ rows.length ∧ (initial.terminal = none ∨ initial.terminal = log.terminal) ∧
  deliveries s = prior.toList.length ∧ releases s = (if held then 0 else 1) ∧
  ∃ a b child, ∃ cuts : Nat → World,
    Compared c.link g.call 0 (.terminal 0 .succeeded) held s a ∧
    CheckpointAt c.link g initial (rows.take initial.next) false a b ∧
    Children c render token id g prior b (cuts 0) ∧ Served route g log (cuts 0) ∧
    (prior = none ∨ child = prior) ∧ ∀ n, ∃ u,
      visitGroup c.link render c.scope token c.placement route decode quiet none none none (cuts n) = .ok true u ∧
      starts u = starts s ∧ deliveries u = child.toList.length ∧ releases u = 1 ∧
      Delivered c render token id g log child u (cuts (n + 1))

/-- OPEN. Contrast the same final selection made with and without the
marker, including ordinal 127 at 128. The latter still requires the seal;
`resume` instead routes it back to the existing child. No new delivery. -/
public def SelectedLast (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    {id : JournalAuthority.Id} (route : Protected ε id) (decode : ExecutionDecoder)
    (quiet : Seal → IO Bool) (g : Grant) (log : Page) (item : SelectedIntent) (key : Key)
    (sawMarker : Bool) (starts deliveries releases : World → Nat) (s : World) : Prop :=
  item.ordinal + 1 = log.reports.size ∧
  SealedDelivery c render token route decode quiet g log false
    ⟨log.reports.size, if sawMarker then log.terminal else none⟩ (some (item, key)) starts deliveries releases s

/-- OPEN. Start from a resolved, childless grant with no committed rows.
Only the exact protected first-page update loses its `advanced` reply.
`commits` is the independent PostgreSQL count for that complete command;
the injected client changes neither other calls nor the commit state. -/
public def LostFirstPage (fault : Hydra.Sql.Postgres.Transaction) (c : Roster.Group.Config) (render : Render)
    (token : ByteArray) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (g : Grant) (log : Page) (held : Bool)
    (starts deliveries releases : World → Nat) (commits : String → World → Nat) (err : IO.Error) (s : World) : Prop :=
  let first : Range := ⟨⟨0, none⟩, { log with reports := log.reports.extract 0 128 }⟩
  let e := c.link.evaluator
  let scope := PostgresAdmission.Identity.scope e.source e.writer e.config
  let interrupted := {c.link with evaluator.writer := fault}
  log.reports.size > 128 ∧ first.page.reports.findIdx? (·.report.1.name == c.link.rule.name) = none ∧
  ∃ sql guarded wire a b d issued cut,
    update c.link.policy g first = .ok sql ∧ PostgresAdmission.scopedCommand scope true false false sql = .ok guarded ∧
    PostgresAdmission.Identity.ledgerCommand scope guarded = .ok wire ∧
    (∀ query ro x, fault query ro x = match e.writer query ro x with
      | .ok "advanced" t => if query = wire ∧ ro = false then .error err t else .ok "advanced" t
      | result => result) ∧
    Compared c.link g.call 0 (.terminal 0 .succeeded) held s a ∧
    CheckpointAt c.link g ⟨0, none⟩ [] false a b ∧ Children c render token id g none b d ∧
    commits wire d = 0 ∧ commits wire issued = 0 ∧
    visitGroup interrupted render c.scope token c.placement route decode quiet none none none d = .error err cut ∧
    e.writer wire false issued = .ok "advanced" cut ∧ fault wire false issued = .error err cut ∧
    append interrupted.tx interrupted.policy g first issued = .error err cut ∧
    commits wire cut = 1 ∧ starts cut = starts s ∧ deliveries s = 0 ∧ releases s = (if held then 0 else 1) ∧
    SealedDelivery c render token route decode quiet g log false first.after none starts deliveries releases cut

/-- Whether the crash happened before or after release is observable even
if both terminal reads report the same outcome. A single initial observation
cannot meet both criteria. -/
public theorem differentReleaseCuts {c render token} {id : JournalAuthority.Id} {route : Protected ε id}
    {decode quiet g log initial prior starts deliveries releases s}
    (held : SealedDelivery c render token route decode quiet g log true initial prior starts deliveries releases s) :
    ¬ SealedDelivery c render token route decode quiet g log false initial prior starts deliveries releases s := by
  intro released
  have one := released.2.2.2.1
  have zero := held.2.2.2.1
  simp only [Bool.false_eq_true, ↓reduceIte] at one zero
  omega

/-- A lost reply to the *last* unselected append can already be recovered
from the exact prefix comparison; the later reader need not share the
writer's session. The sealed child decision is still an independent check. -/
public theorem interruptedEnd {tx observer : Hydra.Sql.Postgres.Transaction} {scope g r sql err s t u v p marker}
    (formed : update scope g r = .ok sql) (lost : tx sql false s = .error err t)
    (matched : readback observer scope g r u = .ok (some p) v)
    (sealed : r.page.terminal = some marker) (last : r.after.next = marker.reportCount) :
    append tx scope g r s = .error err t ∧ p = r.after ∧ p.exhausted := by
  obtain ⟨_, _, _, _, _, _, _, valid, _, _, _, observed⟩ := readback_iff.mp matched
  exact ⟨(interrupted formed lost matched).1, (ManagedWarm.reached valid observed sealed).2.2.2.2 last⟩

/-- A premature stop at 128/129 cannot meet the observation, even with
zero holds, a successful evaluator and a correctly classified child. -/
public theorem deliveredExhausted {c render token id g log child s t}
    (ok : Delivered c render token id g log child s t) :
    (⟨log.reports.size, log.terminal⟩ : Position).exhausted ∧
    ∃ a b, CheckpointAt c.link g ⟨log.reports.size, log.terminal⟩
      (log.reports.toList.map fun row => (row.ordinal, row.report.2.toUTF8)) false a b := by
  obtain ⟨_, _, _, _, _, ⟨_, _, marker⟩, _, _, checked, _⟩ := ok
  exact ⟨by simp [Position.exhausted, marker], _, _, by simpa [Range.after, Range.rows] using checked⟩

/-- Exactly one binding if the configured name occurs, none otherwise.
This also excludes treating a diagnostic as a successful empty selection. -/
public theorem noMatch {c render token id g log child s t}
    (ok : Delivered c render token id g log child s t) :
    child = none ↔ log.reports.findIdx? (·.report.1.name == c.link.rule.name) = none := by
  obtain ⟨_, _, _, _, _, _, choice, _⟩ := ok
  rw [Array.findIdx?_eq_none_iff]
  rcases choice with ⟨rfl, miss⟩ | ⟨row, _, _, _, _, hit, _, _, _, _, _, rfl⟩
  · exact ⟨fun _ x hx => beq_false_of_ne (miss x hx), fun _ => rfl⟩
  · simp only [reduceCtorEq, false_iff]
    intro absent
    have no : log.reports.find? (·.report.1.name == c.link.rule.name) = none :=
      Array.find?_eq_none.mpr (fun x hx => Bool.eq_false_iff.mp (absent x hx))
    rw [hit] at no; contradiction

/-- OPEN. Fairly repeated actual visits from a registered trigger, including
pre-Start observations and old holds. Under available capacity and a stable
producer that eventually completes, require a finite first delivered cut,
not just an advancing roster cursor. Count *physical* launches separately
from replayed Start RPCs. The counter belongs to this producer only. -/
public def FirstDelivery (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    {id : JournalAuthority.Id} (route : Protected ε id) (decode : ExecutionDecoder)
    (quiet : Seal → IO Bool) (log : Page) (launches : World → Nat) (s : World) : Prop :=
  launches s = 0 ∧ ∃ (cuts : Nat → World) (done : Nat), cuts 0 = s ∧
    (∀ n, n < done → ∃ result, visitGroup c.link render c.scope token c.placement route decode quiet
      none none none (cuts n) = .ok result (cuts (n + 1))) ∧
    ∃ g child u t, Served route g log u ∧ visitGroup c.link render c.scope token c.placement route decode quiet
      none none none (cuts done) = .ok true u ∧ Delivered c render token id g log child u t ∧ launches t = 1

/-- OPEN. With no seal, transfer, affirmative fence or concurrent retirement,
a started grant remains charged across visits (including transport errors).
`child` may already have finished; it cannot complete the evaluator.
Apply on a stable interval with no new selection or pending registration. -/
public def OpenRetention (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    {id : JournalAuthority.Id} (route : Protected ε id) (decode : ExecutionDecoder)
    (quiet : Seal → IO Bool) (g : Grant) (child : Option Child) (s : World) (additionalVisits : Nat) : Prop :=
  ∃ cuts : Nat → World, cuts 0 = s ∧ ∀ i, i ≤ additionalVisits → ∃ u a,
    ((∃ reply, visitGroup c.link render c.scope token c.placement route decode quiet none none none (cuts i) =
        .ok reply u) ∨ (∃ err, visitGroup c.link render c.scope token c.placement route decode quiet none none none (cuts i) =
        .error err u)) ∧ Compared c.link g.call 0 (.pending (some 0)) true u a ∧
      Children c render token id g child a (cuts (i + 1))

/-- OPEN. Historical authorization under a migrated group must retain
the exact earlier placement selection, original producer and citation. Use
with a completed migration on predeclared resources, not as a resize rule. -/
public def HistoricalTransfer (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    (id : JournalAuthority.Id) (mk : Array ResourceReservation.Limit → Render)
    (producer : Successor.Observation.Producer) (item : SelectedIntent) (key : Key) (s : World) : Prop :=
  ∃ a t, Successor.Observation.inspectAnyGroup c.link render c.scope token c.placement id (some mk) s =
      .ok (some (producer, some (item, key))) a ∧
    PostgresAdmission.ManagedWarm.Group.authenticateTransfer c.link render c.scope c.placement item key
      (some mk) a = .ok () t

/-- OPEN. Distinguish a never-issued Start from a missing response and
a durable Begin with *no* report. `sent` and positive `answered` are independently
measured for this attempt. A lost response permits either journal cut.
Poll only on the original authoritative writer's timeline. -/
public def BeforeReport {id : JournalAuthority.Id} (route : Protected ε id) (g : Grant)
    (sent answered begun : Bool) (s t : World) : Prop :=
  ∃ work, g.work = .ok work ∧ work.authority = id.val ∧ (answered → begun) ∧ (begun → sent) ∧
    Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source 0 none 1 s =
      .ok (if begun then .ok ⟨work.attempt, work.source, 0, #[], none⟩ else .error .unknownAttempt) t

/-- OPEN. Historical queries must preserve the same child, evaluator
cancellation and worker observation after the producer reappears, even if
it has since emitted conflicting rows or sealed. Supply both offline and
restored cuts of the original history. No worker mutation between cuts. -/
public def AfterAbandonment (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    (id : JournalAuthority.Id) (g : Grant) (item : SelectedIntent) (key : Key)
    (worker : Key → World → ResourceReservedPostgres.Decision.View) (offline restored : World) : Prop :=
  worker key offline = worker key restored ∧
    ∀ cut ∈ [offline, restored], ∃ a t,
      Compared c.link g.call 0 (.terminal 0 .cancelled) false cut a ∧
      ScheduledObservation.observeGroupLive c.link render c.scope token c.placement id none a =
        .ok (some (g, some (item, key))) t

/-- OPEN. Start at the registered follow-up trigger's first roster turn,
while the previous transfer still costs two units. Permit finite deferral,
never perpetual `.ok false`; require a new grant, a physical launch and
one delivered child before either independently sampled old hold clears. -/
public def PriorHolds (c : Successor.GroupPoll.Config) (render : Render)
    {id target : JournalAuthority.Id} (source : Protected ε id) (replacement : Protected ε target)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (old : Successor.Receipt)
    (token : ByteArray) (next : Journal.Attempt) (log : Page) (launches deliveries : World → Nat)
    (s : World) : Prop :=
  let l := c.group.link
  let both := fun a b => ∃ u, Compared l old.original.call 0 (.pending (some 1)) true a u ∧
    Compared l old.successor 1 (.pending (some 1)) true u b
  let poll := Successor.GroupPoll.runOnce c render source replacement decode quiet none none none
  launches s = 0 ∧ deliveries s = 0 ∧ log.attempt = next ∧ next.invocation ≠ old.original.call.key.request ∧
  ∃ trigger a b, triggerAt l.evaluator c.group.scope token c.group.placement s = .ok trigger a ∧
    trigger.run.attempt = next ∧ Scheduled.observe l trigger source a = .ok none b ∧
    ∃ (cuts : Nat → World) (done : Nat), both b (cuts 0) ∧
    (∀ n, n ≤ done → ∃ result reply b, poll (cuts n) = .ok (some result) b ∧
      result.outcome = .ok reply ∧ result.advanced ∧ both b (cuts (n + 1)) ∧
      (n = 0 ∨ n = done → result.invocation = next.invocation) ∧ (n = done → reply)) ∧
    ∃ g item key t, g.call.key = ⟨next.invocation, next.number⟩ ∧
      Served source g log (cuts (done + 1)) ∧
      Delivered c.group render token id g log (some (item, key)) (cuts (done + 1)) t ∧
      launches t = 1 ∧ deliveries t = 1

/-- OPEN. Replaying an early binding on the *same* grant must not
skip over it, register a late conflicting row or replace its key. The
checkpoint need not be exhausted. Take an independent journal observation
at the later cut, after selection was committed and before intervention. -/
public def LateReport (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    {id : JournalAuthority.Id} (route : Protected ε id) (decode : ExecutionDecoder)
    (quiet : Seal → IO Bool) (g : Grant) (item : SelectedIntent) (key : Key) (log : Page)
    (deliveries : World → Nat) (s : World) : Prop :=
  Served route g log s ∧ ManagedWarm.Choice c.link render g log (some (item, key)) ∧
    (∃ first ∈ log.reports, ∃ late ∈ log.reports, first.ordinal = item.ordinal ∧ item.ordinal < late.ordinal ∧
      late.report.1.name = c.link.rule.name ∧ late.report.1.result ≠ first.report.1.result) ∧
    ∃ a b t, Children c render token id g (some (item, key)) s a ∧
      visitGroup c.link render c.scope token c.placement route decode quiet none none none a = .ok true b ∧
      Children c render token id g (some (item, key)) b t ∧ deliveries t = deliveries s

end Reconcile

namespace Successor.Settlement

open Reconcile (Compared CheckpointAt Children)

/-- OPEN. A selected, abandoned assignment zero is cancelled, not
successful. Retain the entire open prefix, sole original enrollment and
worker result. Count actual release transitions and deliveries independently.
Requires a fenced producer, no independent worker mutation and healthy
ledgers. Replay the recorded evidence without a producer; conflicting
replay is checked separately by `replayDisposal`. -/
public def AbandonedSelection (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    (id : JournalAuthority.Id) (decode : ExecutionDecoder) (quiet : Seal → IO Bool)
    (g : Grant) (saved : Hydra.Agent.TerminationEvidence) (item : SelectedIntent) (key : Key)
    (rows : Rows) (releases deliveries : World → Nat)
    (worker : Key → World → ResourceReservedPostgres.Decision.View) (s : World) : Prop :=
  let dispose := disposeAbandonedPredecessor c.link c.scope c.placement (none : Option (Protected Unit id))
    decode quiet token (.termination saved) none none
  ∃ a b d e f h j k u,
    Compared c.link g.call 0 (.pending (some 0)) true s a ∧
    CheckpointAt c.link g ⟨rows.length, none⟩ rows false a b ∧
    Children c render token id g (some (item, key)) b d ∧
    dispose d = .ok ⟨g.call.key, g.call.operation, "external-termination", true⟩ e ∧
    Disposed c.link c.scope token c.placement id g saved e f ∧
    dispose f = .ok ⟨g.call.key, g.call.operation, "external-termination", false⟩ h ∧
    Compared c.link g.call 0 (.terminal 0 .cancelled) false h j ∧
    CheckpointAt c.link g ⟨rows.length, none⟩ rows false j k ∧
    Children c render token id g (some (item, key)) k u ∧
    releases u = releases s + 1 ∧ deliveries u = deliveries s ∧ worker key u = worker key s

/-- OPEN. Fresh swap, including at saturation. Start from an independent
observation of the old hold and prefix. Require both ledger effects, no
Start, no delivery and exact replay of the winner. Caller authenticates
termination of the *actual* producer, including delayed Start exclusion;
a dead listener, unknown reply, or even a well-formed token cannot do so. -/
public def FencedTransfer (c : Roster.Group.Config) (token : ByteArray) (original : JournalAuthority.Id)
    {target : JournalAuthority.Id} (route : Protected ε target) (decode : ExecutionDecoder)
    (quiet : Seal → IO Bool) (saved : Hydra.Agent.TerminationEvidence) (g : Grant) (rows : Rows)
    (starts deliveries : World → Nat) (s : World) : Prop :=
  let swap := fenceAndRouteSuccessor c.link c.scope c.placement (none : Option (Protected ε original)) route
    decode quiet token (.termination saved) none none none
  ∃ a b result d transfer e f h t,
    Compared c.link g.call 0 (.pending (some 0)) true s a ∧
    CheckpointAt c.link g ⟨rows.length, none⟩ rows false a b ∧
    swap b = .ok result d ∧ result.reserved ∧ result.releasedPredecessor ∧
    discover c.link c.scope c.placement original target token d = .ok (some transfer) e ∧
    transfer.receipt.original = g ∧ transfer.receipt.successor.key = g.call.key ∧
    result.key = g.call.key ∧ result.predecessor = g.call.operation ∧ result.frontier = rows.length ∧
    result.successor = transfer.receipt.successor.operation ∧ result.mode = "external-termination" ∧
    (⟨⟨0, none⟩, transfer.receipt.retained⟩ : Range).rows = rows ∧
    (∀ row ∈ transfer.receipt.retained.reports, row.report.1.name ≠ c.link.rule.name) ∧
    swap e = .ok {result with reserved := false, seededCursor := false, releasedPredecessor := false} f ∧
    Compared c.link g.call 0 (.pending (some 1)) false f h ∧
    Compared c.link transfer.receipt.successor 1 (.pending (some 1)) true h t ∧
    starts t = starts s ∧ deliveries t = deliveries s

/-- OPEN. On a selected predecessor the live writer must reject even
if the pending ticket has cleared. No competing settlement on this cut. -/
public def RefuseSelected (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    {id target : JournalAuthority.Id} (source : Option (Protected ε id)) (route : Protected ε target)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (ev : PredecessorEvidence) (g : Grant)
    (item : SelectedIntent) (key : Key) (rows : Rows) (s : World) : Prop :=
  ∃ a b d err e f h t, Compared c.link g.call 0 (.pending (some 0)) true s a ∧
    CheckpointAt c.link g ⟨rows.length, none⟩ rows false a b ∧
    Children c render token id g (some (item, key)) b d ∧
    fenceAndRouteSuccessor c.link c.scope c.placement source route decode quiet token ev none none none d =
      .error err e ∧ Compared c.link g.call 0 (.pending (some 0)) true e f ∧
    CheckpointAt c.link g ⟨rows.length, none⟩ rows false f h ∧
    Children c render token id g (some (item, key)) h t

/-- OPEN. Provider must bind the actual terminated actor and exclude
a delayed exact Start even on the replacement listener. A transport error
is inconclusive: continue checking exclusion at every subsequent authority
observation. `later` supplies independent execution cuts, including delayed
requests and reconnects. The launch counter covers intervening work too. -/
public def FencedProducer {id : JournalAuthority.Id} (route : Protected ε id)
    (g : Grant) (proof : Hydra.Agent.TerminationEvidence) (actor : Hydra.Agent.WorkerInstance)
    (terminated : Hydra.Agent.TerminationEvidence → Grant → World → Prop)
    (running : Grant → World → Bool) (launches : Grant → World → Nat) (s : World)
    (later : World → World → Prop) : Prop :=
  let stopped := fun t => launches g t = launches g s ∧ running g t = false
  proof.boundActor = actor ∧ terminated proof g s ∧ running g s = false ∧
  ∃ work t, g.work = .ok work ∧ work.authority = id.val ∧ stopped t ∧
    let delayed := route.start ⟨work.attempt, work.profile⟩ work.profileBinding.toUTF8 work.operation
    ((∃ err, delayed s = .error err t) ∨ (∃ err, delayed s = .ok (.error err) t) ∨
      ∃ receipt, delayed s = .ok (.ok receipt) t ∧ receipt.value = .existing) ∧
    (∀ u, later t u → stopped u) ∧
    ∃ cuts : Nat → World, later t (cuts 0) ∧ ∀ i, ∃ reply u,
      route.reader.reader.readPage work.attempt 0 1 (cuts i) = .ok reply u ∧
      later u (cuts (i + 1)) ∧ stopped (cuts i) ∧ stopped u ∧
      ∀ v, later u v → stopped v

end Successor.Settlement

namespace Successor

/-- Even a *released* terminal winner remains eligible for ticket recovery;
this observation is expressly not permission to start the producer. -/
public theorem terminalSelection {d : Discovery} (ok : d.decision.entry = .terminal 1 .succeeded) :
    d.active = false ∧ d.canSelect := by
  simp [Discovery.active, Discovery.canSelect, ok]

/-- A validated replacement ticket excludes any displaced or reordered
predecessor row, including a change only in raw bytes at a fixed ordinal. -/
public theorem frozenBytes {l : GroupLink} {render trigger g bytes d}
    (ok : Selection.decode l render trigger g bytes = .ok d) :
    let frozen := (⟨⟨0, none⟩, d.receipt.retained⟩ : Range).rows
    let next := (⟨⟨0, none⟩, d.compared⟩ : Range).rows
    frozen <+: next ∧ (∀ i, i < frozen.length → frozen[i]? = next[i]?) ∧
      d.selection.registered.origin.attempt = trigger.run.attempt ∧
      d.selection.registered.ordinal = d.compared.reports.size := by
  obtain ⟨_, _, proposed, logical, _⟩ := Selection.decoded ok
  obtain ⟨_, _, row, _, _, _, _, _, checked, rows, _, _, _, _, producer, _⟩ :=
    SuccessorSelection.proposed proposed
  obtain ⟨_, _, same, _, _, _, _, ord, _⟩ := SuccessorSelection.continued checked
  intro frozen next
  have kept : frozen <+: next := by dsimp only [frozen]; rw [same]; exact List.take_prefix ..
  have index : row.ordinal = d.compared.reports.size := by simpa [rows] using ord
  have rekeyed := ((SuccessorSelection.registered_iff proposed).mp rfl).2.2.2.1
  refine ⟨kept, ?_, logical, by rw [rekeyed, producer]; exact index⟩
  obtain ⟨tail, eq⟩ := kept
  exact fun i h => by rw [← eq, List.getElem?_append_left h]

/-- OPEN. Check the first healthy terminal visit *before* any replay or
repair. The two counters track committed deliveries and held-to-free
transitions for assignment one independently of its terminal status. -/
public def TerminalDelivery (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    {id target : JournalAuthority.Id} (original : Protected ε id) (route : Protected ε target)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (g : Grant) (compared suffix : Page)
    (held : Bool) (starts deliveries releases : World → Nat) (s : World) : Prop :=
  let inspect := Observation.inspectGroup c.link render c.scope token c.placement id target none
  let visit := Reconcile.visitGroup c.link render c.scope token c.placement original decode quiet none none none
  deliveries s = 0 ∧ releases s = (if held then 0 else 1) ∧
  ∃ d a proposal b child u v w x y z t,
    discover c.link c.scope c.placement id target token s = .ok (some d) a ∧ d.receipt.original = g ∧
    d.decision.entry = .terminal 1 .succeeded ∧ d.decision.charged = some held ∧
    Selection.Comparison.propose ⟨d.receipt, compared, suffix⟩ render c.link.policyBytes c.link.rule = .ok proposal ∧
    selectGroup c.link render route d a = .ok true b ∧ deliveries b = 0 ∧ releases b = releases s ∧
    Reconcile.Compared c.link d.receipt.successor 1 d.decision.entry held b u ∧
    let producer := Observation.Producer.mk target.val d.receipt.successor.operation 1 suffix.attempt suffix.source
    let expected := some (producer, some (proposal.registered, child))
    let settled := fun cut => starts cut = starts s ∧ deliveries cut = 1 ∧ releases cut = 1
    (∃ pending, inspect u = .ok (some (producer, none)) pending) ∧
    visit u = .ok true v ∧ settled v ∧ inspect v = .ok expected w ∧
    Reconcile.Compared c.link d.receipt.successor 1 d.decision.entry false w x ∧
    visit x = .ok true y ∧ settled y ∧ inspect y = .ok expected z ∧
    Selection.repairGroup c.link render d.intent target route.claimant none z = .ok (proposal.registered, child) t ∧
    settled t ∧ ∃ final, inspect t = .ok expected final

/-- OPEN. Parallel evaluators with the same deterministic profile and inputs
must serve the same ordered evidence through the frozen frontier; this is
stronger than agreement on a set of jobs. Their operation tokens and
attempts remain distinct. Assume the second producer has reached the cut. -/
public def ParallelPrefix {id : JournalAuthority.Id} (route : Protected ε id) (d : Discovery) (s : World) : Prop :=
  let old := d.receipt.retained
  let work := d.producer
  let identify := fun p : Iets.Report × String => p.2.toUTF8
  work.authority = id.val ∧ work.attempt ≠ old.attempt ∧ 0 < old.reports.size ∧
    (∃ prior, d.receipt.original.work = .ok prior ∧ prior.operation ≠ work.operation ∧
      prior.profile = work.profile ∧ prior.profileBinding = work.profileBinding) ∧
    ∃ confirmed t, Remote.RecoveryPrefix.compare identify (IetsJournal.reader route.reader.reader)
      work.attempt work.source old.reports 128 s = .ok (.ok (some confirmed)) t ∧
      ∀ i : Nat, (confirmed.page.reports[i]?).map (fun (r : Report) => (r.ordinal, identify r.report)) =
        (old.reports[i]?).map (fun (r : Report) => (r.ordinal, identify r.report))

/-- OPEN. Before resolution, the *pending* transferred assignment must
actually start, not merely appear in discovery. Exercise this on a fresh
replacement attempt producing a supported suffix within the 256-row bound.
The counters refer to the original and replacement physical launches. -/
public def StartedTransfer (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    (id : JournalAuthority.Id) {target : JournalAuthority.Id} (route : Protected ε target)
    (oldLaunches newLaunches : World → Nat) (s : World) : Prop :=
  ∃ (cuts : Nat → World) (ready : Nat), cuts 0 = s ∧
    (∀ n, n < ready → ∃ d a,
      discover c.link c.scope c.placement id target token (cuts n) = .ok (some d) a ∧
      d.active ∧ selectGroup c.link render route d a = .ok false (cuts (n + 1))) ∧
    ∃ d a b item key t, discover c.link c.scope c.placement id target token (cuts ready) = .ok (some d) a ∧
    d.active ∧ selectGroup c.link render route d a = .ok true b ∧
    Selection.repairGroup c.link render d.intent target route.claimant none b = .ok (item, key) t ∧
    item.origin.attempt = d.intent.trigger.run.attempt ∧ item.origin.name = c.link.rule.name ∧
    item.origin.selection = c.link.rule.output ∧ newLaunches s = 0 ∧ newLaunches t = 1 ∧
    oldLaunches t = oldLaunches s

namespace Settlement

/-- A settlement can use a ticket only after repair. In its absence the
actual unmatched/failure check must affirmatively succeed; an orphan or
failed inspection is not a negative selection. -/
public def CheckedDisposition (l : GroupLink) (render : Render) {target : JournalAuthority.Id}
    (route : Protected ε target) (d : Discovery) (decode : ExecutionDecoder)
    (mk : Option (Array ResourceReservation.Limit → Render)) (s t : World) : Prop :=
  ∃ u, (Selection.ticketState l d.receipt.original.call.key s = .ok "accepted" u ∧
        ∃ pair, Selection.repairGroup l render d.intent target route.claimant mk u = .ok pair t) ∨
    (Selection.ticketState l d.receipt.original.call.key s = .ok "absent" u ∧
      successorUnmatchedOrFailed route d l.rule decode u = .ok true t)

/-- The actual settlement path, including the no-ticket disposition, even on replay. -/
public theorem dispositionRequired {l render scope placement} {original target : JournalAuthority.Id}
    {route : Protected ε target} {decode quiet token mk budget service s res t}
    (ok : settleSuccessorGroup l render scope placement (original := original) route decode quiet token
      mk budget service s = .ok res t) :
    ∃ link d a b u, verifiedGroup l s = .ok link a ∧
      discoverWith link scope placement original target token mk a = .ok (some d) b ∧
      CheckedDisposition link render route d decode mk b u := by
  unfold settleSuccessorGroup at ok
  obtain ⟨link, a, verified, ok⟩ := EIO.bind_ok ok
  obtain ⟨_ | d, b, discovered, ok⟩ := EIO.bind_ok ok
  · exact (EIO.throw_ok_absurd ok).elim
  obtain ⟨state, c, checked, ok⟩ := EIO.bind_ok ok
  split at ok
  · obtain ⟨_, u, completed, _⟩ := EIO.bind_ok ok
    obtain ⟨pair, repaired⟩ := EIO.discard_ok completed
    exact ⟨_, _, _, _, u, verified, discovered, c, .inl ⟨checked, pair, repaired⟩⟩
  · obtain ⟨allow, u, allowed, ok⟩ := EIO.bind_ok ok
    split at ok; case isFalse => exact (EIO.throw_bind_ok_absurd ok).elim
    subst allow; exact ⟨_, _, _, _, u, verified, discovered, c, .inr ⟨checked, allowed⟩⟩
  · exact (EIO.throw_bind_ok_absurd ok).elim
  · exact (EIO.throw_bind_ok_absurd ok).elim

/-- Positive result of the actual no-ticket gate. It is not evidence
of full prefix agreement. -/
public def GateAllows {id : JournalAuthority.Id} (route : Protected ε id) (d : Discovery)
    (rule : Rule) (decode : ExecutionDecoder) (s t : World) : Prop :=
  successorUnmatchedOrFailed route d rule decode s = .ok true t

/-- Negative control: the executable gate accepts a completed seal at
the frozen frontier without testing even one successor byte against it.
In particular the conclusion also holds with a changed first job. -/
public theorem emptySuffixAllowed {id : JournalAuthority.Id} {route : Protected ε id} {d : Discovery}
    {decode s t report} (decoded : NamedCapacity.interpret d.receipt.successor.request.descriptor = .ok d.producer)
    (authority : d.producer.authority = id.val)
    (observed : observeSeal decode (.bound route authority) d.receipt.successor 1 s = .ok (.ok (some report)) t)
    (done : report.terminal = ⟨d.intent.frontier, .completed⟩) (rule : Rule) :
    GateAllows route d rule decode s t := by
  unfold GateAllows successorUnmatchedOrFailed
  rw [EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨decoded, rfl⟩)]
  simp only [authority, ↓reduceDIte]
  rw [EIO.bind_of_ok _ observed]
  simp only [pure_bind, done, le_refl, ↓reduceIte]
  dsimp only [forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp [EIO.pure_eq]

/-- The evaluator, not the ledger, supplies the entire sealed replacement
history. Even an initially failed replacement can have a nonempty prefix.
One-row probes avoid assuming that the provider fills larger pages. -/
public def ReplacementLog {target : JournalAuthority.Id} (route : Protected ε target)
    (d : Discovery) (log : Page) (s : World) : Prop :=
  d.producer.authority = target.val ∧ d.receipt.retained.reports.size = d.intent.frontier ∧
  (⟨⟨0, none⟩, log⟩ : Range).valid d.producer ∧ canonical ⟨⟨0, none⟩, log⟩ ∧
  log.terminal.map (·.reportCount) = some log.reports.size ∧
  ∀ i, i ≤ log.reports.size → ∃ t,
    Remote.pollFresh (IetsJournal.reader route.reader.reader) d.producer.attempt d.producer.source i none 1 s =
      .ok (.ok {log with start := i, reports := log.reports.extract i (i + 1)}) t

/-- On a completed replacement the exact prefix cannot both replay the
original first report and substitute a different first report. The
no-ticket scan's empty suffix does not imply this agreement. -/
public theorem changedFirstRow {old log : Page} {x y : Report}
    (prior : old.reports[0]? = some x) (fresh : log.reports[0]? = some y)
    (different : x.report.2 ≠ y.report.2) :
    ¬ (⟨⟨0, none⟩, old⟩ : Range).rows <+: (⟨⟨0, none⟩, log⟩ : Range).rows := by
  rintro ⟨tail, same⟩
  have first := congrArg (fun xs : Rows => xs[0]?) same
  simp only [List.getElem?_append, Range.rows, List.length_map, Array.length_toList,
    List.getElem?_map, Array.getElem?_toList, prior, fresh, Option.map_some] at first
  have h : 0 < old.reports.size := by
    by_contra empty
    rw [Array.getElem?_eq_none (by omega)] at prior; contradiction
  rw [ite_eq_left h] at first
  exact different (String.toByteArray_inj.mp (Prod.mk.inj (Option.some.inj first)).2)

/-- OPEN. With no ticket, require an independently observed sealed journal.
Only an exact frozen prefix followed by no match (or a compatible failed
run) permits settlement. A different, shorter or reordered prefix or a
completed selection without a ticket requires refusal and unchanged holds.
The refusal branch is stronger than today's suffix-only scan. -/
public def NoTicket (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    (original : JournalAuthority.Id) {target : JournalAuthority.Id} (route : Protected ε target)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (g : Grant) (log : Page)
    (deliveries releases : World → Nat) (s : World) : Prop :=
  let settle := settleSuccessorGroup c.link render c.scope c.placement (original := original)
    route decode quiet token none none none
  ∃ d a b p u marker,
    discover c.link c.scope c.placement original target token s = .ok (some d) a ∧ d.receipt.original = g ∧
    ReplacementLog route d log a ∧ log.terminal = some marker ∧ d.active ∧
    Selection.ticketState c.link g.call.key a = .ok "absent" b ∧
    Reconcile.Compared c.link g.call 0 (.pending (some 1)) p b u ∧
    let frozen := (⟨⟨0, none⟩, d.receipt.retained⟩ : Range).rows
    let allRows := (⟨⟨0, none⟩, log⟩ : Range).rows
    let allowed := frozen <+: allRows ∧
      (marker.outcome = .completed → ∀ row ∈ log.reports, row.report.1.name ≠ c.link.rule.name)
    let checked := fun (cut : World) entry held => ∃ x y z,
      Reconcile.Compared c.link g.call 0 entry p cut x ∧
      Reconcile.Compared c.link d.receipt.successor 1 entry held x y ∧
      Selection.ticketState c.link g.call.key y = .ok "absent" z ∧ deliveries z = deliveries s
    let terminal := Authorized.Entry.terminal 1 (if marker.outcome = .completed then Outcome.succeeded else Outcome.failed)
    (allowed ∧ ∃ v w,
      settle u = .ok (.settled g.call.key d.receipt.successor.operation .committed true) v ∧
      checked v terminal false ∧ settle v = .ok (.settled g.call.key d.receipt.successor.operation .alreadyCommitted false) w ∧
      releases v = releases s + 1 ∧ releases w = releases v ∧
      checked w terminal false) ∨
    (¬ allowed ∧ ∃ err v, settle u = .error err v ∧ releases v = releases s ∧
      checked v (.pending (some 1)) true)

/-- OPEN. The first truthful `ordinary` hint is stale on return. Only that
single invocation may be interposed; `hits` counts actual interceptions,
not attempts. A second client transfers, publishes the successor journal,
selects, then resolves without delivery. The *passive roster* must find and
deliver the ticket before any explicit settlement, even for cancellation.
Use the same pinned roster, its cursor immediately before this token. -/
public def PassiveRepair (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    {id target : JournalAuthority.Id} (source : Protected ε id) (route : Protected ε target)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (proof : Hydra.Agent.TerminationEvidence)
    (g : Grant) (item : SelectedIntent) (key : Key) (outcome : Outcome)
    (writer : Hydra.Sql.Postgres.Transaction) (publish : Discovery → IO Unit)
    (hits starts deliveries releases : World → Nat) (s : World) : Prop :=
  let l := c.link
  let e := l.evaluator
  let late := {c with link.evaluator.writer := writer}
  let inspect := Observation.inspectGroup l render c.scope token c.placement id target none
  (outcome = .cancelled ∨ outcome = .succeeded) ∧
  ∃ trigger a store b sql issued answer swap h d i j k m n p stale result v x y z r t u,
    Reconcile.triggerAt e c.scope token c.placement s = .ok trigger a ∧
    trigger.run.attempt = item.origin.attempt ∧ g.call.key = ⟨item.origin.attempt.invocation, item.origin.attempt.number⟩ ∧
    ResourceReservedPostgres.reopen l.tx e.config.pool e.config.limits e.config.pin.identity a = .ok store b ∧
    hint l g.call issued = .ok none answer ∧ hint late.link g.call issued = .ok none stale ∧
    sql.contains "THEN 'ordinary'" ∧ sql.contains s!"({g.call.key.request}::numeric,{g.call.key.generation}::numeric)" ∧
    e.writer sql true issued = .ok "ordinary" answer ∧
    fenceAndRouteSuccessor l c.scope c.placement (some source) route decode quiet token (.termination proof)
      none none none answer = .ok swap h ∧ swap.reserved ∧ swap.releasedPredecessor ∧
    discover l c.scope c.placement id target token h = .ok (some d) i ∧ d.receipt.original = g ∧
    publish d i = .ok () j ∧ selectGroup l render route d j = .ok true k ∧
    store.authority.resolve g.call.key c.placement.claimant 1 outcome k = .ok .committed m ∧
    Reconcile.Compared l d.receipt.successor 1 (.terminal 1 outcome) true m n ∧
    inspect n = .ok (some (p, none)) stale ∧ deliveries stale = 0 ∧
    p = ⟨target.val, d.receipt.successor.operation, 1, d.producer.attempt, d.producer.source⟩ ∧
    writer sql true issued = .ok "ordinary" stale ∧
    (∀ q ro cut, q ≠ sql ∨ ro ≠ true ∨ cut ≠ issued → writer q ro cut = e.writer q ro cut) ∧
    GroupPoll.runOnce ⟨late, target, false, false⟩ render source route decode quiet none none none b = .ok (some result) v ∧
    result.invocation = item.origin.attempt.invocation ∧ result.outcome = .ok true ∧ result.advanced ∧
    hits b = 0 ∧ hits issued = 0 ∧ hits stale = 1 ∧ hits v = 1 ∧
    starts v = starts stale ∧ deliveries v = 1 ∧ releases v = releases stale ∧
    inspect v = .ok (some (p, some (item, key))) x ∧
    Reconcile.Compared l g.call 0 (.terminal 1 outcome) false x y ∧
    Reconcile.Compared l d.receipt.successor 1 (.terminal 1 outcome) true y z ∧
    settleSuccessorGroup l render c.scope c.placement (original := id) route decode quiet token none none none z =
      .ok (.settled g.call.key d.receipt.successor.operation .alreadyCommitted true) r ∧
    Reconcile.Compared l g.call 0 (.terminal 1 outcome) false r t ∧
    Reconcile.Compared l d.receipt.successor 1 (.terminal 1 outcome) false t u ∧
    starts u = starts stale ∧ deliveries u = 1 ∧ releases u = releases stale + 1 ∧
    ∃ final, inspect u = .ok (some (p, some (item, key))) final

/-- OPEN. A transport outage can trigger a *reservation* on an eligible
open prefix with spare capacity. Unlike a fenced swap it keeps both holds.
Independent retirement of the predecessor must preserve its successor. -/
public def InFlight (c : Roster.Group.Config) (token : ByteArray) (id : JournalAuthority.Id)
    {target : JournalAuthority.Id} (route : Protected ε target) (g : Grant)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (saved : Hydra.Agent.TerminationEvidence)
    (s : World) : Prop :=
  let retire := retirePredecessorGroup c.link c.scope c.placement (target := target)
    (none : Option (Protected ε id)) decode quiet token (.termination saved) none none
  ∃ r a b d e f h t,
    AutoRoute.reserveInFlight c.link c.scope c.placement id route token none none s = .ok (.reserved r) a ∧
    r.original = g ∧ Reconcile.Compared c.link g.call 0 (.pending (some 1)) true a b ∧
    Reconcile.Compared c.link r.successor 1 (.pending (some 1)) true b d ∧
    retire d = .ok ⟨g.call.key, g.call.operation, "external-termination", true⟩ e ∧
    retire e = .ok ⟨g.call.key, g.call.operation, "external-termination", false⟩ f ∧
    Reconcile.Compared c.link g.call 0 (.pending (some 1)) false f h ∧
    Reconcile.Compared c.link r.successor 1 (.pending (some 1)) true h t

end Settlement
end Successor

namespace Listener

/-- OPEN at the protected route boundary. Supply the actual Inspect and
Drain RPCs projected to (authority, epoch, instance, drain bit, pending,
local captures, receipt), and the pinned instance's Start route. The drain
fence must cover already-connected clients before even a *busy* reply.
The supplied count and captures are independent at the drain cut. -/
public def Drain {id : JournalAuthority.Id} (route : Protected ε id)
    (control : Bool → Option String → IO (Except δ
      (String × UInt64 × String × Bool × Nat × Array Journal.Attempt × Option String)))
    (epoch : UInt64) (instanceId : String) (pending : Nat) (active : Array Journal.Attempt)
    (admissions : World → Nat) (s fenced : World) : Prop :=
  let receipt := if pending == 0 && active.isEmpty then
    some s!"listener-drained-v1:{id.val}:{epoch}:{instanceId}" else none
  control true none s = .ok (.ok (id.val, epoch, instanceId, true, pending, active, receipt)) fenced ∧
    (∀ req binding token, ∃ err t, route.start req binding token fenced = .ok (.error err) t ∧
      admissions t = admissions fenced) ∧
    (∀ stale, stale ≠ instanceId → ∀ drain, ∃ err t, control drain (some stale) fenced = .ok (.error err) t) ∧
    ∃ n localActive r t, control false (some instanceId) fenced =
      .ok (.ok (id.val, epoch, instanceId, true, n, localActive, r)) t ∧
      (r.isSome ↔ n = 0 ∧ localActive.isEmpty)

/-- OPEN. A detached producer can outlive the pinned listener's receipt.
From the empty-local `Drain` cut, confirm the open binding and charge,
then obtain the completed log from the same journal via its other listener.
`complete` releases the test barrier and joins the independent owner. -/
public def Detached {id : JournalAuthority.Id} (other : Protected ε id) (complete : IO Unit)
    (l : GroupLink) (g : Grant) (log : Page) (launches : World → Nat) (s : World) : Prop :=
  ∃ a b, Reconcile.BeforeReport other g true true true s a ∧
    Reconcile.Compared l g.call 0 (.pending (some 0)) true a b ∧ launches b = 1 ∧
    ∃ t u, complete b = .ok () t ∧ Reconcile.Served other g log t ∧
      Remote.pollFresh (IetsJournal.reader other.reader.reader) log.attempt log.source log.reports.size none 1 t =
        .ok (.ok { log with start := log.reports.size, reports := #[] }) u ∧ launches u = 1

/-- OPEN. For a busy drain, reuse the original instance on the drain
that finally certifies removal. Supply an actual join of the outstanding
Start slots and local tasks; detached captures need not participate. -/
public def PinnedRetry (id : JournalAuthority.Id) (epoch : UInt64) (instanceId : String)
    (control : Bool → Option String → IO (Except δ
      (String × UInt64 × String × Bool × Nat × Array Journal.Attempt × Option String)))
    (joinLocal : IO Unit) (s : World) : Prop :=
  ∃ n active a b t, control true none s = .ok (.ok (id.val, epoch, instanceId, true, n, active, none)) a ∧
    (0 < n ∨ 0 < active.size) ∧ joinLocal a = .ok () b ∧
    control true (some instanceId) b = .ok (.ok (id.val, epoch, instanceId, true, 0, #[],
      some s!"listener-drained-v1:{id.val}:{epoch}:{instanceId}")) t

/-- OPEN. Project Inspect/Drain from the *replacement* at the same
address. Reject an instance retained from an earlier drain without
fencing the replacement. Independent accepted-slot counts and the full
local observation must remain unchanged on this otherwise idle cut. -/
public def StaleInstance (id : JournalAuthority.Id) (epoch : UInt64) (stale current : String)
    (control : Bool → Option String → IO (Except δ
      (String × UInt64 × String × Bool × Nat × Array Journal.Attempt × Option String)))
    (admissions : World → Nat) (s : World) : Prop :=
  let live := (id.val, epoch, current, false, 0, (#[] : Array Journal.Attempt), (none : Option String))
  stale ≠ current ∧ ∃ a, control false (some current) s = .ok (.ok live) a ∧
    ∀ drain, ∃ err b t, control drain (some stale) a = .ok (.error err) b ∧
      control false (some current) b = .ok (.ok live) t ∧ admissions t = admissions s

end Listener

/-- OPEN. Recovery of an accepted selection, including confirmation lost
before checkpoint finish. No evaluator endpoint is required. `key` must
be the independently retained registration when that side already committed.
No later marker may rewrite the earlier accepted citation. -/
public def Reconcile.RepairAccepted (c : Roster.Group.Config) (render : Render) (token : ByteArray)
    (id : JournalAuthority.Id) (g : Grant) (r : Range) (item : SelectedIntent) (key : Key)
    (alreadyRegistered : Bool) (s : World) : Prop :=
  ∃ work link a b d f h t, g.work = .ok work ∧ verifiedGroup c.link s = .ok link a ∧
    pendingSelection link.tx link.policy g a = .ok (some (r, item.evidence)) b ∧
    ManagedWarm.classify link render g r.page = .ok item ∧
    ManagedWarm.inventory link work.attempt b = .ok (if alreadyRegistered then #[(item, key)] else #[]) d ∧
    Reconcile.recoverGroup c.link render c.scope token c.placement id d = .ok () f ∧
    readback link.tx link.policy g r f = .ok (some r.after) h ∧
    Reconcile.Children c render token id g (some (item, key)) h t

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
