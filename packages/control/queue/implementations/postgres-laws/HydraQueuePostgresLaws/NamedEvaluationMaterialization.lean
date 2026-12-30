module

public import HydraQueuePostgres.NamedEvaluationMaterialization
public import HydraQueuePostgres.NamedEvaluationMaterialization.Early
public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import HydraQueue.NamedEvaluationMaterialization.Codec
public import HydraEvaluation.IetsJournal.Reader
public import HydraCompletionPostgres.ResourceReserved
public import HydraRegistryPostgres.RealizationRegistration
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraWorker.NamedAuthority
public import HydraWorker.ReservationScope.Core
public import HydraSqlApi.Batch
public import HydraFoundationProof.WP
import all HydraCompletionPostgres.ResourceReserved
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueue.DurableQueue.EnrollmentPlacements
import all HydraQueue.ReportMaterialization.Core
import all HydraQueuePostgres.RegistrationAdmission
import all HydraQueuePostgres.Enrollment
import all HydraQueuePostgres.Cursor
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgresLaws.Cursor
public import HydraQueuePostgresLaws.Enrollment
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraCompletionPostgresLaws.Store

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

set_option experimental.vcgen true

open Hydra.WP Std.WP Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

section Top

open Hydra.Completion.ResourceReservedPostgres
open Lean (fromJson? Json)

variable {tx : Tx} {scope : Scope} {g : Grant} {r : Range} {s t : World}

private theorem checked :
    validate g r = .ok () ↔ ∃ w, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w := by
  unfold validate; cases h : g.work <;> simp [Except.bind, Bind.bind]
  split <;> simp_all [and_assoc]; rfl

/-- A fresh or interrupted selection cannot proceed to registration on
a preflight alone. Its exact range and citation have an affirmative
writer acknowledgement after that check. SQL durability remains a
provider assumption. -/
public theorem accepted {p page citation}
    (ok : accept tx scope g (some p) page citation s = .ok () t) :
    ∃ u sql, preflight tx scope g true s = .ok () u ∧
      acceptStatement scope g ⟨p, page⟩ citation = .ok sql ∧ tx sql false u = .ok "accepted" t := by
  apply Triple.of_ok ok; unfold accept; vcgen; exact ⟨_, _, ‹_›, ‹_›, by grind⟩

/-- A successful append requires the original producer coordinates and
a returned acknowledgement from the exact compare-and-append transaction.
Failed replies confer no evidence of rollback. -/
public theorem appended (ok : append tx scope g r s = .ok () t) :
    ∃ w sql, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      update scope g r = .ok sql ∧ tx sql false s = .ok "advanced" t := by
  apply Triple.of_ok ok; unfold append; vcgen
  obtain ⟨w, work, bound, codec, page⟩ := checked.mp ‹_›
  exact ⟨w, _, work, bound, codec, page, ‹_›, by grind⟩

/-- Exact comparison through the installed read-only action, including
the transaction's real IO states. A matching result may contain a newer
marker or later frontier. It names no writer. -/
private theorem readback_iff {p : Position} :
    readback tx scope g r s = .ok (some p) t ↔
    ∃ w sql reply found, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      statement scope g r.before.next r.after.next = .ok sql ∧ tx sql true s = .ok reply t ∧
      parse reply = .ok ⟨p, found⟩ ∧ r.matchesAt p found := by
  unfold readback; constructor
  · intro ok; apply Triple.of_ok ok; vcgen
    obtain ⟨w, work, bound, codec, page⟩ := checked.mp ‹_›
    subst_vars; rcases observed with ⟨pos, found⟩; obtain rfl : pos = p := by grind
    exact ⟨w, _, _, found, work, bound, codec, page, ‹_›, ‹_›, ‹_›, by grind⟩
  · rintro ⟨w, sql, reply, found, work, bound, codec, page, formed, sent, parsed, matched⟩
    apply Triple.ok_of; vcgen <;> simp_all [checked.mpr ⟨w, work, bound, codec, page⟩]

/-- The failed writer and the later reader can use different connections.
A matching served range recovers evidence even after a write error. It
does not convert the error into a receipt from this writer. -/
public theorem interrupted {observer : Tx} {sql : String} {err : IO.Error}
    {p : Position} {u v : World}
    (formed : update scope g r = .ok sql)
    (failed : tx sql false s = .error err t)
    (matched : readback observer scope g r u = .ok (some p) v) :
    append tx scope g r s = .error err t ∧
    ∃ w query reply, g.work = .ok w ∧ r.page.attempt = w.attempt ∧ r.page.source = w.source ∧
      statement scope g r.before.next r.after.next = .ok query ∧ observer query true u = .ok reply v ∧
      parse reply = .ok ⟨p, r.rows⟩ ∧ r.rows.map Prod.fst = List.range' r.before.next r.page.reports.size ∧
      r.after.next ≤ p.next ∧ (r.page.terminal = none ∨ r.page.terminal = p.terminal) := by
  obtain ⟨w, query, reply, found, work, bound, codec, valid, exactRead, read, decoded, retained⟩ :=
    readback_iff.mp matched
  obtain ⟨attempt, source, _, rfl, ordinals, later, _, marker⟩ := Range.retained valid retained
  refine ⟨?_, w, query, reply, work, attempt, source, exactRead, read, decoded, ordinals, later, marker⟩
  apply Triple.error_of; unfold append; vcgen <;> simp_all [checked.mpr ⟨w, work, bound, codec, valid⟩]

end Top

namespace Early

open ReportMaterialization (observeJob)

local notation "Config" => PostgresAdmission.Identity.Config

/-- The actual guarded registration returned this key. The checkpoint
operation immediately following it appends only for an empty predecessor. -/
public def Recorded (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (page : Page) (item : SelectedIntent) (key : Key) (needed : Bool) (s t : World) : Prop :=
  ∃ v u, accept (ledger source writer c) (policy c rule) g (predecessor needed) page item.evidence s = .ok () v ∧
    ensure source c item v = .ok (.registered key) u ∧
    finish (ledger source writer c) (policy c rule) g (predecessor needed) page item.evidence u = .ok () t

public theorem confirmed {source : Tx} {c item key a b}
    (ok : confirm source c item a = .ok key b) :
    ensure source c item a = .ok (.registered key) b := by
  apply Triple.of_ok ok; unfold confirm; vcgen; grind

/-- An admitted child candidate has a confirmed receipt on the selected
intent, followed by exact first-row readback and retained enrollment. -/
public theorem delivered {source writer : Tx} {c rule render g} {id : JournalAuthority.Id}
    {route : Protected ε id} {a item child b}
    (ok : deliver source writer c rule render g route a = .ok (item, child) b) :
    ∃ work u observedPage v offer w page q needed x y p z,
      prepare source writer c rule g route a = .ok work u ∧
      Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source
        0 none 1 u = .ok (.ok observedPage) v ∧
      classify g rule render observedPage = .ok item ∧
      validateOffer c rule item v = .ok offer w ∧
      originalPage (ledger source writer c) (policy c rule) g observedPage item.evidence w = .ok page q ∧
      needsAppend source writer c rule g item page q = .ok needed x ∧
      Recorded source writer c rule g page item child.key needed x y ∧
      retained source writer c rule g page y = .ok (some p) z ∧
      child = ⟨child.key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
      PostgresAdmission.Identity.retain source writer c child
        ⟨.realization item, offer.id, offer.worker⟩ z = .ok () b := by
  apply Triple.of_ok ok; unfold deliver Delivery.deliverM; vcgen; subst_vars
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (‹(_, _) = (_, child)›)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (‹Option.isSome _ = true›)
  have hret := (‹retained source writer c rule g _ _ = EST.Out.ok _ _›); rw [hp] at hret
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ⟨_, _, ‹_›, confirmed ‹_›, ‹_›⟩, hret, rfl, ‹_›⟩

/-- Pair the original registered attempt with the protected endpoint,
selection and scoped checkpoint. A released grant remains readable. -/
public theorem prepared {source writer : Tx} {c rule g} {id : JournalAuthority.Id}
    {route : Protected ε id} {a work b}
    (ok : prepare source writer c rule g route a = .ok work b) :
    g.work = .ok work ∧
    ∃ endpoint item u scope request binding v pos,
      NamedEvaluationConsumer.Postgres.select #[.bound route] g.call g.assignment = .ok endpoint ∧
      PostgresAdmission.Identity.recover source writer c g.call a = .ok (some item) u ∧
      item.entry = .evaluation scope request binding work.attempt ∧
      verifySelections binding #[rule] = .ok () ∧
      (PostgresAdmission.Identity.port source writer c 1).check g.call u = .ok true v ∧
      cursor source writer c rule g v = .ok pos b := by
  apply Triple.of_ok ok; unfold prepare prepareAgainst; vcgen <;> try (first | grind | exfalso; grind)
  subst_vars; exact ⟨_, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, by grind, ‹_›, by unfold cursor; assumption⟩

/-- The checkpoint query on the source-bound ledger returned this
snapshot of the first ordinals. -/
public def Observed (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (count : Nat) (p : Position) (rows : Rows) (a b : World) : Prop :=
  ∃ sql reply, statement (policy c rule) g 0 count = .ok sql ∧
    ledger source writer c sql true a = .ok reply b ∧ parse reply = .ok ⟨p, rows⟩

/-- The readback after a receipt includes the original bytes at every
observed ordinal, with matching grant, source and producer coordinates. -/
public theorem observed {source writer : Tx} {c rule g page a p b}
    (ok : retained source writer c rule g page a = .ok (some p) b) :
    ∃ work, g.work = .ok work ∧ page.attempt = work.attempt ∧ page.source = work.source ∧
      page.start = 0 ∧ page.reports.size ≤ p.next ∧
      Observed source writer c rule g page.reports.size p
        (page.reports.toList.map fun row => (row.ordinal, row.report.2.toUTF8)) a b := by
  unfold retained at ok
  obtain ⟨w, sql, reply, rows, decoded, _, _, valid, formed, ran, parsed, matched⟩ := readback_iff.mp ok
  obtain ⟨attempt, binding, start, _, _, bound, _⟩ := Range.retained valid matched
  subst rows; simp only [Range.after, Nat.zero_add] at bound formed
  exact ⟨w, decoded, attempt, binding, start, bound, sql, reply, formed, ran, parsed⟩

end Early

namespace ManagedWarm

local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String

/-- An exact observation of the grant-bound row and its attribution,
followed by the immutable enrollment and the independent by-key answer. -/
public def Confirmed (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) (item : SelectedIntent) (child : Call) (s t : World) : Prop :=
  let read := PostgresAdmission.Identity.read l.destination.source l.destination.config
  ∃ work a sql reply snapshot page offer u v w x,
    prepare l g route s = .ok work a ∧
    latestStatement l.policy g = .ok sql ∧ l.tx sql true a = .ok reply u ∧
    parse reply = .ok snapshot ∧ lastPage work snapshot = .ok page ∧
    classify l render g page = .ok item ∧ Early.validateOffer l.destination.config l.rule item u = .ok offer v ∧
    child = proposal child.key offer ∧
    PostgresAdmission.Enrollment.recover (writer l) l.target child v = .ok (some (expected item offer)) w ∧
    PostgresEnrollment.lookup (PostgresAdmission.atKey read child) child.key none w =
      .ok (some (.realization item)) x ∧
    ∃ offers y, (PostgresEnrollment.Entry.realization item).offers l.target.limits x = .ok offers y ∧
      (∃ p ∈ offers, p.id = offer.id ∧ p.worker = offer.worker ∧ p.operation = child.operation ∧
        p.claimant = child.request.claimant ∧ p.descriptor = child.request.descriptor) ∧
      ∃ view z, l.target.binding.observe y = .ok view z ∧ l.target.binding.permitted view ∧
        l.target.binding.authorize z = .ok l.target.binding.expected t

/-- The retained proposal and current registration agree on exactly the
intent reconstructed from the evaluator checkpoint, at the requested key. -/
public theorem recovered {l : Link} {render g} {id : JournalAuthority.Id} {route : Protected ε id}
    {key s item child t}
    (ok : recover l render g route key s = .ok (item, child) t) :
    child.key = key ∧ child.request.expected = none ∧
    Confirmed l render g route item child s t := by
  apply Triple.of_ok ok; unfold recover check; vcgen <;> try (exfalso; grind)
  · exact (Prod.mk.inj ‹(item, proposal _ _) = (_, _)›).2 ▸ rfl
  · exact (Prod.mk.inj ‹(item, proposal _ _) = (_, _)›).2 ▸ rfl
  · subst_vars; obtain ⟨rfl, rfl⟩ := Prod.mk.inj ‹(item, proposal _ _) = (_, _)›
    obtain ⟨_, _, _, _, _, found, offers, _, exactOffer, observed, permitted, authorized⟩ := PostgresEnrollment.checked ‹_›
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl, ‹_›, found, _, _, offers, exactOffer, _, _, observed, permitted, authorized⟩

end ManagedWarm

namespace Scheduled

open ManagedWarm (Ledger Link)

local notation "Registry" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Run" => JobsetRunRegistry.Run ByteArray ByteArray

/-- A successful comparison used the exact scope and token and retained
the full registration. The source must authenticate its point lookup. -/
private theorem lookedUp {e : Ledger} {trigger s run t}
    (ok : lookup e trigger s = .ok run t) :
    run = trigger.run ∧ ∃ source u, registry e s = .ok source u ∧
      source.lookup trigger.scope.toUTF8 trigger.token u = .ok (some run) t := by
  apply Triple.of_ok ok; unfold lookup; vcgen; all_goals try (exfalso; grind)
  · subst_vars; rename_i r _ _; cases r
    rw [show trigger.run = ⟨trigger.run.request, trigger.run.binding, trigger.run.attempt⟩ from rfl]; simp_all
  · exact ⟨_, _, by assumption, by grind⟩

private theorem offered {l : ManagedWarm.Transfer grouped} {scope run s offer t}
    (ok : offerFor l scope run s = .ok offer t) :
    ∃ u, (PostgresEnrollment.Entry.evaluation scope.toUTF8 run.request run.binding run.attempt).offers
      l.evaluator.config.limits u = .ok #[offer] t := by
  apply Triple.of_ok ok; unfold offerFor; vcgen
  rename_i hlist heq htok; subst htok; rw [heq] at hlist
  have eq := Array.toList_inj.mp (show Array.toList _ = (#[offer]).toList from hlist)
  subst eq; exact ⟨_, by assumption⟩

/-- The caller cannot substitute a launch, generation or parent after
the trigger comparison. The exact registration is the expectation. -/
public theorem proposedAt {l : ManagedWarm.Transfer grouped} {trigger} {id : JournalAuthority.Id} {claimant}
    {s call original t} (ok : proposalAt l trigger id claimant s = .ok (call, original) t) :
    let run := trigger.run
    (call.request.claimant = claimant ∧ ∃ work, PostgresEnrollment.evaluationWork call = .ok work ∧
      work.authority = id.val ∧ work.authority = l.rule.authority ∧ work.profile = l.rule.profile) ∧
    (∃ u, lookup l.evaluator trigger s = .ok run u) ∧
    ∃ offer v w, original.entry.offers l.evaluator.config.limits v = .ok #[offer] w ∧
      call = ⟨⟨run.attempt.invocation, run.attempt.number⟩, offer.operation,
        ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
      original = ⟨.evaluation trigger.scope.toUTF8 run.request run.binding run.attempt,
        offer.id, offer.worker⟩ := by
  apply Triple.of_ok ok; unfold proposalAt; vcgen; all_goals try (exfalso; grind)
  · simp only [Bool.and_eq_true, beq_iff_eq] at *; grind
  · obtain ⟨hcall, _⟩ := Prod.mk.inj ‹(_, _) = (_, original)›
    simp only [Bool.and_eq_true, beq_iff_eq] at *; rw [← hcall]; exact ⟨_, ‹_›, by grind, by grind, by grind⟩
  · obtain ⟨same, _⟩ := lookedUp ‹_›; subst same; exact ⟨_, ‹_›⟩
  · obtain ⟨_, _⟩ := Prod.mk.inj ‹(_, _) = (_, original)›
    obtain ⟨same, _⟩ := lookedUp ‹_›; subst same; obtain ⟨_, seen⟩ := offered ‹_›; subst_vars; exact ⟨_, _, _, seen, rfl, rfl⟩

/-- The caller cannot substitute a launch, generation or parent after
the trigger comparison. The exact registration is the expectation. -/
public theorem proposed {l : ManagedWarm.Transfer grouped} {trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s call original t} (ok : proposal l trigger route s = .ok (call, original) t) :
    let run := trigger.run
    (∃ u, lookup l.evaluator trigger s = .ok run u) ∧
    ∃ offer v w, original.entry.offers l.evaluator.config.limits v = .ok #[offer] w ∧
      call = ⟨⟨run.attempt.invocation, run.attempt.number⟩, offer.operation,
        ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
      original = ⟨.evaluation trigger.scope.toUTF8 run.request run.binding run.attempt,
        offer.id, offer.worker⟩ :=
  (proposedAt ok).2

/-- A positive observation uses the exact proposal derived from this trigger,
the corresponding original winner and the independently retained enrollment. -/
public theorem observed {l : ManagedWarm.Transfer grouped} {trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s grant t} (ok : observe l trigger route s = .ok (some grant) t) :
    let e := l.evaluator
    let c := e.config
    grant.authority = id.val ∧ grant.assignment = 0 ∧
    ∃ original u view v, proposal l trigger route s = .ok (grant.call, original) u ∧
      ResourceReservedPostgres.Decision.read
        (PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c))
        c.pin c.pool c.limits grant.call .ordinary u = .ok view v ∧
      view.receipt = some (.recorded (.granted 0)) ∧
      view.winner.map (·.row.call) = some grant.call ∧
      PostgresAdmission.Identity.recover e.source e.writer c grant.call v = .ok (some original) t := by
  apply Triple.of_ok ok; unfold observe withDecision originalWinner; vcgen <;> try grind
  subst_vars; obtain ⟨rfl⟩ := Option.some.inj ‹_ = some grant›
  obtain ⟨receipt, winner, rfl⟩ := ‹_ ∧ _ ∧ item = some expected›
  exact ⟨_, _, _, _, ‹_›, ‹_›, receipt, winner, ‹_›⟩

/-- One successful delivery contains an observation and the managed transfer
for exactly that same grant and protected route. -/
public theorem delivered {l : Link} {render trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s result t} (ok : deliver l render trigger route s = .ok result t) :
    ∃ grant u, observe l trigger route s = .ok (some grant) u ∧
      ManagedWarm.deliver l render grant route u = .ok result t := by
  apply Triple.of_ok ok; unfold deliver; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩

end Scheduled

namespace ScheduledObservation

open NamedRealizationConsumer.Postgres

/-- The exact registered proposal, winning comparison and independently
retained enrollment on the evaluator history. -/
public def Granted (r : Reader) (trigger : Scheduled.Trigger) (g : Grant) (s t : World) : Prop :=
  let e := r.evaluator.bound
  let c := e.config
  g.authority = r.authority.val ∧ g.assignment = 0 ∧
    ∃ original u view v,
      Scheduled.proposalAt r.link trigger r.authority r.claimant s = .ok (g.call, original) u ∧
      ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits g.call .ordinary u = .ok view v ∧
      view.receipt = some (.recorded (.granted 0)) ∧ view.winner.map (·.row.call) = some g.call ∧
      PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary g.call v =
        .ok (some original) t

/-- A positive evaluation observation contains the first producer assignment. -/
public theorem granted {r trigger s g t} (ok : evaluation r trigger s = .ok (some g) t) :
    Granted r trigger g s t := by
  apply Triple.of_ok ok
  unfold evaluation Scheduled.withDecision historicalWinner Scheduled.originalWinner
  vcgen <;> try (exfalso; grind)
  subst_vars; obtain ⟨rfl⟩ := Option.some.inj ‹_ = some g›
  obtain ⟨receipt, winner, rfl⟩ := ‹_ ∧ _ ∧ item = some expected›
  exact ⟨rfl, rfl, _, _, _, _, ‹_›, ‹_›, receipt, winner, ‹_›⟩

/-- Ordered reads and classification underlying one displayed selection.
The last retained report determines the entire intent, including parent metadata,
and the destination confirms this exact call and selection by key. -/
public def Associated (r : Reader) (trigger : Scheduled.Trigger) (g : Grant)
    (item : SelectedIntent) (call : Call) (s t : World) : Prop :=
  ∃ u v rows w snapshot x work page offer y view,
    Granted r trigger g s u ∧ r.link.target.binding.verify u = .ok () v ∧
    r.children trigger v = .ok rows w ∧ rows.toList = [(item, call.key)] ∧
    r.checkpoint g w = .ok snapshot x ∧ g.work = .ok work ∧
    ManagedWarm.lastPage work snapshot = .ok page ∧
    ManagedWarm.classify r.link r.render g page = .ok item ∧
    Early.validateOffer r.destination.config r.rule item x = .ok offer y ∧
    call = ManagedWarm.proposal call.key offer ∧
    ManagedObservation.Confirmed r.results item call y view t

/-- A successful inspection with a child uses one exact registered
comparison on each history and never substitutes another report. -/
public theorem inspected {r trigger s g item call t}
    (ok : inspect r trigger s = .ok (some (g, some (item, call))) t) :
    Associated r trigger g item call s t := by
  apply Triple.of_ok ok; unfold inspect childCall; vcgen; all_goals try (exfalso; grind)
  rename_i hopt _; obtain ⟨hgeq, hpair⟩ := Prod.mk.inj (Option.some.inj hopt)
  obtain ⟨hiteq, hceq⟩ := Prod.mk.inj (Option.some.inj hpair); subst hgeq hiteq hceq; subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, granted ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl, ManagedObservation.observed ‹_›⟩

end ScheduledObservation

namespace Reconcile

variable {l : ManagedWarm.Link} {render : Render} {scope : String} {token : ByteArray}
  {placement : EvaluationEnrollment.Placement} {id : JournalAuthority.Id} {route : Protected ε id}
  {decode : ExecutionDecoder} {quiescent : Seal → IO Bool} {s t : World}

/-- Successful recovery of the original grant checks the trigger proposal,
its independent enrollment and a receipt that is either current or strictly
older than the winner. Neither grant needs to remain held. -/
public theorem original_granted {l : ManagedWarm.Transfer grouped} {trigger claimant grant}
    (ok : originalGrant l trigger id claimant s = .ok grant t) :
    let e := l.evaluator
    let c := e.config
    grant.assignment = 0 ∧ grant.authority = id.val ∧
    ∃ original u view v winner,
      Scheduled.proposalAt l trigger id claimant s = .ok (grant.call, original) u ∧
      ResourceReservedPostgres.Decision.read (Early.ledger e.source e.writer c) c.pin c.pool c.limits grant.call .ordinary u = .ok view v ∧
      PostgresAdmission.Identity.checkedEnrollment e.source e.writer c grant.call v = .ok (some original) t ∧
      view.receipt = some (.recorded (.granted 0)) ∧ view.winner = some winner ∧
      ((winner.row.call = grant.call ∧ winner.row.assignment = 0) ∨
        (winner.row.call.operation ≠ grant.call.operation ∧ 0 < winner.row.assignment)) := by
  apply Triple.of_ok ok; unfold originalGrant; vcgen <;> try (first | grind | exfalso; grind)
  subst_vars
  obtain ⟨hrec, henroll⟩ := (‹_ ∧ _ = some original›)
  obtain ⟨_, winner, _, state⟩ := ResourceReservedPostgres.Decision.granted (ResourceReservedPostgres.Decision.read_consistent ‹_›) hrec
  subst henroll; exact ⟨_, _, _, _, _, ‹_›, ‹_›, ‹_›, hrec, winner, state.imp (fun h => ⟨h.1, h.2.1.symm⟩) (fun h => ⟨h.1, h.2.1⟩)⟩

/-- Only an affirmative decision to use ordinary reconciliation reaches
the two admission and held rounds. Repair has no producer callback. -/
public theorem visit_success {sent}
    (ok : visit l render scope token placement route decode quiescent s = .ok sent t) :
    ∃ u, (needsRecovery l render scope token placement id s = .ok true u ∧
        recoverSelection l render scope token placement id u = .ok () t ∧ sent = true) ∨
      (needsRecovery l render scope token placement id s = .ok false u ∧
        runOnce l render scope token placement route decode quiescent u = .ok sent t) := by
  apply Triple.of_ok ok; unfold visit; vcgen <;> subst_vars
  · exact ⟨_, .inl ⟨‹_›, ‹_›, rfl⟩⟩
  · refine ⟨_, .inr ⟨?_, ‹_›⟩⟩; grind

end Reconcile

namespace ScheduledObservation

section GroupObservation

open NamedRealizationConsumer.Postgres
open ManagedWarm (GroupLink)

public theorem pinned {l link : GroupLink} {s t : World}
    (ok : verifiedGroup l s = .ok link t) :
    link.evaluator = l.evaluator ∧ link.destination.config = l.destination.config ∧
    link.route = l.route ∧ link.rule = l.rule := by
  apply Triple.of_ok ok; unfold verifiedGroup ManagedWarm.boundGroup; vcgen <;> grind

public theorem requested {e scope token placement trigger} {s t : World}
    (ok : Reconcile.triggerAt e scope token placement s = .ok trigger t) :
    trigger.scope = scope ∧ trigger.token = token := by
  apply Triple.of_ok ok; unfold Reconcile.triggerAt; vcgen <;> grind

end GroupObservation

end ScheduledObservation

namespace Roster

open Lean (toJson fromJson? Json)
local notation "Entry" => ByteArray × JobsetRunRegistry.Run ByteArray ByteArray

/-- A nonempty selection came from the actual bounded reply and advances
strictly without consuming a late arrival. -/
public theorem selected {after through rows row} (ok : select after through rows = .ok row) :
    row ∈ rows ∧ after < row.2.attempt.invocation ∧ row.2.attempt.invocation ≤ through := by
  unfold select at ok
  generalize h : boundedRegistrations _ _ _ _ _ _ _ = reply at ok
  cases reply with
  | error => contradiction
  | ok a =>
    rcases a with ⟨_ | ⟨x, _ | _⟩⟩ <;> try contradiction
    cases ok
    obtain ⟨mem, _, low, high⟩ := (boundedRegistrations_exact h).2.2.2.2.2.2 x |>.mp (by simp)
    exact ⟨mem, low, high⟩

/-- A configured traversal uses precisely the installed ledger and verifier.
The opaque policy prevents replacing either while retaining the cursor. -/
public theorem Config.traversal_policy (c : Config) :
    c.traversal.evaluator = c.link.evaluator ∧ c.traversal.verify = verify c := by
  simp [Config.traversal, Traversal.evaluator, Traversal.verify, Traversal.policy]

/-- The group traversal rechecks the entire ordered fleet, not just one worker. -/
public theorem Group.Config.traversal_policy (c : Group.Config) :
    c.traversal.evaluator = c.link.evaluator ∧ c.traversal.verify = Group.verify c := by
  simp [Group.Config.traversal, Traversal.evaluator, Traversal.verify, Traversal.policy]

/-- A returned comparison, including a loss, follows an actual visit of
the selected token with the reported outcome between two checks of that
full registration. It compares the observed cursor using that invocation
and retained cut. Trust the source to preserve its history between reads. -/
public theorem attempted {c : Traversal} {visit result} {s t : World}
    (ok : c.runOnce visit s = .ok (some result) t) :
    ∃ turn a b d e f, c.next s = .ok (some turn) a ∧
      Scheduled.lookup c.evaluator turn.trigger a = .ok turn.trigger.run b ∧
      (match result.outcome with
       | .ok value => visit turn.trigger.token b = .ok value d
       | .error cause => visit turn.trigger.token b = .error cause d) ∧
      c.verify d = .ok () e ∧
      Scheduled.lookup c.evaluator turn.trigger e = .ok turn.trigger.run f ∧
      result.invocation = turn.trigger.run.attempt.invocation ∧
      turn.saved.advance (c.marker (result.invocation, turn.through)) f =
        .ok result.advanced t := by
  apply Triple.of_ok ok; unfold Traversal.runOnce Traversal.attempt; vcgen
  all_goals try (exfalso; grind)
  all_goals
    rename_i hlook1 _ _ hvisit _ _ hver _ _ hlook2 _ _ hadv hsome _
    obtain ⟨rfl⟩ := Option.some.inj hsome; obtain ⟨_, _⟩ := Scheduled.lookedUp hlook1; obtain ⟨_, _⟩ := Scheduled.lookedUp hlook2
    subst_vars; exact ⟨_, _, _, _, _, _, ‹_›, hlook1, hvisit, hver, hlook2, rfl, hadv⟩

end Roster

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
