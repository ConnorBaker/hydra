module

public import HydraQueuePostgres.NamedEvaluationMaterialization
public import HydraQueuePostgres.NamedEvaluationMaterialization.Early
public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import HydraQueue.NamedEvaluationMaterialization.Codec
public import HydraEvaluation.IetsJournal.Reader
public import HydraCompletionPostgres.ResourceReserved.HeldPage
public import HydraCompletionPostgres.ResourceReserved.Decision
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
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.Enrollment
import all HydraQueuePostgres.Cursor
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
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

/-- A required preflight observed an affirmative response to the
grant-bound writer query. Skipping it performs no transaction. -/
public theorem preflight_checked {needed : Bool}
    (ok : preflight tx scope g needed s = .ok () t) :
    if needed then ∃ sql, writerStatement scope g = .ok sql ∧ tx sql false s = .ok "appendable" t
    else s = t := by
  apply Triple.of_ok ok; unfold preflight; vcgen
  · simp only [show needed = true by grind, ↓reduceIte]; exact ⟨_, by assumption, by grind⟩
  · simp only [show needed = false by grind, Bool.false_eq_true, ↓reduceIte]; grind

/-- A fresh or interrupted selection cannot proceed to registration on
a preflight alone. Its exact range and citation have an affirmative
writer acknowledgement after that check. SQL durability remains a
provider assumption. -/
public theorem accepted {p page citation}
    (ok : accept tx scope g (some p) page citation s = .ok () t) :
    ∃ u sql, preflight tx scope g true s = .ok () u ∧
      acceptStatement scope g ⟨p, page⟩ citation = .ok sql ∧ tx sql false u = .ok "accepted" t := by
  apply Triple.of_ok ok; unfold accept; vcgen; exact ⟨_, _, by assumption, by assumption, by grind⟩

/-- A successful append requires the original producer coordinates and
a returned acknowledgement from the exact compare-and-append transaction.
Failed replies confer no evidence of rollback. -/
public theorem appended (ok : append tx scope g r s = .ok () t) :
    ∃ w sql, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      update scope g r = .ok sql ∧ tx sql false s = .ok "advanced" t := by
  apply Triple.of_ok ok; unfold append; vcgen
  obtain ⟨w, work, bound, codec, page⟩ := checked.mp (by assumption)
  exact ⟨w, _, work, bound, codec, page, by assumption, by grind⟩

/-- Exact comparison through the installed read-only action, including
the transaction's real IO states. A matching result may contain a newer
marker or later frontier. It names no writer. -/
public theorem readback_iff {p : Position} :
    readback tx scope g r s = .ok (some p) t ↔
    ∃ w sql reply found, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      statement scope g r.before.next r.after.next = .ok sql ∧ tx sql true s = .ok reply t ∧
      parse reply = .ok ⟨p, found⟩ ∧ r.matchesAt p found := by
  unfold readback; constructor
  · intro ok; apply Triple.of_ok ok; vcgen
    obtain ⟨w, work, bound, codec, page⟩ := checked.mp (by assumption)
    subst_vars; rcases observed with ⟨pos, found⟩; obtain rfl : pos = p := by grind
    exact ⟨w, sql, _, found, work, bound, codec, page, by assumption, by assumption, by assumption, by grind⟩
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
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (_, child))
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (by assumption : Option.isSome _ = true)
  have hret := (by assumption : retained source writer c rule g _ _ = EST.Out.ok _ _)
  rw [hp] at hret
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption, ⟨_, _, by assumption, confirmed (by assumption), by assumption⟩,
    hret, rfl, by assumption⟩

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
  apply Triple.of_ok ok; unfold prepare prepareAgainst; vcgen <;> try (exfalso; grind)
  · grind
  · subst_vars; exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by grind,
      by assumption, by unfold cursor; assumption⟩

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
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (item, proposal _ _) = (_, _)); rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (item, proposal _ _) = (_, _)); rfl
  · subst_vars; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (item, proposal _ _) = (_, _))
    obtain ⟨_, _, _, _, _, found, offers, _, exactOffer, observed, permitted, authorized⟩ :=
      PostgresEnrollment.checked (by assumption)
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, rfl, by assumption,
      found, _, _, offers, exactOffer, _, _, observed, permitted, authorized⟩

end ManagedWarm

namespace Scheduled

open ManagedWarm (Ledger Link)

local notation "Registry" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Run" => JobsetRunRegistry.Run ByteArray ByteArray

/-- A successful comparison used the exact scope and token and retained
the full registration. The source must authenticate its point lookup. -/
public theorem lookedUp {e : Ledger} {trigger s run t}
    (ok : lookup e trigger s = .ok run t) :
    run = trigger.run ∧ ∃ source u, registry e s = .ok source u ∧
      source.lookup trigger.scope.toUTF8 trigger.token u = .ok (some run) t := by
  apply Triple.of_ok ok; unfold lookup; vcgen; all_goals try (exfalso; grind)
  · subst_vars; rename_i r _ _; cases r
    rw [show trigger.run = ⟨trigger.run.request, trigger.run.binding, trigger.run.attempt⟩ from rfl]; simp_all
  · exact ⟨_, _, by assumption, by grind⟩

/-- A successful placement binding decode recovered UTF-8 text, JSON and a single placement. -/
public theorem decodedPlacement {binding : ByteArray} {json enrolled}
    (ok : decodePlacement binding = .ok (json, enrolled)) :
    ∃ text, String.fromUTF8? binding = some text ∧ Lean.Json.parse text = .ok json ∧
      EvaluationEnrollment.Schedule.decode json = .ok (.single enrolled) := by
  unfold decodePlacement at ok; dsimp only [Bind.bind, Except.bind] at ok
  repeat' first | split at ok | contradiction
  cases ok; exact ⟨_, by assumption, by assumption, by assumption⟩

/-- A successful placement lookup checked the exact trigger, decoded its single
placement and matched it against the requested placement. -/
public theorem lookedUpPlacement {e : Ledger} {scope : String} {token : ByteArray}
    {placement : EvaluationEnrollment.Placement} {s run registration t}
    (ok : lookupPlacement e scope token placement s = .ok (run, registration) t) :
    ∃ reg u text enrolled,
      registry e s = .ok reg u ∧
      reg.lookup scope.toUTF8 token u = .ok (some run) t ∧
      String.fromUTF8? run.binding = some text ∧ Lean.Json.parse text = .ok registration ∧
      EvaluationEnrollment.Schedule.decode registration = .ok (.single enrolled) ∧
      (Lean.toJson enrolled == Lean.toJson placement) = true := by
  apply Triple.of_ok ok; unfold lookupPlacement; vcgen; subst_vars
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (run, _))
  obtain ⟨text, h1, h2, h3⟩ := decodedPlacement (by assumption)
  exact ⟨_, _, text, _, by assumption, by assumption, h1, h2, h3, by assumption⟩

private theorem offered {l : ManagedWarm.Transfer grouped} {scope run s offer t}
    (ok : offerFor l scope run s = .ok offer t) :
    ∃ u, (PostgresEnrollment.Entry.evaluation scope.toUTF8 run.request run.binding run.attempt).offers
      l.evaluator.config.limits u = .ok #[offer] t := by
  apply Triple.of_ok ok; unfold offerFor; vcgen
  rename_i hlist heq htok; subst htok; rw [heq] at hlist
  have eq := Array.toList_inj.mp (hlist : offers.toList = (#[_]).toList)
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
  · obtain ⟨hcall, _⟩ := Prod.mk.inj (by assumption : (_, _) = (_, original))
    simp only [Bool.and_eq_true, beq_iff_eq] at *; rw [← hcall]
    exact ⟨_, by assumption, by grind, by grind, by grind⟩
  · obtain ⟨same, _⟩ := lookedUp (by assumption); subst same; exact ⟨_, by assumption⟩
  · obtain ⟨_, _⟩ := Prod.mk.inj (by assumption : (_, _) = (_, original))
    obtain ⟨same, _⟩ := lookedUp (by assumption); subst same
    obtain ⟨_, seen⟩ := offered (by assumption); subst_vars
    exact ⟨_, _, _, seen, rfl, rfl⟩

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
  apply Triple.of_ok ok; unfold observe; vcgen; all_goals try (exfalso; grind)
  · grind
  · grind
  · subst_vars; rename_i hrecov hcond hgrant
    obtain ⟨rfl⟩ := Option.some.inj hgrant; obtain ⟨hrec, hwin, rfl⟩ := hcond
    exact ⟨_, _, _, _, by assumption, by assumption, hrec, hwin, hrecov⟩

/-- One successful delivery contains an observation and the managed transfer
for exactly that same grant and protected route. -/
public theorem delivered {l : Link} {render trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s result t} (ok : deliver l render trigger route s = .ok result t) :
    ∃ grant u, observe l trigger route s = .ok (some grant) u ∧
      ManagedWarm.deliver l render grant route u = .ok result t := by
  apply Triple.of_ok ok; unfold deliver; vcgen; subst_vars; exact ⟨_, _, by assumption, by assumption⟩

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
  unfold evaluation at ok; apply Triple.of_ReaderT_ok ok; unfold evaluationM; vcgen
  all_goals try (exfalso; grind)
  subst_vars; rename_i hsome; have hg := Option.some.inj hsome
  refine ⟨congrArg Grant.authority hg.symm, congrArg Grant.assignment hg.symm, ?_⟩
  rw [congrArg Grant.call hg.symm]
  exact ⟨_, _, _, _, by assumption, by assumption, by grind, by grind, by grind⟩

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
  unfold inspect at ok; apply Triple.of_ReaderT_ok ok; unfold inspectM childM; vcgen; all_goals try (exfalso; grind)
  rename_i hopt _; obtain ⟨hgeq, hpair⟩ := Prod.mk.inj (Option.some.inj hopt)
  obtain ⟨hiteq, hceq⟩ := Prod.mk.inj (Option.some.inj hpair); subst hgeq hiteq hceq; subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, granted (by assumption), by assumption, by assumption,
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption, rfl,
    ManagedObservation.observed (by assumption)⟩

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
  apply Triple.of_ok ok; unfold originalGrant; vcgen; all_goals try (exfalso; grind)
  all_goals subst_vars; try rfl
  obtain ⟨hrec, henroll⟩ := (by assumption : _ ∧ _ = some original)
  obtain ⟨_, winner, _, state⟩ := ResourceReservedPostgres.Decision.granted
    (ResourceReservedPostgres.Decision.read_consistent (by assumption)) hrec
  subst henroll
  exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, hrec, winner,
    state.imp (fun h => ⟨h.1, h.2.1.symm⟩) (fun h => ⟨h.1, h.2.1⟩)⟩

/-- Only an affirmative decision to use ordinary reconciliation reaches
the two admission and held rounds. Repair has no producer callback. -/
public theorem visit_success {sent}
    (ok : visit l render scope token placement route decode quiescent s = .ok sent t) :
    ∃ u, (needsRecovery l render scope token placement id s = .ok true u ∧
        recoverSelection l render scope token placement id u = .ok () t ∧ sent = true) ∨
      (needsRecovery l render scope token placement id s = .ok false u ∧
        runOnce l render scope token placement route decode quiescent u = .ok sent t) := by
  apply Triple.of_ok ok; unfold visit; vcgen <;> subst_vars
  · exact ⟨_, .inl ⟨by assumption, by assumption, rfl⟩⟩
  · refine ⟨_, .inr ⟨?_, by assumption⟩⟩; grind

/-- A failed recovery, including a competing completion that invalidated
the ticket, returns the same error and state without polling the route. -/
public theorem visit_interrupted {u cause}
    (needed : needsRecovery l render scope token placement id s = .ok true u)
    (failed : recoverSelection l render scope token placement id u = .error cause t) :
    visit l render scope token placement route decode quiescent s = .error cause t := by
  apply Triple.error_of; unfold visit; vcgen <;> simp_all

/-- Advancing without a child requires an unrelated row at the exact
frontier, an empty destination and a compatible prior answer. The
append is then acknowledged and the original range read back. -/
public def Advanced (l : ManagedWarm.Link) (grant : Grant) (work : Descriptor) (before : Position)
    (page : Page) (s t : World) : Prop :=
    ∃ row u first v x w p, page.reports.toList = [row] ∧ row.report.1.name ≠ l.rule.name ∧
      page.start = before.next ∧ ManagedWarm.inventory l work s = .ok #[] u ∧
      ManagedWarm.prior l grant work before row.report.1.name u = .ok first v ∧
      ManagedWarm.compatible grant work first row = .ok () ∧
      preflight l.tx l.policy grant true v = .ok () x ∧
      append l.tx l.policy grant ⟨before, page⟩ x = .ok () w ∧
      readback l.tx l.policy grant ⟨before, page⟩ w = .ok (some p) t

private theorem advanced {grant work before page}
    (ok : ManagedWarm.advance l grant work before page s = .ok () t) :
    Advanced l grant work before page s t := by
  apply Triple.of_ok ok; unfold ManagedWarm.advance
  rcases one : page.reports.toList with _ | ⟨row, _ | _⟩ <;> vcgen; subst_vars
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (by assumption : Option.isSome _ = true)
  have hrb := (by assumption : readback l.tx l.policy grant { before := before, page := page } _ = EST.Out.ok _ _)
  rw [hp] at hrb
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at *
  refine ⟨row, _, _, _, _, _, p, one, by grind, by grind, ?_, by with_reducible assumption,
    by with_reducible assumption, by with_reducible assumption, by with_reducible assumption, hrb⟩
  grind

/-- One visit reads a protected frontier and polls just one report.
Only an unrelated row can advance the cursor without selecting a child. -/
public def Visited (l : ManagedWarm.Link) (work : Descriptor) (grant : Grant)
    {id : JournalAuthority.Id} (route : Protected ε id) (selected : Option Page)
    (s t : World) : Prop :=
  ∃ sql reply snapshot u start page v,
    latestStatement l.policy grant = .ok sql ∧ l.tx sql true s = .ok reply u ∧
    parse reply = .ok snapshot ∧ ManagedWarm.resume l work snapshot = .ok start ∧
    Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source
      start snapshot.position.terminal 1 u = .ok (.ok page) v ∧
    match selected with
    | some result => result = page ∧ v = t
    | none => (page.reports.isEmpty ∧ page.terminal.isNone ∧ start = snapshot.position.next ∧ v = t) ∨
        Advanced l grant work snapshot.position page v t

private theorem visited {work grant selected}
    (ok : ManagedWarm.nextPage l work grant route s = .ok selected t) :
    Visited l work grant route selected s t := by
  apply Triple.of_ok ok; unfold ManagedWarm.nextPage; vcgen <;> try (exfalso; grind)
  all_goals subst_vars; refine ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, ?_⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at *; exact .inl ⟨by grind, by grind, by grind, by grind⟩
  · exact .inr (advanced (by assumption))
  · exact ⟨rfl, rfl⟩

/-- A transfer observes one selected page on the original route, checks the
managed offer, confirms its key, reads back the evaluator checkpoint and
retains that proposal on the destination. A retry can skip the append. -/
public def Transferred (l : ManagedWarm.Link) (render : Render) (grant : Grant)
    {id : JournalAuthority.Id} (route : Protected ε id) (item : SelectedIntent) (child : Call)
    (s t : World) : Prop :=
  let d := l.destination
  ∃ work u observedPage v offer w page q predecessor x b y z p a,
    ManagedWarm.prepare l grant route s = .ok work u ∧
    Visited l work grant route (some observedPage) u v ∧
    ManagedWarm.classify l render grant observedPage = .ok item ∧
    Early.validateOffer d.config l.rule item v = .ok offer w ∧
    originalPage l.tx l.policy grant observedPage item.evidence w = .ok page q ∧
    ManagedWarm.appendFrom l grant item page q = .ok predecessor x ∧
    accept l.tx l.policy grant predecessor page item.evidence x = .ok () b ∧
    Early.ensure d.source d.config item b = .ok (.registered child.key) y ∧
    finish l.tx l.policy grant predecessor page item.evidence y = .ok () z ∧
    readback l.tx l.policy grant ⟨⟨page.start, none⟩, {page with terminal := none}⟩ z = .ok (some p) a ∧
    child = ⟨child.key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
    PostgresAdmission.Identity.retainUsing .managedWarm d.source d.writer d.config child
      ⟨.realization item, offer.id, offer.worker⟩ a = .ok () t

/-- An idle open page or a retained unrelated row can leave the selected child pending. -/
public def Awaiting (l : ManagedWarm.Link) (grant : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) (s t : World) : Prop :=
  ∃ work u, ManagedWarm.prepare l grant route s = .ok work u ∧
    Visited l work grant route none u t

/-- A confirmed transfer has an exact registration receipt before any
append, followed by a comparison against the selected ordinal. -/
public theorem transfer {grant result}
    (ok : ManagedWarm.deliverIfReady l render grant route s = .ok result t) :
    match result with
    | none => Awaiting l grant route s t
    | some (item, child) => Transferred l render grant route item child s t := by
  apply Triple.of_ok ok; unfold ManagedWarm.deliverIfReady ManagedWarm.deliverTransfer Delivery.deliverM; vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (by assumption : Option.isSome _ = true)
    have hrb := (by assumption : readback l.tx l.policy grant _ _ = EST.Out.ok _ _); rw [hp] at hrb
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, p, _, by assumption, visited (by assumption),
      by assumption, by assumption, by assumption, by assumption, by assumption,
      Early.confirmed (by assumption), by assumption, hrb, rfl, by assumption⟩
  · obtain ⟨opt, hnext, _⟩ : ∃ opt : Option Page, ManagedWarm.nextPage l _ grant route _ = .ok opt _ ∧ (∀ page, opt = some page → False) :=
      ⟨_, by assumption, by assumption⟩
    cases opt with
    | none => exact ⟨_, _, by assumption, visited hnext⟩
    | some p => exact False.elim (by grind)

/-- Point lookup and enrollment use the exact trigger. The ordinary
admission and held visits that follow have the whole evaluator roster. -/
public def Rounds (l : ManagedWarm.Link) (trigger : Scheduled.Trigger)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (s t : World) : Prop :=
  let e := l.evaluator
  ∃ u registry v w text enrolled call x y,
    ScheduledObservation.verifyTransfer l s = .ok () u ∧
    Scheduled.registry e u = .ok registry v ∧
    registry.lookup trigger.scope.toUTF8 trigger.token v = .ok (some trigger.run) w ∧
    String.fromUTF8? trigger.run.binding = some text ∧
    (Lean.Json.parse text >>= EvaluationEnrollment.Schedule.decode) = .ok (.single enrolled) ∧
    (Lean.toJson enrolled == Lean.toJson placement) = true ∧
    Scheduled.enroll l trigger route w = .ok call x ∧
    PostgresAdmission.Identity.runOnce e.source e.writer e.config 8 "evaluation"
      (fun frame => pure frame.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause) x = .ok .stopped y ∧
    NamedEvaluationConsumer.Postgres.runOnce e.source e.writer e.config
      #[Endpoint.bound route] decode quiescent 8 y = .ok () t

private theorem uniqueOffer {limits binding attempt a b v w}
    (one : placements (.named limits) binding (some attempt) none s = .ok #[a] v)
    (two : placements (.named limits) binding (some attempt) none t = .ok #[b] w) : a = b := by
  apply Triple.of_ok one; unfold placements; vcgen
  · apply Triple.of_ok two; unfold placements; vcgen <;> grind
  · grind

/-- A later observation on this trigger cannot substitute a different
operation, claimant or descriptor. The same bytes decode to a single offer. -/
public theorem same_call {trigger call grant u v}
    (registered : Scheduled.enroll l trigger route s = .ok call t)
    (seen : Scheduled.observe l trigger route u = .ok (some grant) v) :
    grant.call = call := by
  apply Triple.of_ok registered; unfold Scheduled.enroll; vcgen; subst_vars
  obtain ⟨_, a, _, _, first, c, rfl⟩ := Scheduled.proposed (by assumption)
  obtain ⟨_, _, _, _, _, _, after, _⟩ := Scheduled.observed seen
  obtain ⟨_, b, _, _, second, d, heq⟩ := Scheduled.proposed after
  rw [heq] at second; dsimp only [PostgresEnrollment.Entry.offers] at first second
  rw [c, d, uniqueOffer first second]

/-- Without a grant this visit defers. A grant fixes the original
invocation and generation, even on a retry after release. -/
public def Result (l : ManagedWarm.Link) (render : Render) (trigger : Scheduled.Trigger)
    {id : JournalAuthority.Id} (route : Protected ε id) (sent : Bool) (s t : World) : Prop :=
  (sent = false ∧ Scheduled.observe l trigger route s = .ok none t) ∨
  ∃ grant u,
    Scheduled.observe l trigger route s = .ok (some grant) u ∧
    grant.authority = id.val ∧ grant.assignment = 0 ∧
    (∀ call a b, Scheduled.enroll l trigger route a = .ok call b → grant.call = call) ∧
    grant.call.key = ⟨trigger.run.attempt.invocation, trigger.run.attempt.number⟩ ∧
    if sent then ∃ item child, Transferred l render grant route item child u t
    else Awaiting l grant route u t

/-- Successful visits are ordered from the original point read through
both roster-wide rounds and the requested trigger's own grant observation. -/
public theorem reconciled {sent}
    (ok : runOnce l render scope token placement route decode quiescent s = .ok sent t) :
    ∃ run u, Rounds l ⟨scope, token, run⟩ placement route decode quiescent s u ∧
      Result l render ⟨scope, token, run⟩ route sent u t := by
  apply Triple.of_ok ok; unfold runOnce admitAndObserve; vcgen; all_goals try (exfalso; grind)
  all_goals
    subst_vars
    obtain ⟨_, _, _, _, hreg, hlook, hutf, hparse, hdec, heq⟩ := Scheduled.lookedUpPlacement (by assumption)
    refine ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, by assumption, hreg, hlook, hutf,
      by simp only [Bind.bind, Except.bind, hparse, hdec], heq, by assumption, by assumption, by assumption⟩, ?_⟩
  · obtain ⟨authority, assigned, _, _, _, _, proposed, _⟩ := Scheduled.observed (by assumption)
    obtain ⟨_, _, _, _, _, original, _⟩ := Scheduled.proposed proposed
    refine .inr ⟨_, _, by assumption, authority, assigned, fun _ _ _ h => same_call h (by assumption),
      congrArg (·.key) original, ?_⟩
    have hdel := (by assumption : ManagedWarm.deliverIfReady l render _ route _ = EST.Out.ok _ _)
    cases hres : (by assumption : Option (SelectedIntent × Call)) <;>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] <;>
      rw [hres] at hdel
    · exact transfer hdel
    · exact ⟨_, _, transfer hdel⟩
  · obtain ⟨opt, hobs, _⟩ : ∃ opt : Option Grant, Scheduled.observe l _ route _ = .ok opt _ ∧ (∀ g, opt = some g → False) :=
      ⟨_, by assumption, by assumption⟩
    cases opt with
    | none => exact .inl ⟨rfl, hobs⟩
    | some g => exact False.elim (by grind)

/-- When a seal is visible the managed gate checks the count and
continuity of the marker. Unless it observes the exact intent, it also
requires a successful outcome, an empty inventory and no earlier answer
for this name at the protected frontier. The selected ordinal may precede
the last report. -/
public def SealedAdmission (l : ManagedWarm.Link) (grant : Grant) (item : SelectedIntent)
    (page : Page) (marker : Journal.Terminal IetsJournal.TerminalOutcome)
    (before : Option Position) (s t : World) : Prop :=
    page.terminal = some marker ∧ page.start < marker.reportCount ∧
    ∃ work p u rows v w, grant.work = .ok work ∧
      position l.tx l.policy grant s = .ok p u ∧
      (p.terminal = none ∨ p.terminal = some marker) ∧
      ManagedWarm.inventory l work v = .ok rows w ∧
      ((p.next ≠ page.start ∧ u = v ∧ rows.any (fun pair => decide (pair.1 = item)) = true) ∨
        (p.next = page.start ∧ ManagedWarm.earlier l grant work p u = .ok none v ∧
          w = t ∧ before = some p ∧
          (rows.any (fun pair => decide (pair.1 = item)) = true ∨
            (rows = #[] ∧ marker.outcome = .completed))))

/-- A successful managed decision at a visible seal checks its bounds
and either recovers the original intent or permits fresh admission. -/
public theorem sealed_admission {grant item before marker} {page : Page}
    (sealed : page.terminal = some marker)
    (ok : ManagedWarm.appendFrom l grant item page s = .ok before t) :
    SealedAdmission l grant item page marker before s t := by
  apply Triple.of_ok ok; unfold ManagedWarm.appendFrom; vcgen; all_goals try (exfalso; grind)
  all_goals
    subst_vars; refine ⟨sealed, ?_⟩
    simp only [sealed, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
      decide_eq_true_eq, Option.all_some, Array.isEmpty_iff, beq_iff_eq] at *; subst_vars
    refine ⟨by grind, _, _, _, _, _, _, by with_reducible assumption, by with_reducible assumption, by grind,
      by with_reducible assumption, ?_⟩
  all_goals first
    | exact .inr ⟨by grind, by with_reducible assumption, by grind, by grind, by grind⟩
    | exact .inl ⟨by with_reducible assumption, rfl, by with_reducible assumption⟩

/-- For ordinary delivery, if the page already carries a seal, the registration check must find
the same intent before the command can confirm its key. An earlier open
read can race a later seal. -/
public theorem sealed_prior {tx state source c grant item needed} {page : Page}
    (sealed : page.terminal.isSome = true)
    (ok : Early.needsAppendUsing tx state source c grant item page s = .ok needed t) :
    ∃ u rows,
      PostgresRealizationRegistration.byAttemptUsing (PostgresAdmission.Identity.read source c)
        item.origin.attempt u = .ok rows t ∧
      rows.any (fun pair => decide (pair.1 = item)) = true := by
  apply Triple.of_ok ok; unfold Early.needsAppendUsing; vcgen; all_goals try (exfalso; grind)
  all_goals subst_vars; exact ⟨_, _, by assumption, by assumption⟩

section Group

open ManagedWarm (GroupLink)

/-- Exact registration and queue checks following a checkpoint repair. -/
public def RepairedGroup (l : GroupLink) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id)
    (s t : World) : Prop :=
  ∃ link a trigger b g x item key y rows z decision,
    verifiedGroup l s = .ok link a ∧
    triggerAt link.evaluator scope token placement a = .ok trigger b ∧
    originalGrant link trigger id placement.claimant b = .ok g x ∧
    g.assignment = 0 ∧ g.authority = id.val ∧
    restoreWith link render g (ManagedWarm.validateGroup link) x = .ok (item, key, ()) y ∧
    PostgresAdmission.Enrollment.RetainedGroup link.destination.writer
      link.destination.config link.rule item key rows y z ∧
    NamedRealizationConsumer.Postgres.ManagedObservation.Observed (link.destination.writer · true)
      link.destination.config link.route.history link.route.scope link.rule item key decision z t

/-- A completed checkpoint alone cannot yield success. Repair also needs
the exact group write receipt and the grouped observation for this child. -/
public theorem repairedGroup {l render scope token placement id s t}
    (ok : recoverGroup l render scope token placement id s = .ok () t) :
    RepairedGroup l render scope token placement id s t := by
  apply Triple.of_ok ok; unfold recoverGroup restoreGroup ManagedWarm.confirmGroup; vcgen; subst_vars
  have grant := original_granted (by assumption)
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, grant.1, grant.2.1,
    by assumption, PostgresAdmission.Enrollment.retainedGroup (by assumption),
    NamedRealizationConsumer.Postgres.ManagedObservation.observedGroup (by assumption)⟩

end Group

end Reconcile

namespace ScheduledObservation

section GroupObservation

open NamedRealizationConsumer.Postgres
open ManagedWarm (GroupLink)

private theorem occurrence {l : GroupLink} {g : Grant} {work item page render}
    (valid : g.work = .ok work)
    (last : ManagedWarm.lastPage work snapshot = .ok page)
    (ok : ManagedWarm.classify l render g page = .ok item) :
    item.origin.attempt = work.attempt := by
  unfold ManagedWarm.classify at ok
  cases picked : Early.classifyAt page.start g l.rule render page <;> rw [picked] at ok
  · contradiction
  simp only [bind, Except.bind] at ok
  split at ok; case h_2 => contradiction
  split at ok; · contradiction
  cases ok; unfold ManagedWarm.lastPage at last
  split at last; case h_2 => contradiction
  split at last; case isFalse => contradiction
  simp only [bind, Except.bind] at last
  split at last; · contradiction
  cases last; delta Early.classifyAt at picked; rw [valid] at picked; dsimp only [bind, Except.bind] at picked
  split at picked; case isFalse => contradiction
  conv at picked => lhs; whnf
  dsimp at picked; split at picked; case h_2 => contradiction
  rename_i _ report accepted
  have origin : report.attempt = work.attempt := by
    unfold ReportMaterialization.Core.selectRow at accepted
    repeat' split at accepted
    all_goals try contradiction
    all_goals simp only [reduceCtorEq, and_false, Except.ok.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at accepted
    obtain ⟨_, _, _, rfl⟩ := accepted; rfl
  repeat' first | contradiction | split at picked
  cases picked; exact origin

private theorem pinned {l link : GroupLink} {s t : World}
    (ok : verifiedGroup l s = .ok link t) :
    link.evaluator = l.evaluator ∧ link.destination.config = l.destination.config ∧
    link.route = l.route ∧ link.rule = l.rule := by
  apply Triple.of_ok ok; unfold verifiedGroup ManagedWarm.boundGroup; vcgen <;> grind

private theorem requested {e scope token placement trigger} {s t : World}
    (ok : Reconcile.triggerAt e scope token placement s = .ok trigger t) :
    trigger.scope = scope ∧ trigger.token = token := by
  apply Triple.of_ok ok; unfold Reconcile.triggerAt; vcgen <;> grind

/-- A grouped read with a selected child. The evaluator still has the
original winner at its decision read, independently of the hold. A later
read verifies the enrolled placement group for the very same selection. -/
public def GroupSelection (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id)
    (g : Grant) (item : SelectedIntent) (key : Key) (s t : World) : Prop :=
  let e := l.evaluator
  let c := e.config
  let tx := PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c)
  g.authority = id.val ∧ g.assignment = 0 ∧
  ∃ link a trigger b original u view v winner x work rows y snapshot z page decision,
    verifiedGroup l s = .ok link a ∧
    link.evaluator = e ∧ link.destination.config = l.destination.config ∧
    link.route = l.route ∧ link.rule = l.rule ∧
    Reconcile.triggerAt e scope token placement a = .ok trigger b ∧
    trigger.scope = scope ∧ trigger.token = token ∧
    Scheduled.proposalAt link trigger id placement.claimant b = .ok (g.call, original) u ∧
    g.call.key = ⟨trigger.run.attempt.invocation, trigger.run.attempt.number⟩ ∧
    g.call.request.claimant = placement.claimant ∧
    ResourceReservedPostgres.Decision.read tx c.pin c.pool c.limits g.call .ordinary u = .ok view v ∧
    view.receipt = some (.recorded (.granted 0)) ∧ view.winner = some winner ∧
    winner.row.call = g.call ∧ winner.row.assignment = 0 ∧ view.charged = some winner.held ∧
    PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary g.call v = .ok (some original) x ∧
    g.work = .ok work ∧ work.attempt = trigger.run.attempt ∧
    item.origin.attempt = trigger.run.attempt ∧
    ManagedWarm.inventory link work x = .ok rows y ∧ rows.toList = [(item, key)] ∧
    selectionStatus tx link.policy g y = .ok (false, snapshot) z ∧
    ManagedWarm.lastPage work snapshot = .ok page ∧ ManagedWarm.classify link render g page = .ok item ∧
    ManagedObservation.Observed (link.destination.writer · true) link.destination.config
      link.route.history link.route.scope link.rule item key decision z t

/-- Invert the actual read used after coordinator replacement. An old
receipt alone does not identify the evaluator's current winner. -/
public theorem inspectedGroup {l render scope token placement id g item key s t}
    (ok : inspectGroup l render scope token placement id s = .ok (some (g, some (item, key))) t) :
    GroupSelection l render scope token placement id g item key s t := by
  have hobs :
      ∃ link a trigger b call original u view v x work rows y snapshot z page decision,
        g = ⟨call, 0, id.val⟩ ∧ verifiedGroup l s = .ok link a ∧
        Reconcile.triggerAt link.evaluator scope token placement a = .ok trigger b ∧
        Scheduled.proposalAt link trigger id placement.claimant b = .ok (call, original) u ∧
        ResourceReservedPostgres.Decision.read (PostgresAdmission.Identity.ledger link.evaluator.writer
            (PostgresAdmission.Identity.scope link.evaluator.source link.evaluator.writer link.evaluator.config))
          link.evaluator.config.pin link.evaluator.config.pool link.evaluator.config.limits call .ordinary u = .ok view v ∧
        view.winner ≠ none ∧
        PostgresAdmission.Identity.observeEnrollment link.evaluator.source link.evaluator.writer
          link.evaluator.config .ordinary call v = .ok (some original) x ∧
        view.receipt = some (.recorded (.granted 0)) ∧ view.winner.map (·.row.call) = some call ∧
        g.work = .ok work ∧ ManagedWarm.inventory link work x = .ok rows y ∧
        selectionStatus (PostgresAdmission.Identity.ledger link.evaluator.writer
            (PostgresAdmission.Identity.scope link.evaluator.source link.evaluator.writer link.evaluator.config))
          link.policy g y = .ok (false, snapshot) z ∧
        rows.toList = [(item, key)] ∧ ManagedWarm.lastPage work snapshot = .ok page ∧
        ManagedWarm.classify link render g page = .ok item ∧
        ManagedObservation.observe (link.destination.writer · true) link.destination.config
          link.route.history link.route.scope link.rule item key z = .ok decision t := by
    apply Triple.of_ok ok; unfold inspectGroup; vcgen; all_goals try (exfalso; grind)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at *
    rename_i hopt _ hcond
    obtain ⟨hgeq, hpair⟩ := Prod.mk.inj (Option.some.inj hopt)
    obtain ⟨hiteq, hceq⟩ := Prod.mk.inj (Option.some.inj hpair)
    obtain ⟨rfl, rfl⟩ := hcond
    obtain ⟨hrec, hmap, hsaved⟩ := (by assumption :
      _ = some (GrantRecovery.Result.recorded (GrantRecovery.Receipt.granted 0)) ∧
      Option.map (fun x : ResourceReservedPostgres.Decision.Grant => x.row.call) _ = some _ ∧ _ = some _)
    subst hgeq hiteq hceq hsaved; subst_vars
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by assumption, by assumption,
      by assumption, by assumption, by grind, by assumption, hrec, hmap, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, by assumption⟩
  rcases hobs with ⟨link, a, trigger, b, call, original, u, view, v, x, work, rows, y, snapshot, z,
    page, decision, hg, checked, found, proposed, read, hwin, enrolled, hrec, hmap, valid, inventory,
    status, registered, lastPage, classification, observed⟩
  subst hg
  obtain ⟨evaluator, config, route, rule⟩ := pinned checked
  obtain ⟨jobset, requestedToken⟩ := requested found
  obtain ⟨⟨claimant, enrolledWork, identified, _⟩, _, _, _, _, _, offer, _⟩ := Scheduled.proposedAt proposed
  have parent : call.key = ⟨trigger.run.attempt.invocation, trigger.run.attempt.number⟩ := by rw [offer]
  obtain ⟨winner, current, _, same | stale⟩ := ResourceReservedPostgres.Decision.granted
    (ResourceReservedPostgres.Decision.read_consistent read) hrec
  case inr => rw [current, Option.map_some] at hmap; exact (stale.1 (congrArg (·.operation) (Option.some.inj hmap))).elim
  obtain ⟨interpreted, _, _, _, _, invocation, number⟩ := PostgresEnrollment.identified identified
  have sameWork : enrolledWork = work := Except.ok.inj (interpreted.symm.trans (Grant.original valid).1)
  rw [sameWork, parent] at invocation number
  have attempt : work.attempt = trigger.run.attempt := congrArg₂ Journal.Attempt.mk invocation number
  rw [evaluator] at found read enrolled status
  have cited := (occurrence valid lastPage classification).trans attempt
  exact ⟨rfl, rfl, link, a, trigger, b, original, u, view, v, winner, x, work, rows, y, snapshot, z,
    page, decision, checked, evaluator, config, route, rule, found, jobset, requestedToken, proposed,
    parent, claimant, read, hrec, current, same.1, same.2.1.symm, same.2.2, enrolled, valid, attempt,
    cited, inventory, registered, status, lastPage, classification, ManagedObservation.observedGroup observed⟩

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

/-- The callback's turn uses this jobset's registry and a width-one read.
The selected invocation equals the minimum reported by that statement.
Trust the scoped snapshot and the independent minimum observation. -/
public theorem next_selected {c turn} {s t : World}
    (ok : next c s = .ok (some turn) t) :
    ∃ source u a b d after rows,
      verify c s = .ok () u ∧
      PostgresCursor.observe c.link.evaluator.writer (cursor c) u = .ok turn.saved a ∧
      Scheduled.registry c.link.evaluator a = .ok source b ∧
      interval c turn.saved source b = .ok (after, turn.through) d ∧
      PostgresJobsetRunRegistry.firstThroughUsing
        (PostgresAdmission.Identity.read c.link.evaluator.source c.link.evaluator.config)
        c.scope.toUTF8 after turn.through c.link.evaluator.config.allocation d =
          .ok (turn.trigger.run.attempt.invocation, rows) t ∧
      turn.trigger.scope = c.scope ∧
      (turn.trigger.token, turn.trigger.run) ∈ rows ∧
      after < turn.trigger.run.attempt.invocation ∧
      turn.trigger.run.attempt.invocation ≤ turn.through := by
  apply Triple.of_ok ok; unfold next Traversal.next; vcgen; all_goals try (exfalso; grind)
  subst_vars; rename_i hsel hsome hfirst; obtain ⟨rfl⟩ := Option.some.inj hsome
  exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, hfirst, rfl, selected hsel⟩

/-- A returned comparison, including a loss, follows an actual visit of
the selected token with the reported outcome between two checks of that
full registration. It compares the observed cursor using that invocation
and retained cut. Trust the source to preserve its history between reads. -/
public theorem attempted {c visit result} {s t : World}
    (ok : runOnce c visit s = .ok (some result) t) :
    ∃ turn a b d e f, next c s = .ok (some turn) a ∧
      Scheduled.lookup c.link.evaluator turn.trigger a = .ok turn.trigger.run b ∧
      (match result.outcome with
       | .ok value => visit turn.trigger.token b = .ok value d
       | .error cause => visit turn.trigger.token b = .error cause d) ∧
      verify c d = .ok () e ∧
      Scheduled.lookup c.link.evaluator turn.trigger e = .ok turn.trigger.run f ∧
      result.invocation = turn.trigger.run.attempt.invocation ∧
      turn.saved.advance (marker c (result.invocation, turn.through)) f =
        .ok result.advanced t := by
  apply Triple.of_ok ok; unfold runOnce Traversal.runOnce Traversal.attempt; vcgen
  all_goals try (exfalso; grind)
  all_goals
    rename_i hlook1 _ _ hvisit _ _ hver _ _ hlook2 _ hadv hsome _
    obtain ⟨rfl⟩ := Option.some.inj hsome
    obtain ⟨_, _⟩ := Scheduled.lookedUp hlook1
    obtain ⟨_, _⟩ := Scheduled.lookedUp hlook2
    subst_vars; exact ⟨_, _, _, _, _, _, by assumption, hlook1, hvisit, hver, hlook2, rfl, hadv⟩

/-- A new traversal with no saved marker starts before all positive keys. -/
public theorem interval_initial {c source after through} {saved : WindowCursor} {s t : World}
    (empty : saved.after = none)
    (ran : interval c saved source s = .ok (after, through) t) :
    after = 0 := by
  apply Triple.of_ok ran; unfold interval Traversal.interval; rw [empty]; vcgen <;> simp_all [registrationBounds, freshCut]

/-- A valid nonempty cursor retains its exclusive lower key and inclusive
cut until completion. Only a completed marker can reopen from zero. -/
public theorem interval_saved {c source raw after through} {saved : WindowCursor} {s t : World}
    (present : saved.after = some raw)
    (ran : interval c saved source s = .ok (after, through) t) :
    ∃ previous cut, raw = marker c (previous, cut) ∧
      ((previous < cut ∧ after = previous ∧ through = cut ∧ s = t) ∨
        (previous = cut ∧ after = 0 ∧ cut ≤ through)) := by
  have decode_valid : ∀ (previous cut : UInt64), (traversal c).decode raw = .ok (previous, cut) →
      marker c (previous, cut) = raw ∧ 0 < previous ∧ previous ≤ cut := by
    intro previous cut decoded; unfold Traversal.decode at decoded
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at decoded
    repeat' first | split at decoded | contradiction
    simp_all [marker]
  apply Triple.of_ok ran; unfold interval Traversal.interval; rw [present]; vcgen
  all_goals try (exfalso; grind)
  · rename_i a b hdec' hfc _ _ _ hlt _ _
    have ⟨_, hpos, _⟩ := decode_valid a b hdec'
    simp only [registrationBounds, hfc, ↓reduceIte] at hlt; exact absurd hpos (by grind)
  · rename_i a b hdec' hfc _ _ _ _ _ _ hlt hres _
    obtain ⟨same, hpos, hle⟩ := decode_valid a b hdec'
    have hne0 : b ≠ 0 := fun h => by subst h; exact UInt64.not_lt.mpr hle hpos
    simp only [freshCut, Bool.or_eq_true, beq_iff_eq, hne0, false_or] at hfc
    simp only [registrationBounds, freshCut, hfc, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hres hlt
    exact ⟨a, b, same.symm, .inr ⟨hfc, by grind, UInt64.not_lt.mp (by grind)⟩⟩
  · rename_i a b hdec' hfc _ hres hst
    obtain ⟨same, _, hle⟩ := decode_valid a b hdec'
    have hne : a ≠ b := fun h => by simp [freshCut, h] at hfc
    dsimp only [registrationBounds] at hres; simp only [Bool.eq_false_iff.mpr hfc] at hres
    exact ⟨a, b, same.symm, .inl ⟨UInt64.lt_of_le_of_ne hle hne, by grind, by grind, hst⟩⟩

/-- The actual callback on the selected token returned or raised an error.
Neither outcome establishes that the transfer completed. -/
public def Visited (visit : ByteArray → IO Bool) (token : ByteArray) (b d : World)
    (outcome : Except IO.Error Bool) : Prop :=
  match outcome with
  | .ok value => visit token b = .ok value d
  | .error cause => visit token b = .error cause d

/-- After selection and both protected point checks, the comparison uses
the observed revision and the selected invocation and cut. The same callback
precedes either an acknowledged advance or a transaction error. The latter
requires independent evidence of commit to count as a winning comparison. -/
public theorem comparison {c : Config} {visit : ByteArray → IO Bool} {turn : Turn}
    {s a b e f : World}
    (seen : next c s = .ok (some turn) a)
    (pre : Scheduled.lookup c.link.evaluator turn.trigger a = .ok turn.trigger.run b)
    (checked : verify c ((visit turn.trigger.token).toBaseIO b).state = .ok () e)
    (post : Scheduled.lookup c.link.evaluator turn.trigger e = .ok turn.trigger.run f) :
    let n := turn.trigger.run.attempt.invocation
    let tx := c.link.evaluator.writer
    ∃ source u v x y after rows query reply revision outcome d,
      verify c s = .ok () u ∧
      PostgresCursor.observe tx (cursor c) u = .ok turn.saved v ∧
      PostgresCursor.statement (cursor c) = .ok query ∧ tx query true u = .ok reply v ∧
      PostgresCursor.snapshot (cursor c) reply = .ok (revision, turn.saved.after) ∧
      Scheduled.registry c.link.evaluator v = .ok source x ∧
      interval c turn.saved source x = .ok (after, turn.through) y ∧
      PostgresJobsetRunRegistry.firstThroughUsing
        (PostgresAdmission.Identity.read c.link.evaluator.source c.link.evaluator.config)
        c.scope.toUTF8 after turn.through c.link.evaluator.config.allocation y = .ok (n, rows) a ∧
      turn.trigger.scope = c.scope ∧ (turn.trigger.token, turn.trigger.run) ∈ rows ∧
      after < n ∧ n ≤ turn.through ∧
      Visited visit turn.trigger.token b d outcome ∧ verify c d = .ok () e ∧
      ∀ sql, PostgresCursor.update (cursor c) revision turn.saved.after
          (marker c (n, turn.through)) = .ok sql →
        ∀ t, (tx sql false f = .ok "advanced" t →
              runOnce c visit s = .ok (some ⟨n, outcome, true⟩) t) ∧
          ∀ cause, tx sql false f = .error cause t → runOnce c visit s = .error cause t := by
  obtain ⟨source, u, v, x, y, after, rows, verified, observed, opened, intervalOk, page, scope, member, low, high⟩ :=
    next_selected seen
  obtain ⟨query, reply, revision, statement, requested, snapshot, advance⟩ := PostgresCursor.observed observed
  let result := (visit turn.trigger.token).toBaseIO b
  refine ⟨source, u, v, x, y, after, rows, query, reply, revision, result.val, result.state,
    verified, observed, statement, requested, snapshot, opened, intervalOk, page, scope, member, low, high, ?_, checked, ?_⟩
  · cases hvis : visit turn.trigger.token b <;> simp [Visited, result, EIO.toBaseIO_eq, hvis]
  intro sql formed t
  unfold runOnce Traversal.runOnce Traversal.attempt; dsimp only [traversal]
  unfold next at seen; dsimp only [traversal] at seen; unfold marker at formed; dsimp only [traversal] at formed
  have called : (liftM (visit turn.trigger.token).toBaseIO : IO _) b = .ok result.val result.state := EIO.lift_BaseIO_eq _ _
  constructor
  · intro won
    have hadv : turn.saved.advance ((traversal c).marker (turn.trigger.run.attempt.invocation, turn.through)) f = .ok true t := by
      dsimp only [traversal]; rw [advance]; apply Triple.ok_of; unfold PostgresCursor.advance; vcgen <;> simp_all [PostgresCursor.answer]
    dsimp only [traversal] at hadv
    rw [EIO.bind_of_ok _ seen]; dsimp only; simp only [bind_assoc]
    rw [EIO.bind_of_ok _ pre, EIO.bind_of_ok _ called, EIO.bind_of_ok _ checked,
      EIO.bind_of_ok _ post, EIO.bind_of_ok _ hadv, pure_bind, EIO.pure_eq]
  · intro cause lost
    rw [EIO.bind_of_ok _ seen]; dsimp only; refine EIO.bind_of_error _ ?_
    rw [EIO.bind_of_ok _ pre, EIO.bind_of_ok _ called, EIO.bind_of_ok _ checked, EIO.bind_of_ok _ post, advance]
    exact EIO.bind_of_error _ (PostgresCursor.interrupted formed lost)

end Roster

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
