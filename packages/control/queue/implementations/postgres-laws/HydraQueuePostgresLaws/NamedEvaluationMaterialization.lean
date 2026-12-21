module

public import HydraQueuePostgres.NamedEvaluationMaterialization
public import HydraQueuePostgres.NamedEvaluationMaterialization.Early
public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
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
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraCompletionPostgresLaws.ResourceReserved.Decision

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

set_option experimental.vcgen true

open Hydra.WP Std.WP

local notation "Tx" => Hydra.Sql.Postgres.Transaction

section Top

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Hydra.Evaluator Checkpoint
open Lean (fromJson? Json)

variable {tx : Tx} {scope : Scope} {g : Grant} {r : Range} {s t : World}

private theorem checked :
    validate g r = .ok () ↔ ∃ w, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w := by
  unfold validate
  cases h : g.work <;> simp [Except.bind, Bind.bind]
  split <;> simp_all [and_assoc]; rfl

/-- A required preflight observed an affirmative response to the
grant-bound writer query. Skipping it performs no transaction. -/
public theorem preflight_checked {needed : Bool}
    (ok : preflight tx scope g needed s = .ok () t) :
    if needed then ∃ sql, writerStatement scope g = .ok sql ∧ tx sql false s = .ok "appendable" t
    else s = t := by
  apply Triple.of_ok ok
  unfold preflight
  vcgen
  · simp only [show needed = true by grind, ↓reduceIte]
    exact ⟨_, by assumption, by grind⟩
  · simp only [show needed = false by grind, Bool.false_eq_true, ↓reduceIte]
    grind

/-- A fresh or interrupted selection cannot proceed to registration on
a preflight alone. Its exact range and citation have an affirmative
writer acknowledgement after that check. SQL durability remains a
provider assumption. -/
public theorem accepted {p page citation}
    (ok : accept tx scope g (some p) page citation s = .ok () t) :
    ∃ u sql, preflight tx scope g true s = .ok () u ∧
      acceptStatement scope g ⟨p, page⟩ citation = .ok sql ∧ tx sql false u = .ok "accepted" t := by
  apply Triple.of_ok ok
  unfold accept
  vcgen
  refine ⟨_, _, by assumption, by assumption, ?_⟩
  grind

/-- A successful append requires the original producer coordinates and
a returned acknowledgement from the exact compare-and-append transaction.
Failed replies confer no evidence of rollback. -/
public theorem appended (ok : append tx scope g r s = .ok () t) :
    ∃ w sql, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      update scope g r = .ok sql ∧ tx sql false s = .ok "advanced" t := by
  apply Triple.of_ok ok
  unfold append
  vcgen
  obtain ⟨w, work, bound, codec, page⟩ := checked.mp (by assumption)
  refine ⟨w, _, work, bound, codec, page, by assumption, ?_⟩
  grind

/-- Exact comparison through the installed read-only action, including
the transaction's real IO states. A matching result may contain a newer
marker or later frontier. It names no writer. -/
public theorem readback_iff {p : Position} :
    readback tx scope g r s = .ok (some p) t ↔
    ∃ w sql reply found, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      statement scope g r.before.next r.after.next = .ok sql ∧ tx sql true s = .ok reply t ∧
      parse reply = .ok ⟨p, found⟩ ∧ r.matchesAt p found := by
  unfold readback
  constructor
  · intro ok
    apply Triple.of_ok ok
    vcgen
    obtain ⟨w, work, bound, codec, page⟩ := checked.mp (by assumption)
    subst_vars
    rcases observed with ⟨pos, found⟩
    have hpos : pos = p := by grind
    subst hpos
    exact ⟨w, sql, _, found, work, bound, codec, page, by assumption, by assumption, by assumption,
      by grind⟩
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
  apply Triple.error_of; unfold append
  vcgen <;> simp_all [checked.mpr ⟨w, work, bound, codec, valid⟩]

end Top

namespace Early

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open ReportMaterialization (observeJob)
open RealizationHandoff (SelectedIntent)

local notation "Config" => PostgresAdmission.Identity.Config
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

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
  obtain ⟨w, sql, reply, rows, decoded, _, _, valid, formed, ran, parsed, matched⟩ :=
    readback_iff.mp ok
  obtain ⟨attempt, binding, start, same, _, bound, _⟩ := Range.retained valid matched
  subst rows
  simp only [Range.after, Nat.zero_add] at bound formed
  exact ⟨w, decoded, attempt, binding, start, bound, sql, reply, formed, ran, parsed⟩

end Early

namespace ManagedWarm

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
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
  · subst_vars
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (item, proposal _ _) = (_, _))
    obtain ⟨_, _, _, _, _, found, offers, fresh, exactOffer, observed, permitted, authorized⟩ :=
      PostgresEnrollment.checked (by assumption)
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, rfl, by assumption,
      found, _, _, offers, exactOffer, _, _, observed, permitted, authorized⟩

end ManagedWarm

namespace Scheduled

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open ManagedWarm (Ledger Link)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Registry" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Run" => JobsetRunRegistry.Run ByteArray ByteArray

/-- A successful comparison used the exact scope and token and retained
the full registration. The source must authenticate its point lookup. -/
public theorem lookedUp {e : Ledger} {trigger s run t}
    (ok : lookup e trigger s = .ok run t) :
    run = trigger.run ∧ ∃ source u, registry e s = .ok source u ∧
      source.lookup trigger.scope.toUTF8 trigger.token u = .ok (some run) t := by
  apply Triple.of_ok ok
  unfold lookup
  vcgen
  all_goals try (exfalso; grind)
  · subst_vars
    rename_i r hfields _
    cases r
    rw [show trigger.run = ⟨trigger.run.request, trigger.run.binding, trigger.run.attempt⟩ from rfl]
    simp_all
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
  apply Triple.of_ok ok; unfold lookupPlacement; vcgen
  subst_vars
  obtain ⟨hrun, hreg⟩ := Prod.mk.inj (by assumption : (_, _) = (run, _))
  subst hrun hreg
  obtain ⟨text, h1, h2, h3⟩ := decodedPlacement (by assumption)
  exact ⟨_, _, text, _, by assumption, by assumption, h1, h2, h3, by assumption⟩

private theorem offered {l : ManagedWarm.Transfer grouped} {scope run s offer t}
    (ok : offerFor l scope run s = .ok offer t) :
    ∃ u, (PostgresEnrollment.Entry.evaluation scope.toUTF8 run.request run.binding run.attempt).offers
      l.evaluator.config.limits u = .ok #[offer] t := by
  apply Triple.of_ok ok
  unfold offerFor
  vcgen
  rename_i hlist heq htok
  subst htok
  rw [heq] at hlist
  have eq := Array.toList_inj.mp (hlist : offers.toList = (#[_]).toList)
  subst eq
  exact ⟨_, by assumption⟩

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
  apply Triple.of_ok ok
  unfold proposalAt
  vcgen
  all_goals try (exfalso; grind)
  · simp only [Bool.and_eq_true, beq_iff_eq] at *
    grind
  · obtain ⟨hcall, _⟩ := Prod.mk.inj (by assumption : (_, _) = (_, original))
    simp only [Bool.and_eq_true, beq_iff_eq] at *
    rw [← hcall]
    exact ⟨_, by assumption, by grind, by grind, by grind⟩
  · obtain ⟨same, _⟩ := lookedUp (by assumption)
    subst same
    exact ⟨_, by assumption⟩
  · obtain ⟨_, _⟩ := Prod.mk.inj (by assumption : (_, _) = (_, original))
    obtain ⟨same, _⟩ := lookedUp (by assumption)
    subst same
    obtain ⟨_, seen⟩ := offered (by assumption)
    subst_vars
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
  apply Triple.of_ok ok
  unfold observe
  vcgen
  all_goals try (exfalso; grind)
  · grind
  · grind
  · subst_vars
    rename_i hrecov hcond hgrant
    obtain ⟨rfl⟩ := Option.some.inj hgrant
    obtain ⟨hrec, hwin, rfl⟩ := hcond
    exact ⟨_, _, _, _, by assumption, by assumption, hrec, hwin, hrecov⟩

/-- One successful delivery contains an observation and the managed transfer
for exactly that same grant and protected route. -/
public theorem delivered {l : Link} {render trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s result t} (ok : deliver l render trigger route s = .ok result t) :
    ∃ grant u, observe l trigger route s = .ok (some grant) u ∧
      ManagedWarm.deliver l render grant route u = .ok result t := by
  apply Triple.of_ok ok; unfold deliver; vcgen; subst_vars; exact ⟨_, _, by assumption, by assumption⟩

end Scheduled

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
