module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraRegistryPostgres.RealizationRegistration
public import HydraWorker.ReservationScope.Core
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.Enrollment
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueue.DurableQueue.EnrollmentPlacements
import all HydraQueue.ReportMaterialization.Core
import all HydraCompletionPostgres.ResourceReserved
public import HydraQueuePostgresLaws.Enrollment
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.WP Std.WP

set_option experimental.vcgen true

namespace ScheduledObservation

section ScheduledObservation

open Hydra.Completion Hydra.Evaluator DurableQueue Checkpoint
open RealizationHandoff (SelectedIntent)
open NamedRealizationConsumer.Postgres

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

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
  unfold evaluation at ok
  apply Triple.of_ReaderT_ok ok
  unfold evaluationM
  vcgen
  all_goals try (exfalso; grind)
  subst_vars
  rename_i hsome
  have hg := Option.some.inj hsome
  have hauth : g.authority = r.authority.val := congrArg Grant.authority hg.symm
  have hassign : g.assignment = 0 := congrArg Grant.assignment hg.symm
  have hcall := congrArg Grant.call hg.symm
  refine ⟨hauth, hassign, ?_⟩
  rw [hcall]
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
  unfold inspect at ok
  apply Triple.of_ReaderT_ok ok
  unfold inspectM childM
  vcgen
  all_goals try (exfalso; grind)
  rename_i hopt _
  obtain ⟨hgeq, hpair⟩ := Prod.mk.inj (Option.some.inj hopt)
  obtain ⟨hiteq, hceq⟩ := Prod.mk.inj (Option.some.inj hpair)
  subst hgeq hiteq hceq
  subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, granted (by assumption),
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, rfl, ManagedObservation.observed (by assumption)⟩

end ScheduledObservation

end ScheduledObservation

namespace Reconcile

section Reconcile

open Hydra.Evaluator DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open Hydra.Completion

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

variable {l : ManagedWarm.Link} {render : Render} {scope : String} {token : ByteArray}
  {placement : EvaluationEnrollment.Placement} {id : JournalAuthority.Id} {route : Protected ε id}
  {decode : ExecutionDecoder} {quiescent : Seal → IO Bool} {s t : World}

set_option experimental.vcgen true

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
  apply Triple.of_ok ok; unfold originalGrant; vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars
  all_goals try rfl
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
  apply Triple.error_of; unfold visit; set_option experimental.vcgen true in (vcgen <;> simp_all)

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
  rcases one : page.reports.toList with _ | ⟨row, _ | _⟩ <;> vcgen
  subst_vars
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (by assumption : Option.isSome _ = true)
  have hrb := (by assumption : readback l.tx l.policy grant { before := before, page := page } _ = EST.Out.ok _ _)
  rw [hp] at hrb
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at *
  refine ⟨row, _, _, _, _, _, p, one, by grind, by grind, ?_, by assumption, by assumption,
    by assumption, by assumption, hrb⟩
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
  all_goals subst_vars
  all_goals refine ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, ?_⟩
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
    have hrb := (by assumption : readback l.tx l.policy grant _ _ = EST.Out.ok _ _)
    rw [hp] at hrb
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
  apply Triple.of_ok ok; unfold runOnce admitAndObserve; vcgen
  all_goals try (exfalso; grind)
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
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
    · rw [hres] at hdel; exact transfer hdel
    · rw [hres] at hdel; exact ⟨_, _, transfer hdel⟩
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
  apply Triple.of_ok ok; unfold ManagedWarm.appendFrom; vcgen
  all_goals try (exfalso; grind)
  all_goals
    subst_vars
    refine ⟨sealed, ?_⟩
    simp only [sealed, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
      decide_eq_true_eq, Option.all_some, Array.isEmpty_iff, beq_iff_eq] at *
    subst_vars
    refine ⟨by grind, _, _, _, _, _, _, by assumption, by assumption, by grind, by assumption, ?_⟩
  · exact .inr ⟨by grind, by assumption, by grind, by grind, by grind⟩
  all_goals exact .inl ⟨by assumption, rfl, by assumption⟩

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
  apply Triple.of_ok ok; unfold Early.needsAppendUsing; vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars; exact ⟨_, _, by assumption, by assumption⟩

end Reconcile

section Group

open Hydra.Completion Hydra.Evaluator DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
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
  apply Triple.of_ok ok
  unfold recoverGroup restoreGroup ManagedWarm.confirmGroup
  vcgen
  subst_vars
  have grant := original_granted (by assumption)
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    by assumption, by assumption, by assumption, grant.1, grant.2.1, by assumption,
    PostgresAdmission.Enrollment.retainedGroup (by assumption),
    NamedRealizationConsumer.Postgres.ManagedObservation.observedGroup (by assumption)⟩

-- A positive probe only permits a full recheck. If the first enrollment
-- transaction was interrupted, repair without consulting the producer.

end Group

end Reconcile

namespace ScheduledObservation

section GroupObservation

open Hydra.Completion Hydra.Evaluator DurableQueue Checkpoint
open RealizationHandoff (SelectedIntent)
open NamedRealizationConsumer.Postgres
open ManagedWarm (GroupLink)

-- Reconstruct the citation through the actual selected row, independently
-- of any promise about which attempt the SQL inventory returned.
private theorem occurrence {l : GroupLink} {g : Grant} {work item page render}
    (valid : g.work = .ok work)
    (last : ManagedWarm.lastPage work snapshot = .ok page)
    (ok : ManagedWarm.classify l render g page = .ok item) :
    item.origin.attempt = work.attempt := by
  unfold ManagedWarm.classify at ok
  cases picked : Early.classifyAt page.start g l.rule render page <;> rw [picked] at ok
  case error => contradiction
  simp only [bind, Except.bind] at ok
  split at ok
  case h_2 => contradiction
  split at ok
  · contradiction
  cases ok
  unfold ManagedWarm.lastPage at last
  split at last
  case h_2 => contradiction
  split at last
  case isFalse => contradiction
  simp only [bind, Except.bind] at last
  split at last
  · contradiction
  cases last
  delta Early.classifyAt at picked
  rw [valid] at picked
  dsimp only [bind, Except.bind] at picked
  split at picked
  case isFalse => contradiction
  conv at picked => lhs; whnf
  dsimp at picked
  split at picked
  case h_2 => contradiction
  rename_i _ report accepted
  have origin : report.attempt = work.attempt := by
    unfold ReportMaterialization.Core.selectRow at accepted
    repeat' split at accepted
    all_goals try contradiction
    all_goals simp only [reduceCtorEq, and_false, Except.ok.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at accepted
    obtain ⟨_, _, _, rfl⟩ := accepted
    rfl
  repeat' first | contradiction | split at picked
  cases picked
  exact origin

private theorem pinned {l link : GroupLink} {s t : World}
    (ok : verifiedGroup l s = .ok link t) :
    link.evaluator = l.evaluator ∧ link.destination.config = l.destination.config ∧
    link.route = l.route ∧ link.rule = l.rule := by
  apply Triple.of_ok ok
  unfold verifiedGroup ManagedWarm.boundGroup
  vcgen <;> grind

private theorem requested {e scope token placement trigger} {s t : World}
    (ok : Reconcile.triggerAt e scope token placement s = .ok trigger t) :
    trigger.scope = scope ∧ trigger.token = token := by
  apply Triple.of_ok ok
  unfold Reconcile.triggerAt
  vcgen <;> grind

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
    apply Triple.of_ok ok; unfold inspectGroup; vcgen
    all_goals try (exfalso; grind)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at *
    rename_i hopt _ hcond
    obtain ⟨hgeq, hpair⟩ := Prod.mk.inj (Option.some.inj hopt)
    obtain ⟨hiteq, hceq⟩ := Prod.mk.inj (Option.some.inj hpair)
    obtain ⟨rfl, rfl⟩ := hcond
    obtain ⟨hrec, hmap, hsaved⟩ := (by assumption :
      _ = some (GrantRecovery.Result.recorded (GrantRecovery.Receipt.granted 0)) ∧
      Option.map (fun x : ResourceReservedPostgres.Decision.Grant => x.row.call) _ = some _ ∧ _ = some _)
    subst hgeq hiteq hceq hsaved; subst_vars
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl,
      by assumption, by assumption, by assumption, by assumption, by grind, by assumption,
      hrec, hmap, by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption⟩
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
  case inr =>
    rw [current, Option.map_some] at hmap
    exact (stale.1 (congrArg (·.operation) (Option.some.inj hmap))).elim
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

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
