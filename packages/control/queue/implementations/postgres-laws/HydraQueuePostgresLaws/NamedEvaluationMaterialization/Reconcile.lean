module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueuePostgres.Enrollment
import all HydraQueue.DurableQueue.EnrollmentPlacements
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgresLaws.Enrollment
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Early
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ScheduledObservation

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile

open Hydra.Evaluator DurableQueue RemoteEvaluationWork Checkpoint

local notation "Token" => ST.Internal.Void IO.RealWorld

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

open RealizationHandoff (SelectedIntent)

variable {l : ManagedWarm.Link} {render : Render} {scope : String} {token : ByteArray}
  {placement : EvaluationEnrollment.Placement} {id : JournalAuthority.Id} {route : Protected ε id}
  {decode : ExecutionDecoder} {quiescent : Seal → IO Bool} {s t : Token}

open Hydra.Completion

open Std.Do Hydra.WP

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
  apply Triple.of_ok ok
  unfold originalGrant
  vcgen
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
  apply Triple.of_ok ok
  unfold visit
  vcgen
  · subst_vars
    exact ⟨_, .inl ⟨by assumption, by assumption, rfl⟩⟩
  · subst_vars
    refine ⟨_, .inr ⟨?_, by assumption⟩⟩
    grind

/-- A failed recovery, including a competing completion that invalidated
the ticket, returns the same error and state without polling the route. -/
public theorem visit_interrupted {u cause}
    (needed : needsRecovery l render scope token placement id s = .ok true u)
    (failed : recoverSelection l render scope token placement id u = .error cause t) :
    visit l render scope token placement route decode quiescent s = .error cause t := by
  unfold visit
  rw [EIO.bind_of_ok _ needed]
  simp only [↓reduceIte]
  exact EIO.bind_of_error _ failed

/-- Advancing without a child requires an unrelated row at the exact
frontier, an empty destination and a compatible prior answer. The
append is then acknowledged and the original range read back. -/
public def Advanced (l : ManagedWarm.Link) (grant : Grant) (work : Descriptor) (before : Position)
    (page : Page) (s t : Token) : Prop :=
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
  unfold ManagedWarm.advance at ok
  apply Triple.of_ReaderT_ok ok
  unfold ManagedWarm.advanceM
  rcases one : page.reports.toList with _ | ⟨row, _ | _⟩ <;> vcgen
  · subst_vars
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
    (s t : Token) : Prop :=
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
  unfold ManagedWarm.nextPage at ok
  apply Triple.of_ReaderT_ok ok
  unfold ManagedWarm.nextPageM
  vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars
  · refine ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
      by assumption, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at *
    exact .inl ⟨by grind, by grind, by grind, by grind⟩
  · refine ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
      by assumption, .inr (advanced (by assumption))⟩
  · refine ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
      by assumption, rfl, rfl⟩

/-- A transfer observes one selected page on the original route, checks the
managed offer, confirms its key, reads back the evaluator checkpoint and
retains that proposal on the destination. A retry can skip the append. -/
public def Transferred (l : ManagedWarm.Link) (render : Render) (grant : Grant)
    {id : JournalAuthority.Id} (route : Protected ε id) (item : SelectedIntent) (child : Call)
    (s t : Token) : Prop :=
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
    (route : Protected ε id) (s t : Token) : Prop :=
  ∃ work u, ManagedWarm.prepare l grant route s = .ok work u ∧
    Visited l work grant route none u t

/-- A confirmed transfer has an exact registration receipt before any
append, followed by a comparison against the selected ordinal. -/
public theorem transfer {grant result}
    (ok : ManagedWarm.deliverIfReady l render grant route s = .ok result t) :
    match result with
    | none => Awaiting l grant route s t
    | some (item, child) => Transferred l render grant route item child s t := by
  apply Triple.of_ok ok
  unfold ManagedWarm.deliverIfReady Delivery.deliverM
  vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (by assumption : Option.isSome _ = true)
    have hrb := (by assumption : readback l.tx l.policy grant _ _ = EST.Out.ok _ _)
    rw [hp] at hrb
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, p, _, by assumption, visited (by assumption),
      by assumption, by assumption, by assumption, by assumption, by assumption,
      Early.confirmed (by assumption), by assumption, hrb, rfl, by assumption⟩
  · obtain ⟨opt, hnext, hnone⟩ : ∃ opt : Option Page,
        ManagedWarm.nextPage l _ grant route _ = .ok opt _ ∧ (∀ page, opt = some page → False) :=
      ⟨_, by assumption, by assumption⟩
    cases opt with
    | none => exact ⟨_, _, by assumption, visited hnext⟩
    | some p => exact absurd rfl (hnone p)

/-- Point lookup and enrollment use the exact trigger. The ordinary
admission and held visits that follow have the whole evaluator roster. -/
public def Rounds (l : ManagedWarm.Link) (trigger : Scheduled.Trigger)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (s t : Token) : Prop :=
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
  let raw : Except String (Array (LiveAdmission.Placement UInt64 UInt64 String)) := do
    let some text := String.fromUTF8? binding | throw "expected UTF-8 enrollment"
    let json ← Lean.Json.parse text
    if (← json.getObj?).contains "jointReport" ||
        (none : Option RealizationHandoff.SelectedIntent).any (isJointSelection ·.origin.selection) then
      return #[]
    let json ← (some attempt).elim (.ok json) (EvaluationEnrollment.expand json)
    let rows ← (Capacity.Mode.named limits).decodePlacements json
    match Capacity.Mode.named limits, (none : Option RealizationHandoff.SelectedIntent) with
    | .named _, some selection =>
      return RealizationEnrollment.filter selection (← RealizationEnrollment.citation json) rows
    | _, _ => return rows
  have decode {u u' x}
      (h : placements (.named limits) binding (some attempt) none u = .ok #[x] u') :
      raw = .ok #[x] := by
    apply Triple.of_ok h
    unfold placements
    vcgen
    · subst_vars; assumption
    grind
  have h1 := decode one
  have h2 := decode two
  grind

/-- A later observation on this trigger cannot substitute a different
operation, claimant or descriptor. The same bytes decode to a single offer. -/
public theorem same_call {trigger call grant u v}
    (registered : Scheduled.enroll l trigger route s = .ok call t)
    (seen : Scheduled.observe l trigger route u = .ok (some grant) v) :
    grant.call = call := by
  apply Triple.of_ok registered
  unfold Scheduled.enroll
  vcgen
  subst_vars
  obtain ⟨_, a, _, _, first, c, rfl⟩ := Scheduled.proposed (by assumption)
  obtain ⟨_, _, _, _, _, _, after, _⟩ := Scheduled.observed seen
  obtain ⟨_, b, _, _, second, d, heq⟩ := Scheduled.proposed after
  rw [heq] at second
  dsimp only [PostgresEnrollment.Entry.offers] at first second
  rw [c, d, uniqueOffer first second]

/-- Without a grant this visit defers. A grant fixes the original
invocation and generation, even on a retry after release. -/
public def Result (l : ManagedWarm.Link) (render : Render) (trigger : Scheduled.Trigger)
    {id : JournalAuthority.Id} (route : Protected ε id) (sent : Bool) (s t : Token) : Prop :=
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
  apply Triple.of_ok ok
  unfold runOnce
  vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars
  · obtain ⟨authority, assigned, _, _, _, _, proposed, _⟩ := Scheduled.observed (by assumption)
    obtain ⟨_, _, _, _, _, original, _⟩ := Scheduled.proposed proposed
    refine ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩,
      .inr ⟨_, _, by assumption, authority, assigned, fun _ _ _ h => same_call h (by assumption),
        congrArg (·.key) original, ?_⟩⟩
    cases hres : (by assumption : Option (SelectedIntent × Call)) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hdel := (by assumption : ManagedWarm.deliverIfReady l render _ route _ = EST.Out.ok _ _)
      rw [hres] at hdel
      exact transfer hdel
    | some pair =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hdel := (by assumption : ManagedWarm.deliverIfReady l render _ route _ = EST.Out.ok _ _)
      rw [hres] at hdel
      exact ⟨pair.1, pair.2, transfer hdel⟩
  · obtain ⟨opt, hobs, hnone⟩ : ∃ opt : Option Grant,
        Scheduled.observe l _ route _ = .ok opt _ ∧ (∀ g, opt = some g → False) :=
      ⟨_, by assumption, by assumption⟩
    cases opt with
    | none =>
      refine ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩,
        .inl ⟨rfl, hobs⟩⟩
    | some g => exact absurd rfl (hnone g)

/-- When a seal is visible the managed gate checks the count and
continuity of the marker. Unless it observes the exact intent, it also
requires a successful outcome, an empty inventory and no earlier answer
for this name at the protected frontier. The selected ordinal may precede
the last report. -/
public def SealedAdmission (l : ManagedWarm.Link) (grant : Grant) (item : SelectedIntent)
    (page : Page) (marker : Journal.Terminal IetsJournal.TerminalOutcome)
    (before : Option Position) (s t : Token) : Prop :=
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
  unfold ManagedWarm.appendFrom at ok
  obtain ⟨work, u, hwork0, ok⟩ := EIO.bind_ok ok
  have hwork1 : grant.work = .ok work ∧ s = u := by
    apply Triple.of_ok hwork0
    vcgen <;> grind
  obtain ⟨hgw, rfl⟩ := hwork1
  apply Triple.of_ReaderT_ok ok
  unfold ManagedWarm.appendFromM
  vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars
  · refine ⟨sealed, ?_⟩
    simp only [sealed, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
      decide_eq_true_eq, Option.all_some, Array.isEmpty_iff] at *
    subst_vars
    exact ⟨by grind, _, _, _, _, _, _, hgw, by assumption, by grind,
      by assumption, .inr ⟨by grind, by assumption, by grind, by grind, by grind⟩⟩
  all_goals
    refine ⟨sealed, ?_⟩
    simp only [sealed, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
      decide_eq_true_eq, Option.all_some, beq_iff_eq] at *
    exact ⟨by grind, _, _, _, _, _, _, hgw, by assumption, by grind,
      by assumption, .inl ⟨by grind, by grind, by grind⟩⟩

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
  apply Triple.of_ok ok
  unfold Early.needsAppendUsing
  vcgen
  all_goals try (exfalso; grind)
  all_goals
    subst_vars
    exact ⟨_, _, by assumption, by assumption⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile
