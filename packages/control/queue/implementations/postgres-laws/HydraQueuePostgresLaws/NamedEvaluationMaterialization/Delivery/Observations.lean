module

public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueueLaws.NamedEvaluationMaterialization.OpenPrefix
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
public import HydraWorkerLaws.TerminationEvidence
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraQueue.ReportMaterialization.Core
import all HydraEvaluation.IetsJournal.Reader

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.WP Std.WP Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open ManagedWarm (GroupLink)
set_option experimental.vcgen true

local notation "Report" => Journal.ReportAt (Iets.Report × String)
local notation "Child" => SelectedIntent × Key

namespace ManagedWarm

/-- A grouped jobset asks for *one* child of the original attempt: the
first occurrence of the name must itself supply the requested output.
A diagnostic or missing output there is not permission to skip ahead.
A child cites the exact original bytes under the installed policy. -/
public def Choice (l : GroupLink) (render : Render) (g : Grant) (log : Page)
    (child : Option Child) : Prop :=
  (child = none ∧ ∀ row ∈ log.reports, row.report.1.name ≠ l.rule.name) ∨
  ∃ row item key job path,
    log.reports.find? (·.report.1.name == l.rule.name) = some row ∧
    row.report.1.result = .ok job ∧ (l.rule.output, path) ∈ job.outputs ∧
    item.origin = ⟨log.attempt, l.rule.name, l.rule.output⟩ ∧ item.ordinal = row.ordinal ∧
    classify l render g {log with start := row.ordinal, reports := #[row]} = .ok item ∧
    child = some (item, key)

/-- The executable batch search, even across a page boundary. Earlier
nonmatches are harmless; an arbitrary later suffix, including a conflicting
report at this name, cannot change the first report. -/
public theorem firstAcrossPages (rule : Rule) (before page suffix : Array Report) (i : Nat)
    (skip : before.findIdx? (·.report.1.name == rule.name) = none)
    (found : page.findIdx? (·.report.1.name == rule.name) = some i) :
    (before ++ page ++ suffix).find? (·.report.1.name == rule.name) = page[i]? := by
  obtain ⟨h, name, prior⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  have absent : before.find? (·.report.1.name == rule.name) = none := Array.find?_eq_none.mpr
    (fun x hx => Bool.eq_false_iff.mp (Array.findIdx?_eq_none_iff.mp skip x hx))
  have first : page.find? (·.report.1.name == rule.name) = some page[i] := Array.find?_eq_some_iff_getElem.mpr
    ⟨name, i, h, rfl, fun j hj => by simp [Bool.eq_false_iff.mpr (prior j hj)]⟩
  rw [Array.find?_append, Array.find?_append, absent, first, Array.getElem?_eq_getElem h]; rfl

/-- The exact assignment-zero classifier supplies the origin, ordinal and
positive report, not merely a decodable citation or a matching job name. -/
public theorem classified {l : Transfer grouped} {render g} {page : Page} {item}
    (ok : classify l render g page = .ok item) :
    ∃ row job path, page.reports = #[row] ∧ row.report.1.name = l.rule.name ∧
      row.report.1.result = .ok job ∧ (l.rule.output, path) ∈ job.outputs ∧
      item.origin = ⟨page.attempt, l.rule.name, l.rule.output⟩ ∧ item.ordinal = row.ordinal := by
  rcases page with ⟨attempt, source, start, ⟨rows⟩, marker⟩
  simp only [classify, Except.bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, h, _, _, _, _, rfl⟩ := ok
  unfold Early.classifyAt at h
  dsimp only [Bind.bind, Except.bind] at h
  split at h; · contradiction
  split at h; case isFalse => contradiction
  rcases rows with _ | ⟨row, _ | rest⟩ <;> try contradiction
  rename_i work _ valid
  conv at h => lhs; whnf
  repeat' first | split at h | contradiction
  obtain ⟨_, _, job, good, rfl⟩ := ReportMaterialization.Runtime.selectRow_cited_iff.mp
    ⟨_, (‹ReportMaterialization.Core.selectRow _ _ _ _ = (_, .ok (some _))›)⟩
  have selects := eq_of_beq (‹(selectedOutputs .. == _) = true›)
  obtain ⟨⟨rule, mem, name, _⟩, path, present⟩ := (mem_selectedOutputs_iff _ _ _ l.rule.output).mp
    (by rw [selects]; simp)
  simp only [Array.mem_singleton] at mem; subst rule
  simp only [Bool.and_eq_true, Range.valid, decide_eq_true_eq] at valid
  cases h
  have attr : attempt = work.attempt := valid.1.1.1.1.1
  change l.rule.name = row.report.1.name at name
  subst attempt
  refine ⟨row, job, path, rfl, name.symm, good, present, ?_, rfl⟩
  change (⟨work.attempt, row.report.1.name, l.rule.output⟩ : Hydra.Realization.Registration.Origin Journal.Attempt (List String) String) = _
  rw [← name]

/-- Lost confirmation and arbitrary intervening registration traffic do
not change the answer. A late contender at the same logical origin gets
no new key, even if the allocation limit has since changed. -/
public theorem firstBinding {state : Hydra.Realization.Registration.State Journal.Attempt
      (List String) String ByteArray} {item : SelectedIntent} {key : Key}
    (saved : state.bindings item.origin = some ⟨item.ordinal, item.evidence, key⟩)
    (later : List (Nat × SelectedIntent)) (upper : Nat) (retry : SelectedIntent) (same : retry.origin = item.origin) :
    let final := ReportMaterialization.Runtime.history state later
    final.ensure upper retry = (if retry = item then .registered key else .conflict, final) := by
  intro final
  have saved : final.bindings item.origin = some ⟨item.ordinal, item.evidence, key⟩ := by
    induction later generalizing state with
    | nil => exact saved
    | cons hd _ ih => exact ih (state.binding_preserved hd.1 hd.2 _ _ saved)
  split
  · subst retry; exact final.ensure_replay upper item key saved
  · apply final.ensure_conflict upper retry ⟨item.ordinal, item.evidence, key⟩ (same ▸ saved)
    intro h; cases retry; cases item; simp_all

/-- Two valid JSON objects differing only in volatile statistics give
identical bytes in deterministic mode. This says nothing about emission order. -/
public theorem deterministicBytes {x y : Iets.Report × String} {a b}
    (px : Lean.Json.parse x.2 = .ok (.obj a)) (py : Lean.Json.parse y.2 = .ok (.obj b))
    (dx : Iets.decodeReport (.obj a) = .ok x.1) (dy : Iets.decodeReport (.obj b) = .ok y.1)
    (same : a.erase "stats" = b.erase "stats") :
    IetsJournal.encodeDeterministicReport x = IetsJournal.encodeDeterministicReport y := by
  simp [IetsJournal.encodeDeterministicReport, IetsJournal.canonicalizeReportLine,
    IetsJournal.canonicalizeReportJson, px, py, Bind.bind, Except.bind, dx, dy, same]

/-- A lost page reply need not leave the reader guessing whether the seal
was reached. Once the final consecutive range is observed, the cursor is
exactly at the seal, not just at or beyond the attempted write. -/
public theorem reached {work : Descriptor} {r : Range} {p : Position} {rows marker}
    (valid : r.valid work) (read : r.matchesAt p rows)
    (sealed : r.page.terminal = some marker) :
    rows = r.rows ∧ rows.map Prod.fst = List.range' r.before.next r.page.reports.size ∧
    p.terminal = some marker ∧
    (p.exhausted = true ↔ p.next = marker.reportCount) ∧
    (r.after.next = marker.reportCount → p = r.after ∧ p.exhausted) := by
  obtain ⟨_, _, _, exactRows, ordered, lower, _, term⟩ := Range.retained valid read
  have observed : p.terminal = some marker := by grind
  have upper : p.next ≤ marker.reportCount := by
    simpa [Position.valid, observed] using (Bool.and_eq_true_iff.mp read).1
  refine ⟨exactRows, ordered, observed, by simp [Position.exhausted, observed], fun last => ?_⟩
  have eq : p.next = r.after.next := by omega
  exact ⟨by cases p; simp_all [Range.after], by simp [Position.exhausted, observed, eq, last]⟩

/-- Seeing a successful seal on the first full page cannot justify stopping
at 128 of 129. Short, full, empty-marker and second-page ends use one test. -/
public theorem pageBoundary (n : Nat) :
    (⟨min n 128, some ⟨n, .completed⟩⟩ : Position).exhausted ↔ n ≤ 128 := by
  simp [Position.exhausted]

/-- Reconciliation distinguishes a selected frontier from an unselected
one even if an early seal names a larger total. A selected prefix is *not*
a promise to drain subsequent rows. -/
public theorem resumesAt {l : Transfer grouped} {work : Descriptor} {p : Position}
    {n raw event} (frontier : p.next = n + 1) (decode : IetsJournal.decodeReport raw = .ok event) :
    resume l work ⟨p, [(n, raw)]⟩ =
      .ok (if event.1.name = l.rule.name then n else n + 1) := by
  simp [resume, lastPage, frontier, decode, Bind.bind, Except.bind, pure, Except.pure]

/-- Counterexample to draining every selected stream: the checkpoint
immediately after an early positive row is valid but not exhausted, and
the executable resume at that cut selects the *same* row, not the tail. -/
public theorem selectedBeforeEnd {l : GroupLink} {work : Descriptor} {n total : Nat} {raw event}
    (decode : IetsJournal.decodeReport raw = .ok event) (selected : event.1.name = l.rule.name)
    (later : n + 1 < total) :
    let p : Position := ⟨n + 1, some ⟨total, .completed⟩⟩
    p.valid ∧ p.exhausted = false ∧ resume l work ⟨p, [(n, raw)]⟩ = .ok n := by
  intro p
  rw [resumesAt (n := n) (p := p) rfl decode, ite_eq_left selected]
  simp [p, Position.valid, Position.exhausted, later.ne]; omega

/-- The last selected row can have been committed *before* seeing the
marker. Even when the eventual count is exactly its successor, resume
chooses this row again. Contrast the very same selection made after seal. -/
public theorem selectedBeforeSeal {l : GroupLink} {work : Descriptor} {n : Nat} {raw event}
    (decode : IetsJournal.decodeReport raw = .ok event) (selected : event.1.name = l.rule.name) :
    let before : Position := ⟨n + 1, none⟩
    let after : Position := ⟨n + 1, some ⟨n + 1, .completed⟩⟩
    before.exhausted = false ∧ after.exhausted ∧
      resume l work ⟨before, [(n, raw)]⟩ = .ok n ∧ resume l work ⟨after, [(n, raw)]⟩ = .ok n ∧
      n ≠ before.next := by
  intro before after
  rw [resumesAt (n := n) (p := before) rfl decode, resumesAt (n := n) (p := after) rfl decode]
  simp [before, after, Position.exhausted, selected]

/-- A matching final row alone does not confirm a sealed range. In
particular, readback of a previously open selection can succeed without
readback of the same singleton carrying its eventual marker. -/
public theorem openNotSealed {before : Position} {page : Page} {marker : Journal.Terminal IetsJournal.TerminalOutcome}
    (isOpen : page.terminal = none) :
    let r : Range := ⟨before, page⟩
    let sealed : Range := ⟨before, {page with terminal := some marker}⟩
    r.matchesAt r.after r.rows ∧ sealed.matchesAt r.after r.rows = false := by
  simp [Range.matchesAt, Range.after, Position.valid, isOpen]

/-- The actual grouped writer cannot report a newly delivered child on
an empty poll. The two enrollment checks straddle checkpoint completion.
This is about the ordered IO calls, not their durability. -/
public def GroupWrite (l : GroupLink) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) (s t : World) : Prop :=
  let e := l.evaluator
  let d := l.destination
  ∃ work a observed b item c page u before v w key x enrolled y z p q,
    Early.prepareAgainst e.source e.writer e.config l.rule l.policy g route s = .ok work a ∧
    nextPageBatched l work g route 128 false a = .ok (some observed) b ∧
    classify l render g observed = .ok item ∧ validateGroup l item b = .ok () c ∧
    originalPage l.tx l.policy g observed item.evidence c = .ok page u ∧
    appendFrom l g item page u = .ok before v ∧
    accept l.tx l.policy g before page item.evidence v = .ok () w ∧
    Early.ensure d.source d.config item w = .ok (.registered key) x ∧
    PostgresAdmission.Enrollment.retainRegistered d.writer d.config l.rule item key x = .ok enrolled y ∧
    finish l.tx l.policy g before page item.evidence y = .ok () z ∧
    readback l.tx l.policy g ⟨⟨page.start, none⟩, {page with terminal := none}⟩ z = .ok (some p) q ∧
    confirmGroup l item key q = .ok () t

/-- A positive batched reply through the installed callback. -/
public def GroupConfirmed (l : GroupLink) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) (s t : World) : Prop := deliverGroup l render g route s = .ok true t

/-- Invert the batched grouped callback, including post-ensure enrollment. -/
public theorem groupWrite {l render g} {id : JournalAuthority.Id} {route : Protected ε id} {s t}
    (ok : GroupConfirmed l render g route s t) : GroupWrite l render g route s t := by
  apply Triple.of_ok ok; unfold deliverGroup deliverTransferBatched deliverTransfer Delivery.deliverM; vcgen
  all_goals try (exfalso; contradiction)
  subst_vars
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (‹@Option.isSome Position _ = true›)
  have hread := (‹readback _ _ _ _ _ = EST.Out.ok _ _›); rw [hp] at hread
  have hconfirm := (‹(confirmGroup _ _ _ *> pure _) _ = EST.Out.ok _ _›)
  change (confirmGroup l item key >>= fun _ => pure key) _ = EST.Out.ok _ _ at hconfirm
  obtain ⟨_, u, confirmed, done⟩ := EIO.bind_ok hconfirm
  obtain ⟨_, rfl⟩ := EIO.pure_ok done
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
    Early.confirmed ‹_›, ‹_›, ‹_›, hread, confirmed⟩

end ManagedWarm

namespace ScheduledObservation

open NamedRealizationConsumer.Postgres

/-- The exact checkpoint, sole child binding and associated group read. -/
public def AssociatedGroup (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) (g : Grant)
    (item : SelectedIntent) (key : Key) (s t : World) : Prop :=
    ∃ link : GroupLink, ∃ tx work a rows b snapshot c page o,
      groupGrantContext l scope token placement id s = .ok (some (link, tx, g, work)) a ∧
      ManagedWarm.inventory link work.attempt a = .ok rows b ∧ rows.toList = [(item, key)] ∧
      selectionStatus tx link.policy g b = .ok (false, snapshot) c ∧
      ManagedWarm.lastPage work snapshot = .ok page ∧ ManagedWarm.classify link render g page = .ok item ∧
      ManagedObservation.Observed (link.destination.writer · true) link.destination.config
        link.route.history link.route.scope link.rule item key o c t

/-- A successful grouped inspection cannot conceal a second child,
a pending ticket, changed classification, or missing placement decision.
The reader still depends on its protected SQL histories. -/
public theorem groupAssociation {l : GroupLink} {render scope token placement id g item key s t}
    (ok : inspectGroup l render scope token placement id none s = .ok (some (g, some (item, key))) t) :
    AssociatedGroup l render scope token placement id g item key s t := by
  apply Triple.of_ok ok; unfold inspectGroup Reconcile.verifyGroupClass; vcgen
  all_goals try (exfalso; grind)
  simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq, Bool.not_eq_true'] at *
  obtain ⟨rfl, rfl, rfl⟩ := ‹_ = g ∧ _ = item ∧ _ = key›
  subst_vars; exact ⟨_, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ManagedObservation.observedGroup ‹_›⟩

end ScheduledObservation

namespace Successor.Settlement

/-- A replay checked against retained termination bytes cannot substitute
another actor, provider, incident or proof (or switch to a journal claim). -/
private theorem exactEvidence {saved : Hydra.Agent.TerminationEvidence} {ev err s t}
    (ok : checkEvidenceMatches "external-termination" saved.render.toUTF8 ev err s = .ok () t) :
    ev = .termination saved ∧ s = t := by
  cases ev with
  | journalQuiescent => apply Triple.of_ok ok; unfold checkEvidenceMatches; vcgen <;> grind
  | termination offered =>
    apply Triple.of_ok ok; unfold checkEvidenceMatches; vcgen
    simp only [Bool.and_eq_true, beq_iff_eq] at *
    have same : saved.render.toUTF8 = offered.render.toUTF8 := by grind
    exact congrArg PredecessorEvidence.termination (Hydra.Agent.TerminationEvidence.render_injective
      (String.toByteArray_inj.mp same.symm))
    exact ‹_›

/-- The new-takeover path rechecks the selected name in the *rows*, not
just in a pending ticket. This includes a seeded empty prefix. -/
private theorem unselected {l : GroupLink} {g frontier s page t}
    (ok : readTakeoverPage l g frontier s = .ok page t) :
    ∃ work, g.work = .ok work ∧ page.attempt = work.attempt ∧ page.source = work.source ∧
      page.start = 0 ∧ page.terminal = none ∧ page.reports.size = frontier ∧ frontier ≤ 256 ∧
      page.reports.toList.map (·.ordinal) = List.range' 0 frontier ∧
      ∀ row ∈ page.reports, row.report.1.name ≠ l.rule.name := by
  apply Triple.of_ok ok; unfold readTakeoverPage decodeFrozenPage; vcgen invariants · fun _ _ _ _ => True
  all_goals try (exfalso; grind)
  all_goals subst_vars
  · simp_all
  · obtain ⟨valid, _, count⟩ := ‹Range.valid _ _ ∧ _ ∧ _›
    refine ⟨_, ‹_›, rfl, rfl, rfl, rfl, count, ‹_›, ?_, ‹_›⟩
    simp only [Range.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    rw [← count]; exact valid.1.2.2.2.1

/-- Exact original grant and ordered current-decision and audit reads on
replay. The absence of a hold alone is not a disposition. -/
public def Disposed (l : GroupLink) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) (g : Grant)
    (saved : Hydra.Agent.TerminationEvidence) (s t : World) : Prop :=
  ∃ link trigger a b c d view e,
    verifiedGroup l s = .ok link a ∧ Reconcile.groupTrigger link scope token placement a = .ok trigger b ∧
    Reconcile.originalGrant link trigger id placement.claimant b = .ok g c ∧ installAbandoned link c = .ok () d ∧
    ResourceReservedPostgres.Decision.read link.tx link.evaluator.config.pin link.evaluator.config.pool
      link.evaluator.config.limits g.call .ordinary d = .ok view e ∧
    view.receipt = some (.recorded (.granted 0)) ∧
    readExistingAbandoned link g.call.key e =
      .ok (some (g.call.operation, "external-termination", saved.render.toUTF8, false, "cancelled")) t

/-- At this read cut, even an unavailable original producer is immaterial.
With no pooled accounting configured, exact replay does not repeat release,
and changing the evidence cannot succeed. -/
public theorem replayDisposal {l scope token placement id g saved s t}
    (read : Disposed l scope token placement id g saved s t)
    (source : Option (Protected ε id)) (decode : ExecutionDecoder) (quiet : Seal → IO Bool)
    (ev : PredecessorEvidence) (result : AbandonedResult) (u : World) :
    disposeAbandonedPredecessor l scope placement source decode quiet token ev none none s = .ok result u ↔
    ev = .termination saved ∧ result = ⟨g.call.key, g.call.operation, "external-termination", false⟩ ∧ u = t := by
  obtain ⟨link, trigger, a, b, c, d, view, e, verified, requested, grant, installed, observed, original, recorded⟩ := read
  unfold disposeAbandonedPredecessor
  rw [EIO.bind_of_ok _ verified, EIO.bind_of_ok _ requested, EIO.bind_of_ok _ grant, EIO.bind_of_ok _ installed]
  dsimp only
  rw [EIO.bind_of_ok _ observed]
  simp only [original, ↓reduceIte]
  rw [EIO.bind_of_ok _ recorded]
  simp only [beq_self_eq_true, ↓reduceIte]
  constructor
  · intro ok; obtain ⟨_, _, checked, ok⟩ := EIO.bind_ok ok
    obtain ⟨rfl, rfl⟩ := exactEvidence checked
    simp [Reconcile.syncGroupBudget, EIO.pure_eq] at ok
    exact ⟨rfl, ok.1.symm, ok.2.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp [checkEvidenceMatches, Reconcile.syncGroupBudget, EIO.pure_eq]

/-- A database error in the grant observation cannot be reclassified as
an already disposed winner. This branch ends at the failing read, before
consulting either a saved incident or an external proof. -/
public def FailedDecision (l : GroupLink) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id)
    (err : IO.Error) (s t : World) : Prop :=
  ∃ link trigger g a b c d,
    verifiedGroup l s = .ok link a ∧ Reconcile.groupTrigger link scope token placement a = .ok trigger b ∧
    Reconcile.originalGrant link trigger id placement.claimant b = .ok g c ∧ installAbandoned link c = .ok () d ∧
    ResourceReservedPostgres.Decision.read link.tx link.evaluator.config.pin link.evaluator.config.pool
      link.evaluator.config.limits g.call .ordinary d = .error err t

public theorem disposalError {l scope token placement id err s t}
    (failed : FailedDecision l scope token placement id err s t) (source : Option (Protected ε id))
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (ev : PredecessorEvidence) (budget service) :
    disposeAbandonedPredecessor l scope placement source decode quiet token ev budget service s = .error err t := by
  obtain ⟨_, _, _, _, _, _, _, verified, requested, grant, installed, observed⟩ := failed
  unfold disposeAbandonedPredecessor
  rw [EIO.bind_of_ok _ verified, EIO.bind_of_ok _ requested, EIO.bind_of_ok _ grant, EIO.bind_of_ok _ installed]
  dsimp only; rw [EIO.bind_of_error _ observed]

/-- The last inventory check before a fresh takeover, not a claim that
the subsequent PostgreSQL writer sees the same snapshot. -/
public def TakeoverRead (l : GroupLink) (g : Grant) (page : Page) (s t : World) : Prop :=
  ∃ seeded n work u v, readCursorForTakeover l g s = .ok (seeded, n) u ∧
    readTakeoverPage l g n u = .ok page v ∧ g.work = .ok work ∧
    ManagedWarm.inventory l work.attempt v = .ok #[] t

/-- Even with the pending ticket cleared and no visible child, one
matching row in this prefix disqualifies it. -/
public theorem takeoverPrefix {l g page s t} (obs : TakeoverRead l g page s t) :
    page.terminal = none ∧ page.reports.size ≤ 256 ∧
    page.reports.toList.map (·.ordinal) = List.range' 0 page.reports.size ∧
    page.reports.findIdx? (·.report.1.name == l.rule.name) = none := by
  obtain ⟨_, _, _, _, _, _, read, _⟩ := obs
  obtain ⟨_, _, _, _, _, terminal, size, bound, ord, unrelated⟩ := unselected read
  exact ⟨terminal, size ▸ bound, size ▸ ord, Array.findIdx?_eq_none_iff.mpr fun x hx =>
    beq_false_of_ne (unrelated x hx)⟩

/-- An unsealed attempt is not evidence of quiescence, even if Start
returned or the listener was subsequently removed. A successful *fresh*
journal consultation requires both arbitration and a seal; an occupied
attempt additionally requires independent physical confirmation. -/
public def JournalProof {id : JournalAuthority.Id} (route : Protected ε id) (g : Grant)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (s t : World) : Prop :=
  ∃ work, g.work = .ok work ∧ ∃ exact : work.authority = id.val,
    ∃ response report a b,
      route.prelaunch ⟨work.attempt, work.profile, work.profileBinding.toUTF8, work.operation⟩ s =
        .ok (.ok response) a ∧
      observeSeal decode (.bound route exact) g.call 0 a = .ok (.ok (some report)) b ∧
      (((response.value = .created ∨ response.value = .replayed) ∧
          NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.sealedUnused report ∧ b = t) ∨
        (response.value = .occupied ∧ quiet report b = .ok true t))

/-- The actual grouped evidence resolver propagates failure rather than
substituting an external claim for a missing journal observation. -/
public def Resolved {id : JournalAuthority.Id} (source : Option (Protected ε id)) (g : Grant)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (ev : PredecessorEvidence)
    (proof : String × ByteArray) (s t : World) : Prop :=
  ∃ message, resolvePredecessorEvidence source g decode quiet ev message s = .ok proof t

public theorem evidenceRequired {id : JournalAuthority.Id} {source : Option (Protected ε id)}
    {g decode quiet ev proof s t} (ok : Resolved source g decode quiet ev proof s t) :
    (∃ external, ev = .termination external ∧ proof = ("external-termination", external.render.toUTF8) ∧ s = t) ∨
    (ev = .journalQuiescent ∧ ∃ route, source = some route ∧ JournalProof route g decode quiet s t) := by
  obtain ⟨message, h⟩ := ok
  cases ev with
  | termination ext => obtain ⟨rfl, rfl⟩ := EIO.pure_ok h; exact .inl ⟨ext, rfl, rfl, rfl⟩
  | journalQuiescent =>
    cases source with
    | none => exact (EIO.throw_ok_absurd h).elim
    | some route =>
      refine .inr ⟨rfl, route, rfl, ?_⟩
      apply Triple.of_ok h; unfold resolvePredecessorEvidence confirmGrantJournalEvidence; vcgen
      all_goals try (exfalso; grind)
      all_goals subst_vars
      all_goals refine ⟨_, ‹_›, ‹_›, _, _, _, _, ‹_›, ‹_›, ?_⟩; grind

end Successor.Settlement

/-- The historical path cannot use a different item, child or attempt,
even with a renderer for pre-expansion limits. -/
public theorem authenticated {l render scope placement item key mk s t}
    (ok : PostgresAdmission.ManagedWarm.Group.authenticateTransfer l render scope placement item key mk s = .ok () t) :
    ∃ token id producer u rows run,
      PostgresJobsetRunRegistry.pageThroughUsing (PostgresAdmission.Identity.read l.evaluator.source l.evaluator.config)
        scope.toUTF8 (item.origin.attempt.invocation - 1) item.origin.attempt.invocation 1 l.evaluator.config.allocation s =
          .ok rows u ∧ rows.toList = [(token, run)] ∧ run.attempt = item.origin.attempt ∧
      JournalAuthority.parse l.rule.authority = .ok id ∧
      Successor.Observation.inspectAnyGroup l render scope token placement id mk u =
        .ok (some (producer, some (item, key))) t := by
  apply Triple.of_ok ok; unfold PostgresAdmission.ManagedWarm.Group.authenticateTransfer; vcgen
  obtain ⟨rfl, rfl⟩ := ‹_ = item ∧ _ = key›
  subst_vars; exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
