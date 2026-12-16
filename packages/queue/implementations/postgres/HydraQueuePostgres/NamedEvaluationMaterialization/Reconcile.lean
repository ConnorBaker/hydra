module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueuePostgres.Enrollment
import all HydraQueue.DurableQueue.EnrollmentPlacements
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile

open Hydra.Evaluator DurableQueue RemoteEvaluationWork Checkpoint

private def history (l : ManagedWarm.Ledger) : ScheduledObservation.History :=
  ⟨(l.source · true), (l.writer · true), l.config⟩

/-- Enroll and transfer only the named trigger. Admission and held visits each
advance one bounded round for the whole dedicated evaluator roster. Return
true for a confirmed transfer, independently of seal or physical release. -/
public def runOnce (l : ManagedWarm.Link) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Bool := do
  let e := l.evaluator
  let reader : ScheduledObservation.Reader := ⟨history e, history l.destination, id, route.claimant,
    l.route, l.rule, render⟩
  reader.verifyPolicy
  let registry ← Scheduled.registry e
  let some run ← registry.lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let .single enrolled ← IO.ofExcept (Lean.Json.parse text >>= EvaluationEnrollment.Schedule.decode)
    | throw (IO.userError "expected one scheduled evaluator")
  unless Lean.toJson enrolled == Lean.toJson placement do
    throw (IO.userError "changed scheduled evaluation placement")
  let trigger : Scheduled.Trigger := ⟨scope, token, run⟩
  let _ ← Scheduled.enroll l trigger route
  let .stopped ← PostgresAdmission.Identity.runOnce e.source e.writer e.config 8 "evaluation"
      (fun frame => pure frame.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted evaluator admission")
  NamedEvaluationConsumer.Postgres.runOnce e.source e.writer e.config
    #[Endpoint.bound route] decode quiescent 8
  let some grant ← Scheduled.observe l trigger route | return false
  return (← ManagedWarm.deliverIfReady l render grant route).isSome

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
open RealizationHandoff (SelectedIntent)

variable {l : ManagedWarm.Link} {render : Render} {scope : String} {token : ByteArray}
  {placement : EvaluationEnrollment.Placement} {id : JournalAuthority.Id} {route : Protected ε id}
  {decode : ExecutionDecoder} {quiescent : Seal → IO Bool} {s t : Token}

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
  rcases one : page.reports.toList with _ | ⟨row, _ | _⟩ <;> simp only [one] at ok
  · contradiction
  case cons.cons => contradiction
  obtain ⟨_, _, children, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i checked
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at checked
  rw [checked.2] at children
  obtain ⟨_, _, previous, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨⟩, _, compat, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨accepted, rfl⟩ := PostgresCursor.ofExcept_ok.mp compat
  obtain ⟨⟨⟩, _, readyWriter, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨⟩, _, written, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_ | p, _, read, done⟩ := Hydra.EST.bind_ok.mp ok
  · contradiction
  simp only [Option.isSome_some, ↓reduceIte] at done
  cases done
  exact ⟨_, _, _, _, _, _, _, one, checked.1.1, checked.1.2, children, previous, accepted, readyWriter, written, read⟩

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
  obtain ⟨_, _, sql, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨formed, rfl⟩ := PostgresCursor.ofExcept_ok.mp sql
  obtain ⟨_, _, ran, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, decoded, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨parsed, rfl⟩ := PostgresCursor.ofExcept_ok.mp decoded
  obtain ⟨_, _, cursor, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨resumed, rfl⟩ := PostgresCursor.ofExcept_ok.mp cursor
  obtain ⟨_, _, poll, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case h_2 => contradiction
  refine ⟨_, _, _, _, _, _, _, formed, ran, parsed, resumed, poll, ?_⟩
  split at ok
  · rename_i empty
    cases ok
    simp only [Bool.and_eq_true] at empty
    exact .inl ⟨empty.1.1, empty.1.2, eq_of_beq empty.2, rfl⟩
  split at ok
  case h_2 => contradiction
  split at ok
  · obtain ⟨⟨⟩, _, progress, done⟩ := Hydra.EST.bind_ok.mp ok
    cases done
    exact .inr (advanced progress)
  cases ok
  exact ⟨rfl, rfl⟩

/-- A transfer observes one selected page on the original route, checks the
managed offer, confirms its key, reads back the evaluator checkpoint and
retains that proposal on the destination. A retry can skip the append. -/
public def Transferred (l : ManagedWarm.Link) (render : Render) (grant : Grant)
    {id : JournalAuthority.Id} (route : Protected ε id) (item : SelectedIntent) (child : Call)
    (s t : Token) : Prop :=
  let d := l.destination
  ∃ work u page v offer w predecessor x b y z p a,
    ManagedWarm.prepare l grant route s = .ok work u ∧
    Visited l work grant route (some page) u v ∧
    ManagedWarm.classify l render grant page = .ok item ∧
    Early.validateOffer d.config l.rule item v = .ok offer w ∧
    ManagedWarm.appendFrom l grant item page w = .ok predecessor x ∧
    preflight l.tx l.policy grant predecessor.isSome x = .ok () b ∧
    Early.ensure d.source d.config item b = .ok (.registered child.key) y ∧
    (if let some before := predecessor then append l.tx l.policy grant ⟨before, page⟩ else pure ()) y = .ok () z ∧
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
  unfold ManagedWarm.deliverIfReady at ok
  obtain ⟨_, _, ready, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_ | page, _, poll, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
    exact ⟨_, _, ready, visited poll⟩
  obtain ⟨_, _, name, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨selected, rfl⟩ := PostgresCursor.ofExcept_ok.mp name
  obtain ⟨_, _, valid, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨before, _, needed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨⟩, _, readyWriter, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, receipt, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases before
  case some =>
    obtain ⟨⟨⟩, _, saved, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨pos, _, check, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases pos
    · contradiction
    simp only [Option.isSome_some, ↓reduceIte] at ok
    obtain ⟨⟨⟩, _, enrolled, done⟩ := Hydra.EST.bind_ok.mp ok
    cases done
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ready, visited poll, selected, valid, needed, readyWriter,
      Early.confirmed receipt, saved, check, rfl, enrolled⟩
  · obtain ⟨pos, _, check, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases pos
    · contradiction
    simp only [Option.isSome_some, ↓reduceIte] at ok
    obtain ⟨⟨⟩, _, enrolled, done⟩ := Hydra.EST.bind_ok.mp ok
    cases done
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ready, visited poll, selected, valid, needed, readyWriter,
      Early.confirmed receipt, rfl, check, rfl, enrolled⟩

/-- Point lookup and enrollment use the exact trigger. The ordinary
admission and held visits that follow have the whole evaluator roster. -/
public def Rounds (l : ManagedWarm.Link) (render : Render) (trigger : Scheduled.Trigger)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (s t : Token) : Prop :=
  let e := l.evaluator
  let reader : ScheduledObservation.Reader := ⟨history e, history l.destination, id, route.claimant,
    l.route, l.rule, render⟩
  ∃ u registry v w text enrolled call x y,
    reader.verifyPolicy s = .ok () u ∧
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
  unfold placements at one two
  dsimp only at one two
  cases text : String.fromUTF8? binding <;> simp only [text] at one two
  · obtain ⟨_, _, _, impossible⟩ := Hydra.EST.bind_ok.mp one
    cases impossible
  rename_i raw
  generalize (Lean.Json.parse raw >>= (_ : Lean.Json → Except String
    (Array (LiveAdmission.Placement UInt64 UInt64 String)))) = decoded at one two
  cases decoded
  case ok =>
    cases one
    cases two
    rfl
  · obtain ⟨_, _, _, impossible⟩ := Hydra.EST.bind_ok.mp one
    cases impossible

/-- A later observation on this trigger cannot substitute a different
operation, claimant or descriptor. The same bytes decode to a single offer. -/
public theorem same_call {trigger call grant u v}
    (registered : Scheduled.enroll l trigger route s = .ok call t)
    (seen : Scheduled.observe l trigger route u = .ok (some grant) v) :
    grant.call = call := by
  unfold Scheduled.enroll at registered
  obtain ⟨⟨_, _⟩, _, before, rest⟩ := Hydra.EST.bind_ok.mp registered
  obtain ⟨_, _, _, done⟩ := Hydra.EST.bind_ok.mp rest
  cases done
  obtain ⟨_, _, _, _, _, _, after, _⟩ := Scheduled.observed seen
  obtain ⟨_, a, _, _, first, c, rfl⟩ := Scheduled.proposed before
  obtain ⟨_, b, _, _, second, d, rfl⟩ := Scheduled.proposed after
  simp only [PostgresEnrollment.Entry.offers] at first second
  rw [d, c, uniqueOffer first second]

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
    ∃ run u, Rounds l render ⟨scope, token, run⟩ placement route decode quiescent s u ∧
      Result l render ⟨scope, token, run⟩ route sent u t := by
  unfold runOnce at ok
  obtain ⟨⟨⟩, _, policy, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, registry, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_ | run, _, lookup, ok⟩ := Hydra.EST.bind_ok.mp ok
  · contradiction
  dsimp only at ok
  cases bytes : String.fromUTF8? run.binding <;> rw [bytes] at ok
  · contradiction
  rename_i text
  obtain ⟨_, _, parsedIO, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨parsed, rfl⟩ := PostgresCursor.ofExcept_ok.mp parsedIO
  split at ok
  case h_2 => contradiction
  split at ok
  case isFalse => contradiction
  rename_i matchesPlacement
  obtain ⟨_, _, enrolled, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, admission, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case h_2 => contradiction
  obtain ⟨⟨⟩, _, held, ok⟩ := Hydra.EST.bind_ok.mp ok
  refine ⟨run, _, ⟨_, _, _, _, _, _, _, _, _, policy, registry, lookup, bytes, parsed,
    matchesPlacement, enrolled, admission, held⟩, ?_⟩
  obtain ⟨_ | grant, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
    exact .inl ⟨rfl, seen⟩
  obtain ⟨authority, assigned, _, _, _, _, proposed, _⟩ := Scheduled.observed seen
  obtain ⟨_, _, _, _, _, original, _⟩ := Scheduled.proposed proposed
  refine .inr ⟨_, _, seen, authority, assigned, fun _ _ _ h => same_call h seen,
    congrArg (·.key) original, ?_⟩
  obtain ⟨_ | ⟨item, child⟩, _, moved, done⟩ := Hydra.EST.bind_ok.mp ok
  · cases done
    exact transfer moved
  · cases done
    exact ⟨item, child, transfer moved⟩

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
  obtain ⟨_, _, decoded, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨work, rfl⟩ := PostgresCursor.ofExcept_ok.mp decoded
  obtain ⟨_, _, pos, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i checked
  simp only [sealed, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
    decide_eq_true_eq, Option.all_some] at checked
  split at ok
  · rename_i frontier
    obtain ⟨_ | _, _, earlier, ok⟩ := Hydra.EST.bind_ok.mp ok
    case some => contradiction
    simp only [Option.isNone_none, ↓reduceIte] at ok
    obtain ⟨_, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    rename_i allowed
    cases ok
    simp only [sealed, Bool.or_eq_true, Bool.and_eq_true, Array.isEmpty_iff, Option.all_some,
      decide_eq_true_eq] at allowed
    exact ⟨sealed, checked.2, _, _, _, _, _, _, work, pos, checked.1, seen,
      .inr ⟨eq_of_beq frontier, earlier, rfl, rfl, allowed⟩⟩
  · rename_i progressed
    obtain ⟨_, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    exact ⟨sealed, checked.2, _, _, _, _, _, _, work, pos, checked.1, seen,
      .inl ⟨by simpa only [beq_iff_eq] using progressed, rfl, ‹_›⟩⟩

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
  unfold Early.needsAppendUsing at ok
  obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  simp only [sealed, Bool.true_or, ↓reduceIte] at ok
  split at ok
  · obtain ⟨_, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    cases ok
    exact ⟨_, _, seen, ‹_›⟩
  · obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    obtain ⟨_, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    cases ok
    exact ⟨_, _, seen, ‹_›⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile
