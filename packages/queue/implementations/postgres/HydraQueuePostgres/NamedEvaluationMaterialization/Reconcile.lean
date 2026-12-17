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

/-- Enroll and transfer only the named trigger. Admission and held visits each
advance one bounded round for the whole dedicated evaluator roster. Return
true for a confirmed transfer, independently of seal or physical release. -/
public def runOnce (l : ManagedWarm.Link) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Bool := do
  let e := l.evaluator
  ScheduledObservation.verifyTransfer l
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

open Hydra.Completion

/-- Reconstruct only assignment zero. A newer winner is compatible
with this receipt but confers no authority to consume further reports. -/
public def originalGrant (l : ManagedWarm.Transfer grouped) (trigger : Scheduled.Trigger)
    (id : JournalAuthority.Id) (claimant : UInt64) : IO Grant := do
  let (call, original) ← Scheduled.proposalAt l trigger id claimant
  let e := l.evaluator
  let c := e.config
  let view ← ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits call
  unless view.receipt = some (.recorded (.granted 0)) ∧
      (← PostgresAdmission.Identity.checkedEnrollment e.source e.writer c call) = some original do
    throw (IO.userError "missing original evaluator grant or enrollment")
  return ⟨call, 0, id.val⟩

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
  unfold originalGrant at ok
  obtain ⟨⟨_, _⟩, _, proposed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, enrolled, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i same
  cases ok
  rw [same.2] at enrolled
  obtain ⟨_, winner, _, state⟩ := ResourceReservedPostgres.Decision.granted
    (ResourceReservedPostgres.Decision.read_consistent seen) same.1
  refine ⟨rfl, rfl, _, _, _, _, _, proposed, seen, enrolled, same.1, winner, ?_⟩
  exact state.imp (fun h => ⟨h.1, h.2.1.symm⟩) (fun h => ⟨h.1, h.2.1⟩)

private def restoreWith (l : ManagedWarm.Transfer grouped) (render : Render) (g : Grant)
    (validate : SelectedIntent → IO α) : IO (SelectedIntent × Key × α) := do
  let work ← IO.ofExcept g.work
  let d := l.destination
  let pending ← pendingSelection l.tx l.policy g
  let page ← match pending with
    | some (r, _) => pure r.page
    | none => do
      let sql ← IO.ofExcept (latestStatement l.policy g)
      let snapshot ← IO.ofExcept (parse (← l.tx sql true))
      IO.ofExcept (ManagedWarm.lastPage work snapshot)
  let item ← IO.ofExcept (ManagedWarm.classify l render g page)
  let offer ← validate item
  let before ← ManagedWarm.appendFrom l g item page
  let existing ← match (← ManagedWarm.inventory l work).toList with
    | [] => pure none
    | [(saved, key)] => do
      unless saved = item && firstRealization ≤ key.request && key.request ≤ lastRealization &&
          key.generation == 0 do throw (IO.userError "changed selection registration")
      pure (some key)
    | _ => throw (IO.userError "ambiguous selection registration")
  let key ← match pending with
    | some (r, citation) => do
      unless before = some r.before ∧ citation = item.evidence do
        throw (IO.userError "changed selection or predecessor")
      checkPending l.tx l.policy g r item.evidence
      let key ← Early.confirm d.source d.config item
      unless existing.all (· == key) do throw (IO.userError "changed managed child key")
      finish l.tx l.policy g (some r.before) page item.evidence
      pure key
    | none => do
      let some key := existing | throw (IO.userError "missing registered child")
      unless before.isNone do throw (IO.userError "missing completed checkpoint")
      pure key
  unless (← readback l.tx l.policy g ⟨⟨page.start, none⟩, page⟩).isSome do
    throw (IO.userError "missing recovered report")
  return (item, key, offer)

private def restore (l : ManagedWarm.Link) (render : Render) (g : Grant) : IO Unit := do
  let d := l.destination
  let (item, key, offer) ← restoreWith l render g (Early.validateOffer d.config l.rule)
  let child := ManagedWarm.proposal key offer
  PostgresAdmission.Identity.retainUsing .managedWarm d.source d.writer d.config child
    (ManagedWarm.expected item offer)

private def checkedTrigger (l : ManagedWarm.Link) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) : IO Scheduled.Trigger := do
  l.verify
  ScheduledObservation.verifyTransfer l
  let registry ← Scheduled.registry l.evaluator
  let some run ← registry.lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let .single enrolled ← IO.ofExcept (Lean.Json.parse text >>= EvaluationEnrollment.Schedule.decode)
    | throw (IO.userError "expected one scheduled evaluator")
  unless Lean.toJson enrolled == Lean.toJson placement do
    throw (IO.userError "changed scheduled evaluation placement")
  return ⟨scope, token, run⟩

/-- Recover one previously accepted transfer. No producer endpoint, launch
permission, new evaluation admission or observation of a fresh row is needed. -/
public def recoverSelection (l : ManagedWarm.Link) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) :
    IO Unit := do
  let trigger ← checkedTrigger l scope token placement
  let grant ← originalGrant l trigger id placement.claimant
  restore l render grant

/-- A superseded trigger can only replay its accepted selection. A
current trigger with an enrolled child still needs ordinary held visits
for settlement. Missing or uncertain history never counts as an empty
selection unless the corresponding read confirms absence. -/
public def needsRecovery (l : ManagedWarm.Link) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) :
    IO Bool := do
  let trigger ← checkedTrigger l scope token placement
  let (call, _) ← Scheduled.proposalAt l trigger id placement.claimant
  let c := l.evaluator.config
  let view ← ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits call
  if view.winner.isNone && view.receipt.isNone then return false
  unless view.receipt = some (.recorded (.granted 0)) do
    throw (IO.userError "unconfirmed scheduled evaluator comparison")
  if view.winner.map (·.row.call) ≠ some call then return true
  let g : Grant := ⟨call, 0, id.val⟩
  let (pending, snapshot) ← selectionStatus l.tx l.policy g
  if pending then return true
  let work ← IO.ofExcept g.work
  let start ← IO.ofExcept (ManagedWarm.resume l work snapshot)
  if start == snapshot.position.next then return false
  let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot)
  let item ← IO.ofExcept (ManagedWarm.classify l render g page)
  let offer ← Early.validateOffer l.destination.config l.rule item
  let [(saved, key)] := (← ManagedWarm.inventory l work).toList
    | throw (IO.userError "missing or ambiguous scheduled registration")
  unless saved = item do throw (IO.userError "changed scheduled registration")
  let child := ManagedWarm.proposal key offer
  let some enrolled ← PostgresAdmission.Enrollment.recover (ManagedWarm.writer l) l.target child
    | return true
  unless enrolled = ManagedWarm.expected item offer do throw (IO.userError "changed scheduled enrollment")
  return false

/-- One exact or roster visit chooses a single action. A failed recovery
is retried from durable history on a later visit. -/
public def visit (l : ManagedWarm.Link) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Bool := do
  if ← needsRecovery l render scope token placement id then
    recoverSelection l render scope token placement id
    return true
  runOnce l render scope token placement route decode quiescent

/-- Only an affirmative decision to use ordinary reconciliation reaches
the two admission and held rounds. Repair has no producer callback. -/
public theorem visit_success {sent}
    (ok : visit l render scope token placement route decode quiescent s = .ok sent t) :
    ∃ u, (needsRecovery l render scope token placement id s = .ok true u ∧
        recoverSelection l render scope token placement id u = .ok () t ∧ sent = true) ∨
      (needsRecovery l render scope token placement id s = .ok false u ∧
        runOnce l render scope token placement route decode quiescent u = .ok sent t) := by
  unfold visit at ok
  obtain ⟨_ | _, _, decision, ok⟩ := Hydra.EST.bind_ok.mp ok
  · exact ⟨_, .inr ⟨decision, ok⟩⟩
  obtain ⟨⟨⟩, _, recovered, done⟩ := Hydra.EST.bind_ok.mp ok
  cases done
  exact ⟨_, .inl ⟨decision, recovered, rfl⟩⟩

/-- A failed recovery, including a competing completion that invalidated
the ticket, returns the same error and state without polling the route. -/
public theorem visit_interrupted {u cause}
    (needed : needsRecovery l render scope token placement id s = .ok true u)
    (failed : recoverSelection l render scope token placement id u = .error cause t) :
    visit l render scope token placement route decode quiescent s = .error cause t := by
  unfold visit
  exact Hydra.EST.bind_error.mpr (.inr ⟨true, u, needed, Hydra.EST.bind_error.mpr (.inl failed)⟩)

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
  unfold ManagedWarm.deliverIfReady at ok
  obtain ⟨_, _, ready, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_ | page, _, poll, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
    exact ⟨_, _, ready, visited poll⟩
  obtain ⟨_, _, name, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨selected, rfl⟩ := PostgresCursor.ofExcept_ok.mp name
  obtain ⟨_, _, valid, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, original, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨before, _, needed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨⟩, _, readyWriter, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, receipt, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨⟩, _, saved, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨pos, _, check, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases pos
  · contradiction
  simp only [Option.isSome_some, ↓reduceIte] at ok
  obtain ⟨⟨⟩, _, enrolled, done⟩ := Hydra.EST.bind_ok.mp ok
  cases done
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ready, visited poll, selected, valid, original,
    needed, readyWriter, Early.confirmed receipt, saved, check, rfl, enrolled⟩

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
    ∃ run u, Rounds l ⟨scope, token, run⟩ placement route decode quiescent s u ∧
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
