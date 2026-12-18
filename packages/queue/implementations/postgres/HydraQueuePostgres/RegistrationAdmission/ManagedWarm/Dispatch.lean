module

public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
public import HydraRegistryPostgres.JobsetRunRegistry
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import all HydraCompletionPostgres.ResourceReserved
import all HydraWorker.WorkerDispatch.Observation
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group

open Hydra.Agent Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization
open NamedRealizationConsumer.Postgres
open RealizationHandoff (SelectedIntent)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Consumer" => NamedRealizationConsumer.Postgres.ManagedWarm.Owner

variable {g : Group} {row : HeldPage.Row} {s t : Token}

/-- The exact registration, evaluator authentication and grouped comparison
that a held visit performed before checking its worker endpoint, for any
winning assignment (including replacement assignments after unused retirement). -/
@[expose] public def Winner (g : Group) (row : HeldPage.Row) (s t : Token) : Prop :=
  let scope := Identity.scope g.writer g.writer g.config .managedWarm
  ∃ item u v,
    ∃ o : ManagedObservation.Observation g.rule g.config.limits item row.call.key,
    ∃ i : Fin g.rule.placements.size,
      Enrollment.recover (Identity.ledger g.writer scope) scope (ManagedObservation.originalCall row.call) s =
        .ok (some ⟨.realization item, (o.inputs i).id, (o.inputs i).worker⟩) u ∧
      g.authenticate item row.call.key u = .ok () v ∧
      ManagedObservation.Observed (g.writer · true) g.config g.history g.scope g.rule
        item row.call.key o v t ∧
      o.winner = some (i, ⟨row, true⟩) ∧
      (o.inputs i).intent = item ∧
      row.call = ManagedObservation.callAt (o.inputs i).call row.assignment ∧
      ∀ j, (o.inputs j).call.operation = row.call.operation ↔ j = i

private theorem winner (ok : g.current row s = .ok () t) : Winner g row s t := by
  unfold current at ok
  obtain ⟨_ | view, _, cmp, finish⟩ := EST.bind_ok.mp ok
  · contradiction
  dsimp only at finish
  split at finish
  case isFalse => contradiction
  rename_i good
  cases finish
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at good
  obtain ⟨_, won⟩ := good
  unfold comparison at cmp
  obtain ⟨_ | expected, u, recovered, rest⟩ := EST.bind_ok.mp cmp
  · cases rest
  obtain ⟨entry, id, worker⟩ := expected
  cases entry with
  | evaluation => contradiction
  | realization item =>
    obtain ⟨⟨⟩, v, authenticated, rest⟩ := EST.bind_ok.mp rest
    obtain ⟨o, _, grouped, rest⟩ := EST.bind_ok.mp rest
    dsimp only at rest
    cases found : Fin.find? (n := g.rule.placements.size)
        (fun i => decide ((o.inputs i).call.operation = row.call.operation)) with
    | none => rw [found] at rest; cases rest
    | some i =>
      rw [found] at rest
      dsimp only at rest
      split at rest
      case isFalse => cases rest
      rename_i same
      cases rest
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨rfl, rfl⟩ := same
      have winner := (o.coherent i).2.1.symm.trans won
      cases selected : o.winner with
      | none => rw [selected] at winner; contradiction
      | some result =>
        obtain ⟨j, grant⟩ := result
        rw [selected] at winner
        obtain rfl : grant = ⟨row, true⟩ := Option.some.inj winner
        obtain ⟨callAtEq, _, intent, _, _, _, unique⟩ := o.unique selected
        have opEq := of_decide_eq_true (Fin.find?_eq_some_iff.mp found).1
        have eq := (unique i).mp opEq
        subst j
        exact ⟨_, u, v, o, i, recovered, authenticated,
          ManagedObservation.observedGroup grouped, selected, intent, callAtEq, unique⟩

open NamedEvaluationMaterialization.Postgres in
/-- Specialize the authentication callback to the installed scheduled
transfer and recover the evaluator inspection for this very selection. -/
public theorem transfer {link : Postgres.ManagedWarm.GroupLink} {render : Render}
    {scope : String} {placement : EvaluationEnrollment.Placement} {item : SelectedIntent} {key : Key}
    (ok : authenticateTransfer link render scope placement item key s = .ok () t) :
    ∃ token run u id v grant,
      PostgresJobsetRunRegistry.pageThroughUsing
        (Identity.read link.evaluator.source link.evaluator.config) scope.toUTF8
        (item.origin.attempt.invocation - 1) item.origin.attempt.invocation 1 link.evaluator.config.allocation s =
          .ok #[(token, run)] u ∧ run.attempt = item.origin.attempt ∧
      IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse link.rule.authority) u = .ok id v ∧
      ScheduledObservation.inspectGroup link render scope token placement id v =
        .ok (some (grant, some (item, key))) t := by
  unfold authenticateTransfer at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨⟨_ | ⟨⟨token, run⟩, _ | ⟨head, tail⟩⟩⟩, u, page, ok⟩ := EST.bind_ok.mp ok
  · cases ok
  · dsimp only at ok
    split at ok
    case isFalse => cases ok
    rename_i same
    obtain ⟨id, v, parsed, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨_ | ⟨grant, _ | ⟨actual, address⟩⟩, _, inspected, ok⟩ := EST.bind_ok.mp ok
    · cases ok
    · cases ok
    dsimp only at ok
    split at ok
    case isFalse => cases ok
    rename_i matched
    cases ok
    obtain ⟨rfl, rfl⟩ := matched
    exact ⟨token, run, u, id, v, grant, page, same, parsed, inspected⟩
  · cases ok

variable {owner : Consumer} {client : WorkerDispatch.Client} {h handle : Control.DispatchHandle}
    {a b : Token} {cmd : Control.Command} {reply : Control.Reply}

/-- An answered worker command begins with the selected enrollment
and ends with the transport of its exact winning handle. -/
@[expose] public def Delivered (g : Group) (owner : Consumer) (row : HeldPage.Row)
    (h : Control.DispatchHandle) (cmd : Control.Command) (reply : Control.Reply) (a b : Token) : Prop :=
  h = ⟨row.call.key, row.call.operation, row.call.request.claimant, row.assignment, row.call.request.descriptor⟩ ∧
  row.call.request.claimant = owner.claimant ∧
  ∃ x y z view, g.Winner row a x ∧ owner.verify row x = .ok () y ∧
    Decision.read owner.writer g.config.pin owner.pool owner.limits row.call .managedWarm y =
      .ok view z ∧ view.entry = .pending (some row.assignment) ∧ view.winner = some ⟨row, true⟩ ∧
    view.receipt = some (.recorded (.granted row.assignment)) ∧ view.charged = some true ∧
    (owner.transport.send owner.scope h cmd).toIO z = .ok (.ok reply) b

/-- Connection does not authorize later commands. Each answered command
requires its own original transfer, grouped decision and live verification. -/
public theorem command_checked
    (connected : (g.checkedOwner owner).connect g.config.pin row handle s = .ok client t)
    (sent : WorkerDispatch.Sent client h cmd reply a b) :
    h = handle ∧ g.Delivered owner row h cmd reply a b := by
  obtain ⟨_, rfl, same, address, y, z, view, checked, decided, pending, won, recorded, held, out⟩ :=
    NamedRealizationConsumer.Postgres.ManagedWarm.Owner.command_checked connected sent
  change (g.current row *> owner.verify row) a = .ok () y at checked
  obtain ⟨⟨⟩, x, current, accepted⟩ := EST.bind_ok.mp checked
  have observed := winner current
  change row.call.request.claimant = owner.claimant at same
  refine ⟨rfl, ?_, same, x, y, z, view, observed, accepted, decided, pending, won, recorded, held, out⟩
  rw [same]
  exact address

open NamedEvaluationMaterialization.Postgres in
/-- With the scheduled callback installed, the evaluator inspection
returned this placement's intent and child key. The actual dispatch
uses its unique winning index and winning assignment in the full original group. -/
public theorem Delivered.scheduled {link : Postgres.ManagedWarm.GroupLink} {render : Render}
    {scope : String} {placement : EvaluationEnrollment.Placement}
    (sent : g.Delivered owner row h cmd reply a b)
    (installed : g.authenticate = authenticateTransfer link render scope placement) :
    ∃ token id grant item u v w,
    ∃ o : ManagedObservation.Observation g.rule g.config.limits item row.call.key,
    ∃ i : Fin g.rule.placements.size,
      ScheduledObservation.inspectGroup link render scope token placement id u =
        .ok (some (grant, some (item, row.call.key))) v ∧
      ManagedObservation.Observed (g.writer · true) g.config g.history g.scope g.rule
        item row.call.key o v w ∧
      o.winner = some (i, ⟨row, true⟩) ∧ (o.inputs i).intent = item ∧
      h = ⟨row.call.key, (o.inputs i).call.operation, (o.inputs i).call.request.claimant,
        row.assignment, (o.inputs i).call.request.descriptor⟩ ∧
      ∀ j, (o.inputs j).call.operation = h.dispatch.operation ↔ j = i := by
  obtain ⟨rfl, _, w, _, _, _, checked, _⟩ := sent
  obtain ⟨item, _, v, o, i, _, auth, observed, won, intent, callAtEq, unique⟩ := checked
  rw [installed] at auth
  obtain ⟨token, _, _, id, u, grant, _, _, _, inspected⟩ := transfer auth
  have opEq : row.call.operation = (o.inputs i).call.operation :=
    (congrArg (·.operation) callAtEq).trans (by cases row.assignment <;> rfl)
  have clEq : row.call.request.claimant = (o.inputs i).call.request.claimant :=
    (congrArg (·.request.claimant) callAtEq).trans (by cases row.assignment <;> rfl)
  have descEq : row.call.request.descriptor = (o.inputs i).call.request.descriptor :=
    (congrArg (·.request.descriptor) callAtEq).trans (by cases row.assignment <;> rfl)
  exact ⟨token, id, grant, item, u, v, w, o, i, inspected, observed, won, intent,
    by rw [opEq, clEq, descEq], unique⟩

/-- A visit that reported active progress. Terminal fast paths and
superseded holds make no such observation. -/
public def Active (g : Group) (owner : Consumer) (row : HeldPage.Row) (s t : Token) : Prop :=
  NamedRealizationConsumer.Postgres.ManagedWarm.visit (g.checkedOwner owner) g.config.pin row s = .ok .active t

open NamedRealizationConsumer.Postgres.ManagedWarm in
/-- Recover the original grant before connection and the actual bind
through that connection. The same check applies whenever the client
returns a reply to another command. -/
public theorem active_dispatch (ok : g.Active owner row s t) :
    ∃ grant : WorkerDispatch.Grant, ∃ client a b c d e before,
      owner.store.lookupGrantReceipt row.call.key row.call.operation row.call.request a =
        .ok (some (.recorded (.granted row.assignment))) b ∧
      owner.store.read grant.handle.key b = .ok before c ∧
      (g.checkedOwner owner).connect g.config.pin row grant.handle c = .ok client d ∧
      g.Delivered owner row grant.handle .bind (.binding .bound) d e ∧
      ∀ h cmd reply u v, WorkerDispatch.Sent client h cmd reply u v →
        h = grant.handle ∧ g.Delivered owner row h cmd reply u v := by
  unfold Active NamedRealizationConsumer.Postgres.ManagedWarm.visit at ok
  obtain ⟨view, _, _, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  split at ok
  case isTrue => cases ok
  obtain ⟨⟨_, work⟩, _, _, ok⟩ := EST.bind_ok.mp ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  obtain ⟨result, _, recovered, ok⟩ := EST.bind_ok.mp ok
  cases result <;> try cases ok
  rename_i grant
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  obtain ⟨seen, _, read, ok⟩ := EST.bind_ok.mp ok
  split at ok
  · split at ok <;> cases ok
  obtain ⟨client, d, connected, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨progress, _, advance, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  obtain ⟨e, _, _, bound, _⟩ := WorkerDispatch.advance_observed advance
  obtain ⟨_, delivered⟩ := command_checked connected bound
  obtain ⟨n, receipt, dispatch⟩ := (WorkerDispatch.recover_iff ..).mp recovered
  have eqAssign : n = row.assignment := by
    have handle := dispatch.symm.trans delivered.1
    exact congrArg (fun h : Control.DispatchHandle => h.dispatch.assignment) handle
  subst n
  exact ⟨grant, client, _, _, _, d, e, seen, receipt, read, connected, delivered,
    fun _ _ _ _ _ sent => command_checked connected sent⟩

/-- In cold grouped mode (`g.admissible = some check`), accepting an offer for
admission still recovers the original realization enrollment, authenticates the
evaluator transfer, observes an undecided grouped placement, verifies that the
configured owner supports the work, and requires `check owner.claimant` to
return `true`. Live dispatch (`active_dispatch`) still requires `checkedOwner`
and `owner.challenge`. -/
public theorem eligible_cold {g : Group} {check : UInt64 → IO Bool} {call : Decision.Call}
    {s t : Token} (cold : g.admissible = some check) (ok : g.eligible call s = .ok true t) :
    call.request.expected.isNone ∧ ¬isEvaluationRequest call.key.request ∧
    ∃ item u v w,
    ∃ o : ManagedObservation.Observation g.rule g.config.limits item call.key,
    ∃ i : Fin g.rule.placements.size, ∃ owner : Consumer, ∃ desc work,
      let scope := Identity.scope g.writer g.writer g.config .managedWarm
      Enrollment.recover (Identity.ledger g.writer scope) scope (ManagedObservation.originalCall call) s =
        .ok (some ⟨.realization item, (o.inputs i).id, (o.inputs i).worker⟩) u ∧
      g.authenticate item call.key u = .ok () v ∧
      ManagedObservation.Observed (g.writer · true) g.config g.history g.scope g.rule
        item call.key o v w ∧
      (o.inputs i).call.operation = call.operation ∧
      (o.views i).winner.isNone ∧ (o.views i).receipt.isNone ∧
      g.owners.find? (·.claimant == call.request.claimant) = some owner ∧
      Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor = .ok (desc, work) ∧
      owner.supports work = true ∧
      check owner.claimant w = .ok true t := by
  unfold Group.eligible at ok
  split at ok
  case isTrue => cases ok
  rename_i valid
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at valid
  have expNone : call.request.expected.isNone := by
    cases h : call.request.expected <;> simp_all
  have notEval : ¬isEvaluationRequest call.key.request := by
    intro h; rw [h] at valid; cases valid.2
  obtain ⟨_ | view, w, cmp, ok⟩ := EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i undecided
  simp only [Bool.and_eq_true] at undecided
  obtain ⟨owner, x, foundOwner, ok⟩ := EST.bind_ok.mp ok
  cases interp : Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor with
  | error _ => rw [interp] at ok; cases ok
  | ok pair =>
    rcases pair with ⟨desc, work⟩
    rw [interp] at ok
    dsimp only at ok
    split at ok
    case isFalse => cases ok
    rename_i supp
    rw [cold] at ok
    unfold Group.ownerFor at foundOwner
    cases hfind : g.owners.find? (·.claimant == call.request.claimant) with
    | none => rw [hfind] at foundOwner; cases foundOwner
    | some foundOwn =>
      rw [hfind] at foundOwner
      cases foundOwner
      unfold Group.comparison at cmp
      obtain ⟨_ | expected, u, recovered, rest⟩ := EST.bind_ok.mp cmp
      · cases rest
      obtain ⟨entry, id, worker⟩ := expected
      cases entry with
      | evaluation => cases rest
      | realization item =>
        obtain ⟨⟨⟩, v, authenticated, rest⟩ := EST.bind_ok.mp rest
        obtain ⟨o, w1, grouped, rest⟩ := EST.bind_ok.mp rest
        dsimp only at rest
        cases found : Fin.find? (n := g.rule.placements.size)
            (fun i => decide ((o.inputs i).call.operation = call.operation)) with
        | none => rw [found] at rest; cases rest
        | some i =>
          rw [found] at rest
          dsimp only at rest
          split at rest
          case isFalse => cases rest
          rename_i same
          cases rest
          simp only [Bool.and_eq_true, beq_iff_eq] at same
          obtain ⟨rfl, rfl⟩ := same
          have opEq := of_decide_eq_true (Fin.find?_eq_some_iff.mp found).1
          exact ⟨expNone, notEval, item, u, v, w, o, i, owner, desc, work,
            recovered, authenticated, ManagedObservation.observedGroup grouped,
            opEq, by simp [undecided.1], by simp [undecided.2], rfl, rfl, supp, ok⟩

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group
