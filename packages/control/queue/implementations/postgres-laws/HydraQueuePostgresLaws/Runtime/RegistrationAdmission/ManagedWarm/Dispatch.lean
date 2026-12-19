module

public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraQueuePostgresLaws.RegistrationAdmission.ManagedWarm.Group
public import HydraRegistryPostgres.JobsetRunRegistry
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import all HydraCompletionPostgres.ResourceReserved
import all HydraWorkerLaws.WorkerDispatch.Observation
import HydraFoundationProof.WP
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.ManagedWarm

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group

open Hydra.Agent Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization
open NamedRealizationConsumer.Postgres
open RealizationHandoff (SelectedIntent)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Consumer" => NamedRealizationConsumer.Postgres.ManagedWarm.Owner

open Std.Do Hydra.WP

set_option experimental.vcgen true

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
  have hwin : ∃ item id' worker' u v,
      ∃ o : ManagedObservation.Observation g.rule g.config.limits item row.call.key,
      ∃ i : Fin g.rule.placements.size, ∃ view,
      Enrollment.recover (Identity.ledger g.writer (Identity.scope g.writer g.writer g.config .managedWarm))
        (Identity.scope g.writer g.writer g.config .managedWarm) (ManagedObservation.originalCall row.call) s =
        .ok (some ⟨.realization item, id', worker'⟩) u ∧
      g.authenticate item row.call.key u = .ok () v ∧
      ManagedObservation.observe (g.writer · true) g.config g.history g.scope g.rule
        item row.call.key v = .ok o t ∧
      o.views i = view ∧
      view.winner = some ⟨row, true⟩ ∧
      Fin.find? (n := g.rule.placements.size)
        (fun i => decide ((o.inputs i).call.operation = row.call.operation)) = some i ∧
      id' = (o.inputs i).id ∧ worker' = (o.inputs i).worker := by
    apply Triple.of_ok ok
    unfold current comparison
    vcgen
    · subst_vars
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
      rename_i expected item hexp _ _ hauth _ hobs i hfind hrec h1 h2
      rcases expected with ⟨_, _, _⟩
      dsimp only at hexp h1
      subst hexp
      exact ⟨_, _, _, _, _, _, _, _, hrec, hauth, hobs, rfl, h2.2, hfind, h1.1.symm, h1.2.symm⟩
  rcases hwin with ⟨item, id', worker', u, v, o, i, view,
    recovered, authenticated, grouped, hview, hwon, found, hid, hworker⟩
  have winner : o.winner.map Prod.snd = some ⟨row, true⟩ := by
    have hc := (o.coherent i).2.1
    rw [hview, hwon] at hc
    exact hc.symm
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
    rw [hid, hworker] at recovered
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
      Successor.Observation.inspectAnyGroup link render scope token placement id v =
        .ok (some (grant, some (item, key))) t := by
  apply Triple.of_ok ok
  unfold authenticateTransfer
  vcgen
  · subst_vars
    rename_i arr u hpage token run hlist hrun hparse _ fst _ _ hmatch hinspect
    have harr : arr = #[(token, run)] := Array.ext' (by simpa using hlist)
    rw [harr] at hpage
    have hio : ∀ v, IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse link.rule.authority) v = .ok id v := by
      intro v; apply Triple.ok_of; vcgen <;> simp_all
    obtain ⟨rfl, rfl⟩ := hmatch
    exact ⟨token, run, u, id, u, fst, hpage, hrun, hio u, hinspect⟩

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
  have hcurr : ∃ x, g.current row a = .ok () x ∧ owner.verify row x = .ok () y := by
    change (g.current row >>= fun _ => owner.verify row) a = .ok () y at checked
    apply Triple.of_ok checked
    vcgen
    subst_vars
    exact ⟨_, by assumption, by assumption⟩
  obtain ⟨x, current, accepted⟩ := hcurr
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
      Successor.Observation.inspectAnyGroup link render scope token placement id u =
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
  apply Triple.of_ok ok
  unfold NamedRealizationConsumer.Postgres.ManagedWarm.visit
  vcgen
  all_goals try (exfalso; grind)
  · subst_vars
    obtain ⟨e, _, _, bound, _⟩ := WorkerDispatch.advance_observed (by assumption)
    obtain ⟨_, delivered⟩ := command_checked (by assumption) bound
    obtain ⟨n, receipt, dispatch⟩ := (WorkerDispatch.recover_iff ..).mp (by assumption)
    have eqAssign : n = row.assignment := by
      have handle := dispatch.symm.trans delivered.1
      exact congrArg (fun h : Control.DispatchHandle => h.dispatch.assignment) handle
    subst n
    exact ⟨_, _, _, _, _, _, _, _, receipt, by assumption, by assumption, delivered,
      fun _ _ _ _ _ sent => command_checked (by assumption) sent⟩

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
  have helig :
      call.request.expected.isNone ∧ ¬isEvaluationRequest call.key.request ∧
      ∃ item id' worker' u v w,
        ∃ o : ManagedObservation.Observation g.rule g.config.limits item call.key,
        ∃ i : Fin g.rule.placements.size, ∃ owner : Consumer, ∃ desc work,
        let scope := Identity.scope g.writer g.writer g.config .managedWarm
        Enrollment.recover (Identity.ledger g.writer scope) scope (ManagedObservation.originalCall call) s =
          .ok (some ⟨.realization item, id', worker'⟩) u ∧
        g.authenticate item call.key u = .ok () v ∧
        ManagedObservation.observe (g.writer · true) g.config g.history g.scope g.rule
          item call.key v = .ok o w ∧
        (o.inputs i).id = id' ∧ (o.inputs i).worker = worker' ∧
        (o.inputs i).call.operation = call.operation ∧
        (o.views i).winner.isNone ∧ (o.views i).receipt.isNone ∧
        g.owners.find? (·.claimant == call.request.claimant) = some owner ∧
        Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor = .ok (desc, work) ∧
        owner.supports work = true ∧
        check owner.claimant w = .ok true t := by
    apply Triple.of_ok ok
    unfold Group.eligible Group.comparison Group.ownerFor
    rw [cold]
    vcgen
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isNone_iff_eq_none] at *
      simp_all
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at *
      simp_all
    · subst_vars
      simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, Bool.not_eq_true,
        Option.isNone_iff_eq_none, beq_iff_eq] at *
      rename_i expected item hexp _ _ hauth _ hobs i hfind hown desc work hinterp hsupp _ hrec hchk _ h1 h2
      rcases expected with ⟨_, _, _⟩
      dsimp only at hexp h1
      subst hexp
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, hrec, hauth, hobs, h1.1, h1.2,
        (Fin.find?_eq_some_iff.mp hfind).1 |> of_decide_eq_true,
        h2.1, h2.2, hown, hinterp, hsupp, hchk⟩
  rcases helig with ⟨expNone, notEval, item, id', worker', u, v, w, o, i, owner, desc, work,
    recovered, authenticated, grouped, hid, hworker, opEq, noneWin, noneRec, foundOwn, interp, supp, ok⟩
  rw [← hid, ← hworker] at recovered
  exact ⟨expNone, notEval, item, u, v, w, o, i, owner, desc, work,
    recovered, authenticated, ManagedObservation.observedGroup grouped,
    opEq, noneWin, noneRec, foundOwn, interp, supp, ok⟩

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group
