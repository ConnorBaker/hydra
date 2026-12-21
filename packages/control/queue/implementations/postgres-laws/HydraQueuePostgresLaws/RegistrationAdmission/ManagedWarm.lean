module

public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Replan
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraCompletionApi.ReservedEvidence
public import HydraCompletionApi.LaunchRecovery
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraFoundationProof.WP
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Replan
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import all HydraCompletionPostgres.ResourceReserved
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm

set_option experimental.vcgen true

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres Hydra.Agent Hydra.WP Std.WP

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Even after reservation, a returned grant result requires the retained
expectation, original point check and route observation, in order. This
says nothing about the route remaining available through the grant. -/
public theorem Target.granted {target : Target} {source writer c limit}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray} {call : Call} {a b result}
    (ok : ((target.port source writer c limit).guardedUsing store).grant
      call.key call.operation call.request a = .ok result b) :
    let s := Identity.scope source writer c .managedWarm
    let tx := Identity.ledger writer s
    target.accepts call ∧ ∃ item u v ready w,
      Enrollment.recover tx s call a = .ok (some item) u ∧ item.worker = target.worker ∧
      (PostgresAdmission.port tx s (Identity.read source c) limit (fun _ => some item)).check
        call u = .ok true v ∧ target.available v = .ok ready w ∧ ready call ∧
      store.grant call.key call.operation call.request w = .ok result b := by
  obtain ⟨w, checked, sent⟩ := RegistrationAdmission.Port.grantedUsing (call := call) ok
  apply Triple.of_ok checked; simp only [port]; vcgen <;> try (exfalso; grind)
  · grind
  · simp only [beq_iff_eq] at *; subst_vars
    exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, sent⟩

-- Both admission profiles recover the same protected caller before
-- attaching the fleet-wide store and reading its resource vector.

/-- The protected point read and the live group check precede each grant. -/
public theorem Group.granted {g : Group} {call : Decision.Call} {limit a b result}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    (ok : (((g.port limit).admission g.eligibility).guardedUsing store).grant
        call.key call.operation call.request a = .ok result b) :
    ∃ u v, (g.port limit).check call a = .ok true u ∧
      g.eligible call u = .ok true v ∧
      store.grant call.key call.operation call.request v = .ok result b :=
  RegistrationAdmission.Port.grantedEligible (call := call) ok

namespace Replan

open Hydra.Agent Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization
open NamedRealizationConsumer.Postgres
open RealizationHandoff (SelectedIntent)

/-- A replacement grant at `nextAssign` is returned only after observing a
pending held grant on `targetClaimant`, atomically fencing it as `.unused` in
the launch journal, releasing its held slot, checking `admissible fallback`,
and committing `store.grant` with `expected := some a` at `nextAssign = a + 1`. -/
public theorem replanned_after_unused_retirement
    {writer config history scope rule item key targetClaimant fallback admissible openPool}
    {nextClaimant op nextAssign s t}
    (ok : retireAndReplan writer config history scope rule item key targetClaimant
      fallback admissible openPool s = .ok (.replanned nextClaimant op nextAssign) t) :
    fallback = some nextClaimant ∧
    ∃ o winIdx grant u journal store v w x y nextIdx,
      ManagedObservation.Observed (writer · true) config history scope rule item key o s u ∧
      o.winner = some (winIdx, grant) ∧
      o.entry = .pending (some grant.row.assignment) ∧
      grant.held = true ∧
      grant.row.call.request.claimant = targetClaimant ∧
      openPool targetClaimant u = .ok (journal, store) v ∧
      journal.retire key
        ⟨grant.row.call.operation, targetClaimant, grant.row.assignment, grant.row.call.request.descriptor⟩ v =
        .ok .unused w ∧
      store.release key grant.row.assignment w = .ok true x ∧
      nextIdx ≠ winIdx ∧
      (o.inputs nextIdx).call.request.claimant = nextClaimant ∧
      (o.inputs nextIdx).call.operation = op ∧
      admissible nextClaimant x = .ok true y ∧
      store.grant key op {(o.inputs nextIdx).call.request with expected := some grant.row.assignment} y =
        .ok (.grant (.recorded (.granted nextAssign))) t ∧
      nextAssign = grant.row.assignment + 1 := by
  apply Triple.of_ok ok; unfold retireAndReplan retireTarget retireUnused; vcgen
  all_goals try (exfalso; grind)
  · grind
  · obtain ⟨rfl, rfl, rfl⟩ := Outcome.replanned.inj ‹_›
    subst_vars
    have hfound := of_decide_eq_true (Fin.find?_eq_some_iff.mp ‹Fin.findSome? _ = some _›).1
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, ManagedObservation.observedGroup ‹_›,
      ‹_›, by grind, by grind, by grind, ‹_›, ‹_›, ‹_›,
      hfound.1, hfound.2, rfl, ‹_›, ‹_›, by grind⟩

/-- A replacement grant after vanished-Pod loss is issued only after observing
a pending held grant on `targetClaimant`, confirming the exact recorded worker
instance equals `vanishedActor`, retiring the claim as `.claimed`
(`retired-claimed`), recording external quiescence `evidence`, releasing the
held slot, checking `admissible fallback`, and granting `nextAssign = a + 1`. -/
public theorem replanned_after_claimed_loss {Actor : Type} [BEq Actor] [LawfulBEq Actor]
    {writer config history scope rule item key targetClaimant} {vanishedActor : Actor}
    {evidence fallback admissible openPool}
    {nextClaimant op nextAssign s t}
    (ok : retireClaimedAndReplan writer config history scope rule item key targetClaimant
      vanishedActor evidence fallback admissible openPool s =
        .ok (.replanned nextClaimant op nextAssign) t) :
    fallback = some nextClaimant ∧
    ∃ o winIdx grant u journal store readInstance managed perm
      v₁ v₂ v₃ v₄ v₅ v₆ v₇ nextIdx,
      ManagedObservation.Observed (writer · true) config history scope rule item key o s u ∧
      o.winner = some (winIdx, grant) ∧
      o.entry = .pending (some grant.row.assignment) ∧
      grant.held = true ∧
      grant.row.call.request.claimant = targetClaimant ∧
      openPool targetClaimant u = .ok (journal, store, readInstance) v₁ ∧
      journal.managed = some managed ∧
      let d : GrantRecovery.Dispatch UInt64 UInt64 String :=
        ⟨grant.row.call.operation, targetClaimant, grant.row.assignment, grant.row.call.request.descriptor⟩
      managed.read key d v₁ = .ok (some perm) v₂ ∧
      readInstance key d perm.identity v₂ = .ok (some vanishedActor) v₃ ∧
      journal.retire key d v₃ = .ok .claimed v₄ ∧
      managed.recordQuiet key d ⟨perm.identity, evidence⟩ v₄ = .ok true v₅ ∧
      store.release key grant.row.assignment v₅ = .ok true v₆ ∧
      nextIdx ≠ winIdx ∧
      (o.inputs nextIdx).call.request.claimant = nextClaimant ∧
      (o.inputs nextIdx).call.operation = op ∧
      admissible nextClaimant v₆ = .ok true v₇ ∧
      store.grant key op {(o.inputs nextIdx).call.request with expected := some grant.row.assignment} v₇ =
        .ok (.grant (.recorded (.granted nextAssign))) t ∧
      nextAssign = grant.row.assignment + 1 := by
  apply Triple.of_ok ok; unfold retireClaimedAndReplan retireTarget retireClaimed; vcgen
  all_goals try (exfalso; grind)
  · grind
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at *
    obtain ⟨rfl, rfl, rfl⟩ := ClaimedLossOutcome.replanned.inj ‹_›
    subst_vars
    have hfound := of_decide_eq_true (Fin.find?_eq_some_iff.mp ‹Fin.findSome? _ = some _›).1
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ManagedObservation.observedGroup ‹_›, ‹_›, by grind, by grind, by grind,
      ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hfound.1, hfound.2, rfl, ‹_›, ‹_›, by grind⟩

end Replan

namespace Group

open Hydra.Agent Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization
open NamedRealizationConsumer.Postgres
open RealizationHandoff (SelectedIntent)

local notation "Consumer" => NamedRealizationConsumer.Postgres.ManagedWarm.Owner

/-- A selected lane comes either from a single-lane group or uniquely from the
lane in a shared fleet whose embedded report policy bytes match `item.evidence`. -/
public theorem selectLane_exact {lanes : Array Lane} {item : SelectedIntent} {lane : Lane}
    (ok : selectLane lanes item = .ok lane) :
    lanes = #[lane] ∨
    ∃ hex, policyHex item = .ok hex ∧
      lanes.filter (fun l => l.policyBytes.any (fun bytes => Hydra.Sql.encodeBlob bytes == hex)) = #[lane] := by
  unfold selectLane at ok
  rcases hlist : lanes.toList with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · simp [hlist, Bind.bind, Except.bind] at ok; cases h : policyHex item <;> simp [h] at ok
  · simp [hlist] at ok; cases ok; exact .inl (Array.ext' (by simpa using hlist))
  · right
    simp [hlist, Bind.bind, Except.bind] at ok
    cases h : policyHex item with
    | error e => simp [h] at ok
    | ok hex =>
      simp only [h] at ok
      have hfilt_eq : (lanes.filter fun l =>
          l.policyBytes.any (fun bytes => Hydra.Sql.encodeBlob bytes == hex)).toList =
          (a :: b :: tail).filter (fun l =>
            l.policyBytes.any (fun bytes => Hydra.Sql.encodeBlob bytes == hex)) := by
        rw [← hlist, Array.toList_filter]
      rw [← hfilt_eq] at ok
      rcases hfilt : (lanes.filter fun l =>
          l.policyBytes.any (fun bytes => Hydra.Sql.encodeBlob bytes == hex)).toList with _ | ⟨x, _ | _⟩
      · rw [hfilt] at ok; cases ok
      · rw [hfilt] at ok; cases ok; exact ⟨hex, rfl, Array.ext' (by simpa using hfilt)⟩
      · rw [hfilt] at ok; cases ok

variable {g : Group} {row : HeldPage.Row} {s t : World}

/-- The exact registration, lane selection, evaluator authentication and grouped
comparison that a held visit performed before checking its worker endpoint, for
any winning assignment (including replacement assignments after unused retirement). -/
@[expose] public def Winner (g : Group) (row : HeldPage.Row) (s t : World) : Prop :=
  let scope := Identity.scope g.writer g.writer g.config .managedWarm
  ∃ item lane u v,
    ∃ o : ManagedObservation.Observation lane.rule g.config.limits item row.call.key,
    ∃ i : Fin lane.rule.placements.size,
      Enrollment.recover (Identity.ledger g.writer scope) scope (ManagedObservation.originalCall row.call) s =
        .ok (some ⟨.realization item, (o.inputs i).id, (o.inputs i).worker⟩) u ∧
      selectLane g.lanes item = .ok lane ∧
      lane.authenticate item row.call.key u = .ok () v ∧
      ManagedObservation.Observed (g.writer · true) g.config g.history g.scope lane.rule
        item row.call.key o v t ∧
      o.winner = some (i, ⟨row, true⟩) ∧
      (o.inputs i).intent = item ∧
      row.call = ManagedObservation.callAt (o.inputs i).call row.assignment ∧
      ∀ j, (o.inputs j).call.operation = row.call.operation ↔ j = i

private theorem winner (ok : g.current row s = .ok () t) : Winner g row s t := by
  have hwin : ∃ item lane id' worker' u v,
      ∃ o : ManagedObservation.Observation lane.rule g.config.limits item row.call.key,
      ∃ i : Fin lane.rule.placements.size, ∃ view,
      Enrollment.recover (Identity.ledger g.writer (Identity.scope g.writer g.writer g.config .managedWarm))
        (Identity.scope g.writer g.writer g.config .managedWarm) (ManagedObservation.originalCall row.call) s =
        .ok (some ⟨.realization item, id', worker'⟩) u ∧
      selectLane g.lanes item = .ok lane ∧
      lane.authenticate item row.call.key u = .ok () v ∧
      ManagedObservation.observe (g.writer · true) g.config g.history g.scope lane.rule
        item row.call.key v = .ok o t ∧
      o.views i = view ∧ view.winner = some ⟨row, true⟩ ∧
      Fin.find? (n := lane.rule.placements.size)
        (fun i => decide ((o.inputs i).call.operation = row.call.operation)) = some i ∧
      id' = (o.inputs i).id ∧ worker' = (o.inputs i).worker := by
    apply Triple.of_ok ok; unfold current comparison; vcgen; subst_vars
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
    rename_i expected item hexp hlane lane _ hauth _ hobs i hfind hrec h1 h2
    rcases expected with ⟨_, _, _⟩; dsimp only at hexp h1; subst hexp
    exact ⟨_, _, _, _, _, _, _, _, _, hrec, hlane, hauth, hobs, rfl, h2.2, hfind, h1.1.symm, h1.2.symm⟩
  rcases hwin with ⟨item, lane, id', worker', u, v, o, i, view,
    recovered, hlane, authenticated, grouped, hview, hwon, found, hid, hworker⟩
  have wEq : o.winner.map Prod.snd = some ⟨row, true⟩ := by
    have hc := (o.coherent i).2.1; rw [hview, hwon] at hc; exact hc.symm
  cases selected : o.winner with
  | none => rw [selected] at wEq; contradiction
  | some result =>
    obtain ⟨j, grant⟩ := result; rw [selected] at wEq
    obtain rfl : grant = ⟨row, true⟩ := Option.some.inj wEq
    obtain ⟨callAtEq, _, intent, _, _, _, unique⟩ := o.unique selected
    have eq := (unique i).mp (of_decide_eq_true (Fin.find?_eq_some_iff.mp found).1)
    subst j; rw [hid, hworker] at recovered
    exact ⟨item, lane, u, v, o, i, recovered, hlane, authenticated,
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
  apply Triple.of_ok ok; unfold authenticateTransfer; vcgen; subst_vars
  rename_i arr u hpage token run hlist hrun hparse _ fst _ _ hmatch hinspect
  rw [show arr = #[(token, run)] from Array.ext' (by simpa using hlist)] at hpage
  obtain ⟨rfl, rfl⟩ := hmatch
  exact ⟨token, run, u, _, u, fst, hpage, hrun,
    by rw [hparse, IO.ofExcept_ok_eq (ε := String), EIO.pure_eq], hinspect⟩

variable {owner : Consumer} {client : WorkerDispatch.Client} {h handle : Control.DispatchHandle}
    {a b : World} {cmd : Control.Command} {reply : Control.Reply}

/-- An answered worker command begins with the selected enrollment
and ends with the transport of its exact winning handle. -/
@[expose] public def Delivered (g : Group) (owner : Consumer) (row : HeldPage.Row)
    (h : Control.DispatchHandle) (cmd : Control.Command) (reply : Control.Reply) (a b : World) : Prop :=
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
  obtain ⟨x, current, accepted⟩ : ∃ x, g.current row a = .ok () x ∧ owner.verify row x = .ok () y := by
    change (g.current row >>= fun _ => owner.verify row) a = .ok () y at checked
    apply Triple.of_ok checked; vcgen; subst_vars; exact ⟨_, ‹_›, ‹_›⟩
  change row.call.request.claimant = owner.claimant at same
  refine ⟨rfl, ?_, same, x, y, z, view, winner current, accepted, decided, pending, won, recorded, held, out⟩
  rw [same]; exact address

open NamedEvaluationMaterialization.Postgres in
/-- With the scheduled callback installed on a single-lane group, the evaluator
inspection returned this placement's intent and child key. The actual dispatch
uses its unique winning index and winning assignment in the full original group. -/
public theorem Delivered.scheduled {link : Postgres.ManagedWarm.GroupLink} {render : Render}
    {scope : String} {placement : EvaluationEnrollment.Placement} {pb vp rule}
    (sent : g.Delivered owner row h cmd reply a b)
    (installed : g.lanes = #[⟨rule, pb, vp, authenticateTransfer link render scope placement⟩]) :
    ∃ token id grant item u v w,
    ∃ o : ManagedObservation.Observation rule g.config.limits item row.call.key,
    ∃ i : Fin rule.placements.size,
      Successor.Observation.inspectAnyGroup link render scope token placement id u =
        .ok (some (grant, some (item, row.call.key))) v ∧
      ManagedObservation.Observed (g.writer · true) g.config g.history g.scope rule
        item row.call.key o v w ∧
      o.winner = some (i, ⟨row, true⟩) ∧ (o.inputs i).intent = item ∧
      h = ⟨row.call.key, (o.inputs i).call.operation, (o.inputs i).call.request.claimant,
        row.assignment, (o.inputs i).call.request.descriptor⟩ ∧
      ∀ j, (o.inputs j).call.operation = h.dispatch.operation ↔ j = i := by
  obtain ⟨rfl, _, w, _, _, _, ⟨item, lane, _, v, o, i, _, hsel, auth, observed, won, intent, callAtEq, unique⟩, _⟩ := sent
  rw [installed] at hsel
  have hlane : lane = ⟨rule, pb, vp, authenticateTransfer link render scope placement⟩ := by
    simp only [selectLane, pure, Except.pure] at hsel
    exact (Except.ok.inj hsel).symm
  cases hlane
  obtain ⟨token, _, _, id, u, grant, _, _, _, inspected⟩ := transfer auth
  refine ⟨token, id, grant, item, u, v, w, o, i, inspected, observed, won, intent, ?_, unique⟩
  rw [congrArg (·.operation) callAtEq, congrArg (·.request.claimant) callAtEq,
    congrArg (·.request.descriptor) callAtEq]
  cases row.assignment <;> rfl

/-- A visit that reported active progress. Terminal fast paths and
superseded holds make no such observation. -/
public def Active (g : Group) (owner : Consumer) (row : HeldPage.Row) (s t : World) : Prop :=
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
  apply Triple.of_ok ok; unfold NamedRealizationConsumer.Postgres.ManagedWarm.visit; vcgen
  all_goals try (exfalso; grind)
  subst_vars
  obtain ⟨e, _, _, bound, _⟩ := WorkerDispatch.advance_observed ‹_›
  obtain ⟨_, delivered⟩ := command_checked ‹_› bound
  obtain ⟨n, receipt, dispatch⟩ := (WorkerDispatch.recover_iff ..).mp ‹_›
  cases (congrArg (fun h : Control.DispatchHandle => h.dispatch.assignment) (dispatch.symm.trans delivered.1))
  exact ⟨_, _, _, _, _, _, _, _, receipt, ‹_›, ‹_›, delivered,
    fun _ _ _ _ _ sent => command_checked ‹_› sent⟩

/-- In cold grouped mode (`g.admissible = some check`), accepting an offer for
admission still recovers the original realization enrollment, resolves the lane,
authenticates the evaluator transfer, observes an undecided grouped placement,
verifies that the configured owner supports the work, and requires `check
owner.claimant` to return `true`. Live dispatch (`active_dispatch`) still
requires `checkedOwner` and `owner.challenge`. -/
public theorem eligible_cold {g : Group} {check : UInt64 → IO Bool} {call : Decision.Call}
    {s t : World} (cold : g.admissible = some check) (ok : g.eligible call s = .ok true t) :
    call.request.expected.isNone ∧ ¬isEvaluationRequest call.key.request ∧
    ∃ item lane u v w,
    ∃ o : ManagedObservation.Observation lane.rule g.config.limits item call.key,
    ∃ i : Fin lane.rule.placements.size, ∃ owner : Consumer, ∃ desc work,
      let scope := Identity.scope g.writer g.writer g.config .managedWarm
      Enrollment.recover (Identity.ledger g.writer scope) scope (ManagedObservation.originalCall call) s =
        .ok (some ⟨.realization item, (o.inputs i).id, (o.inputs i).worker⟩) u ∧
      selectLane g.lanes item = .ok lane ∧
      lane.authenticate item call.key u = .ok () v ∧
      ManagedObservation.Observed (g.writer · true) g.config g.history g.scope lane.rule
        item call.key o v w ∧
      (o.inputs i).call.operation = call.operation ∧
      (o.views i).winner.isNone ∧ (o.views i).receipt.isNone ∧
      g.owners.find? (·.claimant == call.request.claimant) = some owner ∧
      Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor = .ok (desc, work) ∧
      owner.supports work = true ∧
      check owner.claimant w = .ok true t := by
  apply Triple.of_ok ok; unfold Group.eligible Group.comparison Group.ownerFor; rw [cold]; vcgen
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isNone_iff_eq_none] at *; simp_all
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at *; simp_all
  · subst_vars
    simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, Bool.not_eq_true,
      Option.isNone_iff_eq_none, beq_iff_eq] at *
    rename_i expected item hexp hlane _ _ hauth _ hobs i hfind hown desc work hinterp hsupp _ hrec hchk _ h1 h2
    rcases expected with ⟨_, _, _⟩; dsimp only at hexp h1; subst hexp
    rw [← h1.1, ← h1.2] at hrec
    exact ⟨item, _, _, _, _, _, i, owner, desc, work, hrec, hlane, hauth,
      ManagedObservation.observedGroup hobs,
      (Fin.find?_eq_some_iff.mp hfind).1 |> of_decide_eq_true,
      h2.1, h2.2, hown, hinterp, hsupp, hchk⟩

end Group

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm
