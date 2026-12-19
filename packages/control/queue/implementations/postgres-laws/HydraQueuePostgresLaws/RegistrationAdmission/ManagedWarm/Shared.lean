module

public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Shared
public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundationProof.WP
public import Lean.Data.Json
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Shared
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.ManagedWarm

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm

open Hydra.Agent Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization

open NamedRealizationConsumer.Postgres

open RealizationHandoff (SelectedIntent)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Decision.Call

local notation "Consumer" => NamedRealizationConsumer.Postgres.ManagedWarm.Owner

local notation "Token" => ST.Internal.Void IO.RealWorld

namespace Shared

/-- A matched lane comes from `lanes` and has the exact encoded policy embedded in
`item.evidence`; no other lane in `lanes` shares that policy. -/
public theorem laneFor_exact {lanes : Array SharedLane} {item : SelectedIntent} {lane : SharedLane}
    (ok : laneFor lanes item = .ok lane) :
    ∃ hex, policyHex item = .ok hex ∧
      lanes.filter (fun l => Hydra.Sql.encodeBlob l.policyBytes == hex) = #[lane] := by
  unfold laneFor at ok
  cases h : policyHex item with
  | error e => simp [h, Bind.bind, Except.bind] at ok
  | ok hex =>
    rw [h] at ok
    change (match (lanes.filter fun lane => Hydra.Sql.encodeBlob lane.policyBytes == hex).toList with
      | [lane] => Except.ok lane
      | [] => Except.error _
      | _ => Except.error _) = Except.ok lane at ok
    cases hlist : (lanes.filter fun l => Hydra.Sql.encodeBlob l.policyBytes == hex).toList with
    | nil => rw [hlist] at ok; cases ok
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hlist] at ok
        cases ok
        refine ⟨hex, rfl, ?_⟩
        apply Array.ext'
        simpa using hlist
      | cons b tail => rw [hlist] at ok; cases ok

/-- Every grant admitted on a shared fleet passed the protected registration
point check and the per-lane eligibility check. -/
public theorem granted {s : Shared} {call : Call} {limit a b result}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    (ok : (((s.port limit).admission s.eligibility).guardedUsing store).grant
        call.key call.operation call.request a = .ok result b) :
    ∃ u v, (s.port limit).check call a = .ok true u ∧
      s.eligible call u = .ok true v ∧
      store.grant call.key call.operation call.request v = .ok result b :=
  RegistrationAdmission.Port.grantedEligible (call := call) ok

/-- The exact lane selection, authentication and grouped winner check performed
before contacting the worker endpoint. -/
@[expose] public def Winner (s : Shared) (row : HeldPage.Row) (a b : Token) : Prop :=
  let sc := Identity.scope s.writer s.writer s.config .managedWarm
  ∃ item lane u v,
    ∃ o : ManagedObservation.Observation lane.rule s.config.limits item row.call.key,
    ∃ i : Fin lane.rule.placements.size,
      Enrollment.recover (Identity.ledger s.writer sc) sc (ManagedObservation.originalCall row.call) a =
        .ok (some ⟨.realization item, (o.inputs i).id, (o.inputs i).worker⟩) u ∧
      laneFor s.lanes item = .ok lane ∧
      lane.authenticate item row.call.key u = .ok () v ∧
      ManagedObservation.Observed (s.writer · true) s.config s.history s.scope lane.rule
        item row.call.key o v b ∧
      o.winner = some (i, ⟨row, true⟩) ∧
      (o.inputs i).intent = item ∧
      row.call = ManagedObservation.callAt (o.inputs i).call row.assignment ∧
      ∀ j, (o.inputs j).call.operation = row.call.operation ↔ j = i

private theorem winner {s : Shared} {row : HeldPage.Row} {a b : Token}
    (ok : s.current row a = .ok () b) : Winner s row a b := by
  have hwin : ∃ item lane id' worker' u v,
      ∃ o : ManagedObservation.Observation lane.rule s.config.limits item row.call.key,
      ∃ i : Fin lane.rule.placements.size, ∃ view,
      Enrollment.recover (Identity.ledger s.writer (Identity.scope s.writer s.writer s.config .managedWarm))
        (Identity.scope s.writer s.writer s.config .managedWarm) (ManagedObservation.originalCall row.call) a =
        .ok (some ⟨.realization item, id', worker'⟩) u ∧
      laneFor s.lanes item = .ok lane ∧
      lane.authenticate item row.call.key u = .ok () v ∧
      ManagedObservation.observe (s.writer · true) s.config s.history s.scope lane.rule
        item row.call.key v = .ok o b ∧
      o.views i = view ∧
      view.winner = some ⟨row, true⟩ ∧
      Fin.find? (n := lane.rule.placements.size)
        (fun i => decide ((o.inputs i).call.operation = row.call.operation)) = some i ∧
      id' = (o.inputs i).id ∧ worker' = (o.inputs i).worker := by
    apply Triple.of_ok ok
    unfold current comparison
    vcgen
    · subst_vars
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
      rename_i expected item hexp hlane _ _ hauth _ hobs i hfind hrec h1 h2
      rcases expected with ⟨_, _, _⟩
      dsimp only at hexp h1
      subst hexp
      exact ⟨_, _, _, _, _, _, _, _, _, hrec, hlane, hauth, hobs, rfl, h2.2, hfind, h1.1.symm, h1.2.symm⟩
  rcases hwin with ⟨item, lane, id', worker', u, v, o, i, view,
    recovered, hlane, authenticated, grouped, hview, hwon, found, hid, hworker⟩
  have wEq : o.winner.map Prod.snd = some ⟨row, true⟩ := by
    have hc := (o.coherent i).2.1
    rw [hview, hwon] at hc
    exact hc.symm
  cases selected : o.winner with
  | none => rw [selected] at wEq; contradiction
  | some result =>
    obtain ⟨j, grant⟩ := result
    rw [selected] at wEq
    obtain rfl : grant = ⟨row, true⟩ := Option.some.inj wEq
    obtain ⟨callAtEq, _, intent, _, _, _, unique⟩ := o.unique selected
    have opEq := of_decide_eq_true (Fin.find?_eq_some_iff.mp found).1
    have eq := (unique i).mp opEq
    subst j
    rw [hid, hworker] at recovered
    exact ⟨item, lane, u, v, o, i, recovered, hlane, authenticated,
      ManagedObservation.observedGroup grouped, selected, intent, callAtEq, unique⟩

/-- Every answered worker command through `checkedOwner` rechecked the unique
originating lane's enrollment, authentication, winner decision at `row.assignment`,
and live worker verification. -/
public theorem command_checked {s : Shared} {owner : Consumer} {row : HeldPage.Row}
    {handle h : Control.DispatchHandle} {client : WorkerDispatch.Client}
    {p q a b : Token} {cmd : Control.Command} {reply : Control.Reply}
    (connected : (s.checkedOwner owner).connect s.config.pin row handle p = .ok client q)
    (sent : WorkerDispatch.Sent client h cmd reply a b) :
    h = handle ∧
    h = ⟨row.call.key, row.call.operation, row.call.request.claimant, row.assignment, row.call.request.descriptor⟩ ∧
    row.call.request.claimant = owner.claimant ∧
    ∃ x y z view, s.Winner row a x ∧ owner.verify row x = .ok () y ∧
      Decision.read owner.writer s.config.pin owner.pool owner.limits row.call .managedWarm y =
        .ok view z ∧ view.entry = .pending (some row.assignment) ∧ view.winner = some ⟨row, true⟩ ∧
      view.receipt = some (.recorded (.granted row.assignment)) ∧ view.charged = some true ∧
      (owner.transport.send owner.scope h cmd).toIO z = .ok (.ok reply) b := by
  obtain ⟨_, rfl, same, address, y, z, view, checked, decided, pending, won, recorded, held, out⟩ :=
    NamedRealizationConsumer.Postgres.ManagedWarm.Owner.command_checked connected sent
  have hcurr : ∃ x, s.current row a = .ok () x ∧ owner.verify row x = .ok () y := by
    change (s.current row >>= fun _ => owner.verify row) a = .ok () y at checked
    apply Triple.of_ok checked
    vcgen
    subst_vars
    exact ⟨_, by assumption, by assumption⟩
  obtain ⟨x, curr, accepted⟩ := hcurr
  have obs := winner curr
  change row.call.request.claimant = owner.claimant at same
  refine ⟨rfl, ?_, same, x, y, z, view, obs, accepted, decided, pending, won, recorded, held, out⟩
  rw [same]
  exact address

end Shared

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm
