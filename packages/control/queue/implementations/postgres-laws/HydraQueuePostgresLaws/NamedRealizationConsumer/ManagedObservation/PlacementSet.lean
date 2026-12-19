module

public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueuePostgres.RegistrationAdmission.PlacementSet
public import HydraCompletionPostgres.ResourceReserved.Decision
import all HydraQueuePostgres.RegistrationAdmission.PlacementSet
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraCompletionPostgres.ResourceReserved.Decision
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionApi.AuthorizedCompletion
public import HydraWorker.ReservationScope.Core
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Enrollment
public import HydraQueuePostgresLaws.RegistrationAdmission.Identity
public import HydraQueuePostgresLaws.RegistrationAdmission.PlacementSet
public import HydraCompletionPostgresLaws.ResourceReserved.Decision

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres DurableQueue PostgresAdmission

open NamedEvaluationMaterialization

open RealizationHandoff (SelectedIntent)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Input" => PlacementSet.Discovery.Input

local notation "Scope" => PostgresRegistration.Cursor.Scope

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}

/-- A returned winner occupies exactly one registered index at its exact
assignment. No competing alternative can have the same operation, even after
retirement and replanning. -/
public theorem Observation.unique (o : Observation r limits item key) {i grant}
    (chosen : o.winner = some (i, grant)) :
    grant.row.call = callAt (o.inputs i).call grant.row.assignment ∧
    grant.row.call.key = key ∧
    (o.inputs i).intent = item ∧
    grant.row.call.operation = (o.inputs i).call.operation ∧
    grant.row.call.request.claimant = (o.inputs i).call.request.claimant ∧
    (grant.row.assignment = 0 → (o.views i).charged = some grant.held) ∧
    ∀ j, (o.inputs j).call.operation = grant.row.call.operation ↔ j = i := by
  have selected := o.selected
  rw [chosen] at selected
  obtain ⟨_, ⟨same, atZero⟩, _⟩ := selected
  obtain ⟨_, _, exact, _, _, atKey, _⟩ := o.discovery.enrolled o.original i
  have keyEq : grant.row.call.key = key := by
    rw [same]; cases grant.row.assignment <;> simp [callAt, atKey]
  have opEq : grant.row.call.operation = (o.inputs i).call.operation := by
    rw [same]; cases grant.row.assignment <;> simp [callAt]
  have clEq : grant.row.call.request.claimant = (o.inputs i).call.request.claimant := by
    rw [same]; cases grant.row.assignment <;> simp [callAt]
  refine ⟨same, keyEq, exact, opEq, clEq, fun h0 => (atZero h0).2, ?_⟩
  intro j
  rw [opEq]
  exact ⟨fun equal => Classical.byContradiction fun different =>
    (o.discovery.separate o.original different).2.1 equal, fun e => by rw [e]⟩

/-- No stored grant means no assigned worker, even with refused operations. -/
public theorem Observation.waiting (o : Observation r limits item key) (noneYet : o.winner = none) :
    (o.entry = .unknown ∨ o.entry = .pending none) ∧ ∀ i, Unchosen (o.views i) := by
  have selected := o.selected
  rw [noneYet] at selected
  obtain ⟨unassigned, rest⟩ := selected
  refine ⟨?_, rest⟩
  cases e : o.entry <;> simp [e, Authorized.Entry.assignment] at unassigned ⊢
  exact unassigned

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The initial authenticated lookup and the final grouped decision reply.
The SQL semantics of the protected reader remain an adapter obligation. -/
public def Observed (read : String → IO String) (c : Identity.Config) (history scope : String)
    (rule : Rule) (expected : SelectedIntent) (k : Key)
    (o : Observation rule c.limits expected k) (u v : Token) : Prop :=
  let tx : Sql.Postgres.Transaction := fun sql _ => read sql
  let s := Identity.scope tx tx c .managedWarm
  let w := HeldPage.window c.pin c.pool c.limits k.request k.request .managedWarm
  ∃ d : PlacementSet.Discovery rule c.limits expected expected,
  ∃ inputs, ∃ formed : d.inputs k = .ok inputs, ∃ a sql b text z views,
    PostgresEnrollment.lookup (Identity.read tx c) k none u = .ok (some (.realization expected)) a ∧
    PlacementSet.discover rule c.limits expected expected = .ok d ∧
    statement c s w history scope expected k (Array.ofFn inputs) a = .ok sql b ∧
    read sql b = .ok text z ∧ parse (r := rule) w inputs text z = .ok views v ∧
    classify d inputs formed views = .ok o

/-- Successful observation checked the supplied intent at the original
key and classified one response containing all comparison indices. -/
public theorem observedGroup {read c history scope rule expected k o u v}
    (ok : observe read c history scope rule expected k u = .ok o v) :
    Observed read c history scope rule expected k o u v := by
  unfold Observed
  apply Triple.of_ok ok
  unfold observe
  vcgen
  · subst_vars
    rename_i d1 hdisc hin _ _ _ _ _ _ _ _ _ _ _ _ _
    cases d1.exact
    refine ⟨_, hin.1, hin.2, _, _, _, _, _, _, by assumption, ?_, by assumption,
      by assumption, by assumption, by assumption⟩
    rw [hdisc]

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
