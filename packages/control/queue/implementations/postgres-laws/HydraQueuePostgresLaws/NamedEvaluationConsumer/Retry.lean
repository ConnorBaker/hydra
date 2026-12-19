module

public import HydraQueuePostgres.NamedEvaluationConsumer.Retry
public import HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Eligibility
public import HydraCompletionPostgres.ResourceReserved.Turnover
public import HydraEvaluation.IetsJournal.Reader
public import HydraSqlApi.Identifier
public import HydraRegistryPostgres.RealizationRegistration
public import HydraFoundationProof.WP
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationPage.Cursor
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraQueuePostgresLaws.NamedEvaluationConsumer.Policy
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Enrollment
public import HydraQueuePostgresLaws.RegistrationAdmission.Identity
public import HydraQueuePostgresLaws.RegistrationPage
public import HydraQueuePostgresLaws.RegistrationPage.Cursor

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue Hydra.WP Std.WP

open Lean (FromJson ToJson)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Config" => PostgresAdmission.Identity.Config

local notation "Token" => World

section
set_option experimental.vcgen true

/-- Every retry answer follows a checked observation of the original
abstaining registration, including a historical successor receipt answer. -/
public theorem accepted {id : JournalAuthority.Id} {source writer : Tx} {c : Config} {route : Protected ε id}
    {decode quiescent intent authorize result} {s t : Token}
    (ran : run source writer c route decode quiescent intent authorize s = .ok result t) :
    ∃ item u, predecessor source writer c intent s = .ok item u := by
  apply Triple.of_ok ran
  unfold run
  vcgen
  all_goals exact ⟨_, _, by assumption⟩

/-- A missing or changed original policy ends even a historical retry at
the failed predecessor check. No inspection or turnover follows. -/
public theorem refused_at_predecessor {id : JournalAuthority.Id} {source writer : Tx} {c : Config}
    {route : Protected ε id} {decode quiescent intent authorize cause} {s t : Token}
    (denied : predecessor source writer c intent s = .error cause t) :
    run source writer c route decode quiescent intent authorize s = .error cause t := by
  apply Triple.error_of
  unfold run
  vcgen <;> grind

/-- A confirmed predecessor obtains abstention and retry permission from
the exact enrollment compared with the protected source. -/
public theorem retained_policy {source writer : Tx} {c : Config}
    {intent item} {s t : Token}
    (ok : predecessor source writer c intent s = .ok item t) :
    ∃ scope request binding attempt u,
      PostgresAdmission.Identity.checkedEnrollment source writer c intent.old s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧ FailureRule.read binding = .ok (some .abstain) ∧
      JoinedRetry.Eligibility.verify binding = .ok () := by
  apply Triple.of_ok ok
  unfold predecessor
  vcgen
  subst_vars
  exact ⟨_, _, _, _, _, by assumption, by assumption, by grind, by assumption⟩

/-- A successful retry used the fresh proposal, with the original policy
rechecked, and obtained a positive compare result from the guarded adapter.
SQL atomicity and fidelity of the provider's locked inventory are external
premises. The callback cannot stand in for a successor launch. -/
public theorem transferred {id : JournalAuthority.Id} {source writer : Tx} {c : Config} {route : Protected ε id}
    {decode quiescent intent authorize assignment} {s t : Token}
    (ran : run source writer c route decode quiescent intent authorize s = .ok (.transferred assignment) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    assignment = intent.assignment.succ ∧ ∃ item store evidence next u v w x y guard citation,
      predecessor source writer c intent s = .ok item u ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.proposed evidence next) w ∧
      predecessor source writer c intent w = .ok item x ∧
      cite source writer c intent item evidence next = .ok citation ∧
      ResourceReservedPostgres.turnoverWhen tx c.pool c.limits c.pin.identity intent.old intent.assignment next guard citation y =
        .ok true t := by
  apply Triple.of_ok ran
  unfold run transfer transaction
  vcgen
  all_goals try (exfalso; grind)
  · grind
  · subst_vars
    dsimp +zetaDelta at *
    refine ⟨_, _, _, _, _, _, _, _, _, unchanged _, _,
      by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩

/-- A cold reader accepting the same enrollment and obtaining the cited bytes
from the paired receipts returns the exact proposed successor and inspected
seal. Protected receipt continuity and attribution of the observation to
the real command remain external. -/
public theorem cited_recovers {originalSource originalWriter source writer : Tx}
    {c : Config} {intent item observed next raw} {s u t : Token}
    (cited : cite originalSource originalWriter c intent item observed next = .ok raw)
    (accepted : predecessor source writer c intent s = .ok item u)
    (read :
      let roster := PostgresAdmission.Identity.scope source writer c
      let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
      ResourceReservedPostgres.readTurnoverReceipt tx c.pool c.limits c.pin.identity
        intent.old intent.assignment next u = .ok (some raw) t) :
    ∃ evidence, recover source writer c intent s = .ok (some evidence) t ∧
      evidence.successor = next ∧ evidence.failure.failure.val = observed := by
  have same : origin originalSource originalWriter c intent item = origin source writer c intent item := rfl
  unfold cite at cited
  simp only [bind, Except.bind] at cited
  split at cited
  · cases cited
  rename_i prior interpreted
  split at cited
  · cases cited
  split at cited
  · cases cited
  rename_i proposed selected
  split at cited
  · cases cited
  rename_i actual restored
  rw [same] at restored
  split at cited
  case isFalse => cases cited
  rename_i matchesProposal
  cases cited
  refine ⟨actual.val, ?_, matchesProposal⟩
  rw [← matchesProposal.1, actual.property.1] at read
  unfold recover
  erw [EIO.bind_of_ok _ accepted,
    EIO.bind_of_ok _ (PostgresCursor.ofExcept_ok.mpr ⟨interpreted, rfl⟩),
    EIO.bind_of_ok _ (PostgresCursor.ofExcept_ok.mpr ⟨selected, rfl⟩),
    EIO.bind_of_ok _ read]
  dsimp only
  erw [EIO.bind_of_ok _ (PostgresCursor.ofExcept_ok.mpr ⟨restored, rfl⟩)]
  apply Triple.ok_of
  vcgen

/-- A confirmed transfer uses the abstaining registration's exact proposal.
Replacement connections recovering the same enrollment and protected receipt
obtain this proposal's failure and successor without re-inspecting the journal. -/
public theorem transferred_recovers {id : JournalAuthority.Id} {source writer : Tx} {c : Config}
    {route : Protected ε id} {decode quiescent intent authorize assignment} {s t : Token}
    (ran : run source writer c route decode quiescent intent authorize s = .ok (.transferred assignment) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ item scope request binding attempt u store v w observed next guard raw y,
      PostgresAdmission.Identity.checkedEnrollment source writer c intent.old s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧
      FailureRule.read binding = .ok (some .abstain) ∧ JoinedRetry.Eligibility.verify binding = .ok () ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.proposed observed next) w ∧
      cite source writer c intent item observed next = .ok raw ∧
      ResourceReservedPostgres.turnoverWhen tx c.pool c.limits c.pin.identity
        intent.old intent.assignment next guard raw y = .ok true t ∧
      ∀ source' writer' a b d,
        let roster' := PostgresAdmission.Identity.scope source' writer' c
        let tx' := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer' roster') roster'
        predecessor source' writer' c intent a = .ok item b →
        ResourceReservedPostgres.readTurnoverReceipt tx' c.pool c.limits c.pin.identity
          intent.old intent.assignment next b = .ok (some raw) d →
        ∃ evidence, recover source' writer' c intent a = .ok (some evidence) d ∧
          evidence.successor = next ∧ evidence.failure.failure.val = observed := by
  obtain ⟨_, item, store, observed, next, _, v, w, _, y, guard, raw,
    accepted, _, inspected, _, cited, won⟩ := transferred ran
  obtain ⟨scope, request, binding, attempt, u, checked, entry, policy, eligible⟩ := retained_policy accepted
  exact ⟨item, scope, request, binding, attempt, u, store, v, w, observed, next, guard, raw, y,
    checked, entry, policy, eligible, inspected, cited, won,
    fun _ _ _ _ _ current paired => cited_recovers cited current paired⟩

/-- Every successful recovery reads the paired receipts and presents the
protected citation as the same retry intent's typed evidence. -/
public theorem recovered {source writer : Tx} {c : Config} {intent evidence} {s t : Token}
    (ran : recover source writer c intent s = .ok (some evidence) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ item raw u v w,
      predecessor source writer c intent s = .ok item u ∧
      NamedCapacity.interpret intent.old.request.descriptor = .ok evidence.failure.failure.val.descriptor ∧
      ResourceReservedPostgres.readTurnoverReceipt tx c.pool c.limits c.pin.identity
        intent.old intent.assignment evidence.successor v = .ok (some raw) w := by
  apply Triple.of_ok ran
  unfold recover
  vcgen
  all_goals try (exfalso; grind)
  subst_vars
  rename_i h1 _
  rw [← Option.some.inj h1, evidence.property.2, evidence.property.1]
  unfold transaction at *
  grind

/-- A replay first observed an exact successful conditional grant and then
recovered its typed historical evidence from the same retained intent. -/
public theorem recorded {id : JournalAuthority.Id} {source writer : Tx} {c : Config} {route : Protected ε id}
    {decode quiescent intent authorize assignment} {s t : Token}
    (ran : run source writer c route decode quiescent intent authorize s = .ok (.recorded assignment) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ item store evidence u v w,
      predecessor source writer c intent s = .ok item u ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.recorded assignment) w ∧
      recover source writer c intent w = .ok (some evidence) t := by
  apply Triple.of_ok ran
  unfold run
  vcgen
  all_goals try (exfalso; grind)
  subst_vars
  dsimp +zetaDelta at *
  unfold transaction at *
  refine ⟨_, _, _, _, _, _, by assumption, by assumption, ?_, by assumption⟩
  grind

end

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry
