module

public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraQueuePostgres.RegistrationAdmission.Enrollment
public import HydraRegistry.JobsetRunRegistry.Allocation
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationAdmission
import all HydraQueuePostgres.Enrollment
import all HydraRegistryPostgres.JobsetRunRegistry
import all HydraRegistryPostgres.RealizationRegistration
import all HydraQueuePostgres.RegistrationPage.Cursor
import all HydraQueuePostgres.Cursor
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundationProof.WP
import all HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraQueuePostgresLaws.Cursor
public import HydraQueuePostgresLaws.Enrollment
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Enrollment
public import HydraQueuePostgresLaws.RegistrationPage
public import HydraQueuePostgresLaws.RegistrationPage.Cursor

namespace Hydra.Controller.DurableQueue.PostgresAdmission.Identity

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres Hydra.WP Std.WP

local notation "Scope" => PostgresRegistration.Cursor.Scope

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

section
set_option experimental.vcgen true

/-- A successful reply uses the exact retained value in the point comparison. -/
public theorem enrollment_checked {source writer : Tx} {c : Config} {call s item t}
    (ok : checkedEnrollment source writer c call s = .ok (some item) t) :
    let roster := scope source writer c
    ∃ u, Enrollment.recover (ledger writer roster) roster call s = .ok (some item) u ∧
      (PostgresAdmission.port (ledger writer roster) roster (read source c) 1 (fun _ => some item)).check call u =
        .ok true t := by
  apply Triple.of_ok ok
  unfold checkedEnrollment
  vcgen
  all_goals try (exfalso; grind)
  rename_i htrue h2 h3
  cases htrue
  cases h2
  cases h3
  exact ⟨_, by assumption, by assumption⟩

/-- Successful reads execute the guarded source statement on a read-only
transaction. Physical attachment of that connection remains external. -/
public theorem executed {tx : Tx} {c : Config} {sql a reply b}
    (ok : read tx c sql a = .ok reply b) :
    ∃ guarded, command c sql = .ok guarded ∧ tx guarded true a = .ok reply b := by
  apply Triple.of_ok ok
  unfold read
  vcgen
  exact ⟨_, by assumption, by grind⟩

/-- A successful reverse check issued the exact roster comparison on
the ledger connection. The response names no worker activation. -/
public theorem authorized {source writer : Tx} {c : Config} {a b reply}
    (ok : (scope source writer c).binding.authorize a = .ok reply b) :
    reply = ⟨c.origin, none⟩ ∧ ∃ guarded,
      ledgerCommand (scope source writer c) "SELECT 'authorized'" = .ok guarded ∧
      writer guarded true a = .ok "authorized" b := by
  apply Triple.of_ok ok
  unfold scope roster ledger expected
  dsimp only
  vcgen
  all_goals try (exfalso; grind)
  · grind
  · exact ⟨_, by assumption, by grind⟩

private theorem bind_ok_fst {α β : Type} {x : IO α} {k : α → IO β} {b : β} {s t : World}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  exact ⟨_, _, by assumption, by grind⟩

/-- A returned enrollment requires a guarded query for its role. -/
public theorem point {source : Tx} {c : Config} {call : Call} {a row b}
    (ok : PostgresEnrollment.lookup (atKey (read source c) call) call.key c.allocation a = .ok (some row) b) :
    ∃ sql guarded answer u, command c sql = .ok guarded ∧ source guarded true a = .ok answer u := by
  apply Triple.of_ok ok
  unfold PostgresEnrollment.lookup
  vcgen
  all_goals try (exfalso; grind)
  · have eval : isEvaluationRequest call.key.request = true := by assumption
    obtain ⟨_, _, hby⟩ : ∃ res u, PostgresJobsetRunRegistry.byInvocationUsing (atKey (read source c) call)
        call.key.request c.allocation a = .ok res u := ⟨_, _, by assumption⟩
    apply Triple.of_ok hby
    unfold PostgresJobsetRunRegistry.byInvocationUsing
    vcgen
    rename_i answer u hran _ _ _ _ _
    simp only [atKey, eval, ↓reduceIte] at hran
    obtain ⟨guarded, formed, done⟩ := executed hran
    exact ⟨_, guarded, answer, u, formed, done⟩
  · have sel : ¬isEvaluationRequest call.key.request = true := by assumption
    rename_i hres _ hby hmap hb
    cases hb
    unfold PostgresRealizationRegistration.byKeyUsing at hby
    split at hby
    · exfalso
      apply Triple.of_ok hby
      vcgen
      rename_i hnone _
      rw [← hnone] at hmap
      cases hmap
    · dsimp only at hby
      obtain ⟨answer, u, hran, _⟩ := bind_ok_fst hby
      simp only [atKey, sel] at hran
      obtain ⟨guarded, formed, done⟩ := executed hran
      exact ⟨_, guarded, answer, u, formed, done⟩

/-- A returned grant used a retained entry, a guarded point read and
then the independent source and ledger checks. The two writers must
preserve their bindings through the underlying grant. -/
public theorem granted {source writer : Tx} {c : Config} {limit store} {call : Call} {a b result}
    (ok : ((port source writer c limit).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ item u v sql guarded answer t w x y,
      recover source writer c call a = .ok (some item) u ∧
      PostgresEnrollment.lookup (atKey (read source c) call) call.key c.allocation u = .ok (some item.entry) v ∧
      command c sql = .ok guarded ∧ source guarded true u = .ok answer t ∧
      read source c "SELECT 'verified'" w = .ok "verified" x ∧
      (scope source writer c).binding.authorize x = .ok ⟨c.origin, none⟩ y ∧
      store.grant call.key call.operation call.request y = .ok result b := by
  unfold port at ok
  obtain ⟨entry, u, saved, effect⟩ := Enrollment.granted (call := call) ok
  have hsaved : recover source writer c call a = .ok (some entry) u := by
    unfold recover withScope
    change ((pure (⟨source, writer, c⟩ : Context) : IO _) >>= fun ctx =>
      Enrollment.recover (ledger ctx.writer (scope ctx.source ctx.writer ctx.config))
        (scope ctx.source ctx.writer ctx.config) call) a = .ok (some entry) u
    apply Triple.ok_of
    vcgen <;> grind
  obtain ⟨item, v, _, w, view, x, z, same, _, lookup, _, _, _, seen, _, auth, sent⟩ :=
    PostgresAdmission.granted (call := call) effect
  obtain ⟨sql, guarded, answer, t, formed, ran⟩ := point lookup
  cases same
  unfold scope roster observe at seen
  dsimp only at seen
  apply Triple.of_ok seen
  vcgen
  rename_i reply u' hread heq _ _
  have hr : reply = "verified" := beq_iff_eq.mp heq
  cases hr
  have hu : u' = x := by assumption
  cases hu
  exact ⟨_, _, _, _, _, _, _, _, _, _, hsaved, lookup, formed, ran, hread, auth, sent⟩

end

end Hydra.Controller.DurableQueue.PostgresAdmission.Identity
