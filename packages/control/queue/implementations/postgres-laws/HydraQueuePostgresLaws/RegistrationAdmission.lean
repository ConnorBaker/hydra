module

public import HydraQueuePostgres.RegistrationAdmission
public import HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueuePostgres.RegistrationPage.Cursor
public import HydraQueuePostgres.Enrollment
public import HydraAdmissionPostgres.GrantProposalJournal
public import HydraRegistryPostgres.RealizationRegistration
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundationProof.WP
import all HydraQueuePostgres.RegistrationAdmission
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraQueuePostgresLaws.Enrollment
public import HydraQueuePostgresLaws.RegistrationPage
public import HydraQueuePostgresLaws.RegistrationPage.Cursor

namespace Hydra.Controller.DurableQueue.PostgresAdmission

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres Hydra.WP Std.WP

local notation "Scope" => PostgresRegistration.Cursor.Scope

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Each successful guarded transaction used the original roster
statement on a writable ledger connection. -/
public theorem executed {tx : Tx} {s : Scope} {sql ro a reply b}
    (ok : ledger tx s sql ro a = .ok reply b) :
    ∃ guarded, command s sql = .ok guarded ∧ tx guarded false a = .ok reply b := by
  apply Triple.of_ok ok
  unfold ledger
  set_option experimental.vcgen true in vcgen
  exact ⟨_, by assumption, by grind⟩

/-- Even after reservation, the actual underlying grant result requires
the independent entry, original alternative and both authorization reads
in order. The source remains independently protected through commit. -/
public theorem granted {tx : Tx} {s : Scope} {read limit expected store}
    {call : Call} {a b result}
    (ok : ((port tx s read limit expected).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ item u offers v view w x, expected call = some item ∧ item.served s ∧
      PostgresEnrollment.lookup (atKey read call) call.key s.allocation a = .ok (some item.entry) u ∧
      item.entry.offers s.limits u = .ok offers v ∧ call.request.expected = none ∧
      (∃ p ∈ offers, p.id = item.id ∧ p.worker = item.worker ∧ p.operation = call.operation ∧
        p.claimant = call.request.claimant ∧ p.descriptor = call.request.descriptor) ∧
      s.binding.observe v = .ok view w ∧ s.binding.permitted view ∧
      s.binding.authorize w = .ok s.binding.expected x ∧
      store.grant call.key call.operation call.request x = .ok result b := by
  obtain ⟨x, checked, granted⟩ := RegistrationAdmission.Port.granted (call := call) ok
  cases found : expected call with
  | none =>
    exfalso
    apply Triple.of_ok checked
    simp only [port, found]
    set_option experimental.vcgen true in vcgen
  | some item =>
    have hchk : (PostgresEnrollment.check (atKey read call) s.binding s.limits
        item.entry item.id item.worker call s.allocation) a = .ok true x ∧ item.served s := by
      apply Triple.of_ok checked
      simp only [port, found]
      set_option experimental.vcgen true in vcgen <;> grind
    obtain ⟨u, offers, v, view, w, lookup, alternatives, first, exactOffer, seen, permitted, auth⟩ :=
      PostgresEnrollment.checked hchk.1
    exact ⟨item, u, offers, v, view, w, x, rfl, hchk.2, lookup, alternatives, first,
      exactOffer, seen, permitted, auth, granted⟩

/-- Even a stopped pass may report failed attempts. Its setup nevertheless
reopened the original roster cursor, scoped journal and named store, and
used those handles for the shared pass. -/
public theorem opened {tx : Tx} {s : Scope} {read limit expected id planner observe a exit b}
    (ok : runOnce tx s read limit expected id planner observe a = .ok exit b) :
    ∃ u saved v journal w store x, s.binding.verify a = .ok () u ∧
      PostgresRegistration.Cursor.observe tx s u = .ok saved v ∧
      PostgresGrantProposalJournal.recoverWith (ledger tx s) (journalName s) v = .ok journal w ∧
      ResourceReservedPostgres.reopen (ledger tx s) s.pool s.limits s.pin.identity w = .ok store x ∧
      RegistrationAdmission.runOnce (port tx s read limit expected) journal store id planner observe x =
        .ok exit b := by
  apply Triple.of_ok ok
  unfold runOnce runPort
  set_option experimental.vcgen true in vcgen
  exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by grind⟩

end Hydra.Controller.DurableQueue.PostgresAdmission
