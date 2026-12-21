module

public import HydraQueueSQLite.DurableQueue
public import HydraQueueSQLite.DurableQueue.Identity
public import HydraQueueLaws.Registry.ReportMaterialization.Recovery
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraRegistryLaws.GrantRecoveryTrace
public import HydraRegistrySQLite.RealizationRegistration
public import HydraQueue.DurableQueue.Capacity.Placements
import all HydraQueueSQLite.DurableQueue
import all HydraQueueSQLite.DurableQueue.Identity
import all HydraQueue.DurableQueue.RealizationEnrollment
import all HydraRegistryLaws.GrantRecoveryTrace
import all HydraAdmission.PreparedGrant
import all HydraAdmission.AdmissionLoop
import all HydraQueueLaws.Registry.ReportMaterialization.Recovery
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraRegistryLaws.Execution.RealizationRegistration
public import HydraFoundationProof.WP
public import HydraAdmissionLaws.AdmissionLoop
public import HydraAdmissionLaws.PreparedGrant

/-! A registered report can supply work before its checkpoint is written.
Relate the ordered parent receipts to a later submission on the paged
named queue. The service must pair these calls and retain one registry. -/

namespace Hydra.Controller.DurableQueue.ReportGrant

open Hydra.Completion Hydra.Evaluator
open Hydra.Controller.GrantRecoveryTrace (reserving)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.ReportMaterialization
open Lean (Json)
open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Limits" => Array ResourceReservation.Limit
local notation "Store" => ReservedStore UInt64 UInt64 String
local notation "Routes" => IO (LiveAdmission.Routes UInt64 UInt64 String)
local notation "Log" => GrantProposalJournal.Journal UInt64 UInt64 String

variable {sqlite registrations : System.FilePath} {scopes : Array String}
    {limits : Limits} {binding : RegistrationBinding} {policy : Option RealizationEligibility.Policy}
    {routes : Routes} {journal : Log} {authority : Store} {call : Call} {s t : World}

/-- The scheduler's opened guard reuses the registration path for the
source observation and the reservation path and lineage for authorization. -/
public theorem opened {ledger : System.FilePath} {vector : Bool} {lineage : LedgerLineage}
    (ok : SQLiteIdentity.openBinding sqlite registrations ledger vector lineage s = .ok binding t) :
    binding.observe = SQLiteIdentity.observe sqlite registrations ∧
    binding.authorize = SQLiteIdentity.authorize sqlite ledger lineage vector := by
  apply Triple.of_ok ok; unfold SQLiteIdentity.openBinding; vcgen <;> subst_vars <;> rfl

/-- A submission observation in the named, paged queue with no withdrawals.
The inner planner action uses live admission's reserve-then-grant store. -/
public def Submitted (sqlite registrations : System.FilePath) (scopes : Array String)
    (limits : Limits) (binding : RegistrationBinding) (policy : Option RealizationEligibility.Policy)
    (routes : Routes) (journal : Log) (authority : Store) (call : Call) (result : PreparedGrant.Result call)
    (s t : World) : Prop :=
  AdmissionLoop.submit journal (reserving authority)
    (LiveAdmission.Routes.guard routes (authorizeSubmission binding {}
      (boundByKey sqlite registrations scopes (.named limits)) policy)) call s =
        ⟨.submission call result, t⟩

local notation "State" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
open Hydra.Protocol.ReportMaterialization (recorded)

/-- The by-key read belongs to a valid registry extending the represented
history after the report registrations. This is a provider obligation. -/
public def Continued (sqlite registrations : System.FilePath) (view : World → State → Prop)
    (after : World) (routes : Routes) (call : Call) (s : World) : Prop :=
  ∀ final, view after final → ∀ ready a, routes s = .ok ready a → ready call = true →
    ∀ intent b, SQLiteRealizationRegistration.byKey sqlite registrations call.key a = .ok (some intent) b →
      ∃ state, state.Valid ∧ Runtime.Keeps final state ∧ recorded state intent call.key

/-- On a submitted grant, recover the particular parent receipt at the
call's key. Authorization, preparation, reservation and grant are consecutive
at the indicated states. A grant can replay an earlier assignment. -/
public theorem Submitted.receipt {trace : ReservationGrantTrace.Run call} {assignment : Nat}
    {settled} {registry : Writer} {start finish : World} {pairs : List (SelectedIntent × Key)}
    {intent : SelectedIntent} {view : World → State → Prop} {initial : State}
    {report : RealizationEnrollment.Citation}
    (sent : Submitted sqlite registrations scopes limits binding policy routes journal authority call
      (.submitted trace settled) s t)
    (won : trace.result = .ok (.grant (.recorded (.granted assignment))))
    (realization : isEvaluationRequest call.key.request = false)
    (calls : Runtime.Rounds registry (fun _ _ => pure ()) start pairs finish)
    (member : (intent, call.key) ∈ pairs)
    (beginning : view start initial)
    (sound : Runtime.Reflects view registry (fun _ _ => pure ()))
    (history : Continued sqlite registrations view finish routes call s)
    (codec : ∀ text json, String.fromUTF8? intent.evidence = some text → Json.parse text = .ok json →
      RealizationEnrollment.citation json = .ok (some report)) :
    ∃ ready a b c source cut d e f g text json offers,
      routes s = .ok ready a ∧ ready call = true ∧
      SQLiteRealizationRegistration.byKey sqlite registrations call.key a = .ok (some intent) b ∧
      String.fromUTF8? intent.evidence = some text ∧ Json.parse text = .ok json ∧
      (Capacity.Mode.named limits).decodePlacements json = .ok offers ∧
      RealizationEnrollment.citation json = .ok (some report) ∧
      hasExactOffer (RealizationEnrollment.filter intent (some report) offers) call = true ∧
      (match policy with
       | none => b = c
       | some check => check.allows firstRealization call b = .ok true c) ∧
      binding.observe c = .ok source cut ∧ binding.permitted source ∧
      binding.authorize cut = .ok binding.expected d ∧
      journal.prepare call d = .ok .pending e ∧
      authority.reserve call.key e = .ok () f ∧
      authority.grant call.key call.operation call.request f =
        .ok (.grant (.recorded (.granted assignment))) g := by
  have guarded : LiveAdmission.Routes.guard routes (authorizeSubmission binding {}
      (boundByKey sqlite registrations scopes (.named limits)) policy) call
      (PreparedGrant.run journal (reserving authority) call) s = .ok (some (.submitted trace settled)) t := by
    unfold Submitted AdmissionLoop.submit at sent; rw [BaseIO.bind_eq] at sent
    cases hact : LiveAdmission.Routes.guard routes (authorizeSubmission binding {}
        (boundByKey sqlite registrations scopes (.named limits)) policy) call
        (PreparedGrant.run journal (reserving authority) call) s with
    | error => rw [EIO.toBaseIO_eq_error.mpr hact] at sent; dsimp only at sent; rw [BaseIO.pure_eq] at sent; cases sent
    | ok opt => rw [EIO.toBaseIO_eq_ok.mpr hact] at sent; cases opt <;> dsimp only at sent <;> rw [BaseIO.pure_eq] at sent <;> cases sent; rfl
  obtain ⟨ready, a, route, available, ok⟩ := (LiveAdmission.Routes.guard_some_iff _ _ _ _ _ _ _).mp guarded
  have step1 : ∃ b c d other offers placed,
      SQLiteRealizationRegistration.byKey sqlite registrations call.key a = .ok (some other) b ∧
      realizationPlacements (.named limits) other b = .ok offers placed ∧
      hasExactOffer offers call = true ∧
      (match policy with | none => placed = c | some check => check.allows firstRealization call placed = .ok true c) ∧
      binding.verify c = .ok () d ∧
      PreparedGrant.run journal (reserving authority) call d = ⟨.submitted trace settled, t⟩ := by
    apply Triple.of_ok ok; unfold authorizeSubmission withdraws boundByKey
    simp only [realization, Bool.false_eq_true, ↓reduceIte]; vcgen
    all_goals try (exfalso; grind)
    · subst_vars; cases (by assumption : some _ = some _); exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩
    · subst_vars; cases (by assumption : some _ = some _)
      cases ‹Option RealizationEligibility.Policy› with
      | some p => exact (‹∀ q : RealizationEligibility.Policy, some p = some q → False› p rfl).elim
      | none => exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, rfl, ‹_›, ‹_›⟩
  obtain ⟨b, c, d, other, offers, placed, read, placedOk, offered, eligible, pinned, submission⟩ := step1
  obtain ⟨source, cut, observed, matchesOrigin, ledger⟩ := RegistrationBinding.verified pinned
  have grantStep : ∃ e f g, journal.prepare call d = .ok .pending e ∧
      authority.reserve call.key e = .ok () f ∧
      authority.grant call.key call.operation call.request f =
        .ok (.grant (.recorded (.granted assignment))) g := by
    have stepPrep : ∃ e, journal.prepare call d = .ok .pending e ∧
        (ReservationGrantTrace.run (reserving authority) call e).val.result = trace.result := by
      apply Triple.of_BaseIO submission; unfold PreparedGrant.run; vcgen <;> grind
    obtain ⟨e, pending, hres⟩ := stepPrep
    have grant := (GrantRecoveryTrace.run_at (reserving authority) call e).1; rw [hres, won] at grant
    cases h : (reserving authority).grant call.key call.operation call.request e with
    | error => rw [EIO.toBaseIO_eq_error.mpr h] at grant; cases grant
    | ok reply _ =>
      rw [EIO.toBaseIO_eq_ok.mpr h] at grant; cases grant
      apply Triple.of_ok h; unfold reserving; vcgen; subst_vars
      exact ⟨e, _, _, pending, by assumption, by assumption⟩
  obtain ⟨e, f, g, pending, reserved, issued⟩ := grantStep
  have nonempty : offers ≠ #[] := by
    rintro rfl
    simp [hasExactOffer] at offered
  obtain ⟨text, json, offers, citation, raw, parsed, placement, decoded, rfl, rfl⟩ :=
    EnrollmentPlacements.placements_nonempty_realization nonempty (by simpa [realizationPlacements] using placedOk)
  obtain ⟨final, done, _, retained⟩ := calls.retained beginning sound
  obtain ⟨current, valid, kept, rec⟩ := history final done ready a route available other b read
  obtain ⟨origin, _, _⟩ := intent; obtain ⟨otherOrigin, _, _⟩ := other
  have same : origin = otherOrigin := valid.2 _ _ _ _ (kept _ _ (retained _ member)) rec rfl
  subst otherOrigin
  obtain ⟨rfl, rfl, _⟩ := Hydra.Realization.Registration.Binding.mk.inj
    (Option.some.inj ((kept _ _ (retained _ member)).symm.trans rec))
  cases (Except.ok.inj (decoded.symm.trans (codec text json raw parsed)))
  exact ⟨ready, a, b, c, source, cut, d, e, f, g, text, json, offers, route, available, read, raw, parsed,
    placement, decoded, offered, eligible, observed, matchesOrigin, ledger, pending, reserved, issued⟩

end Hydra.Controller.DurableQueue.ReportGrant
