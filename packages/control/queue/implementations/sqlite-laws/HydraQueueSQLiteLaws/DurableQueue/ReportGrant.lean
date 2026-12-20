module

public import HydraQueueSQLite.DurableQueue
public import HydraQueueSQLite.DurableQueue.Identity
public import HydraQueueLaws.Registry.ReportMaterialization.Recovery
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import HydraQueueLaws.DurableQueue.RegistrationBinding
public import HydraRegistryLaws.GrantRecoveryTrace
public import HydraRegistrySQLite.RealizationRegistration
public import HydraQueue.DurableQueue.Capacity.Placements
import all HydraQueueSQLite.DurableQueue
import all HydraQueueSQLite.DurableQueue.Identity
import all HydraQueue.DurableQueue.RealizationEnrollment
import all HydraQueue.DurableQueue.EnrollmentPlacements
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
  apply Triple.of_ok ok
  unfold SQLiteIdentity.openBinding
  set_option experimental.vcgen true in
  vcgen <;> subst_vars <;> rfl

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
    unfold Submitted AdmissionLoop.submit at sent
    rw [BaseIO.bind_eq] at sent
    cases hact : LiveAdmission.Routes.guard routes (authorizeSubmission binding {}
        (boundByKey sqlite registrations scopes (.named limits)) policy) call
        (PreparedGrant.run journal (reserving authority) call) s with
    | error => rw [EIO.toBaseIO_eq_error.mpr hact] at sent; dsimp only at sent; rw [BaseIO.pure_eq] at sent; cases sent
    | ok opt =>
      rw [EIO.toBaseIO_eq_ok.mpr hact] at sent
      cases opt <;> dsimp only at sent <;> rw [BaseIO.pure_eq] at sent <;> cases sent; rfl
  obtain ⟨ready, a, route, available, ok⟩ := (LiveAdmission.Routes.guard_some_iff _ _ _ _ _ _ _).mp guarded
  have step1 : ∃ b c d other offers placed,
      SQLiteRealizationRegistration.byKey sqlite registrations call.key a = .ok (some other) b ∧
      realizationPlacements (.named limits) other b = .ok offers placed ∧
      hasExactOffer offers call = true ∧
      (match policy with
       | none => placed = c
       | some check => check.allows firstRealization call placed = .ok true c) ∧
      binding.verify c = .ok () d ∧
      PreparedGrant.run journal (reserving authority) call d = ⟨.submitted trace settled, t⟩ := by
    apply Triple.of_ok ok
    unfold authorizeSubmission withdraws boundByKey
    simp only [realization, Bool.false_eq_true, ↓reduceIte]
    set_option experimental.vcgen true in
    vcgen
    · cases ‹none = some _›
    · subst_vars; cases ‹some _ = some _›
      exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
    · cases ‹none = some _›
    · subst_vars; cases ‹some _ = some _›
      cases ‹Option _› with
      | some p => exact (‹∀ q : RealizationEligibility.Policy, some p = some q → False› p rfl).elim
      | none => exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, rfl, ‹_›, ‹_›⟩
    · cases ‹none = some _›
    · cases ‹none = some _›
  obtain ⟨b, c, d, other, offers, placed, read, placedOk, offered, eligible, pinned, submission⟩ := step1
  obtain ⟨source, cut, observed, matchesOrigin, ledger⟩ := RegistrationBinding.verified pinned
  have grantStep : ∃ e f g, journal.prepare call d = .ok .pending e ∧
      authority.reserve call.key e = .ok () f ∧
      authority.grant call.key call.operation call.request f =
        .ok (.grant (.recorded (.granted assignment))) g := by
    simp only [PreparedGrant.run, BaseIO.bind_eq] at submission
    cases p : journal.prepare call d with
    | error => simp [EIO.toBaseIO_eq_error.mpr p, BaseIO.pure_eq] at submission
    | ok value e =>
      rw [EIO.toBaseIO_eq_ok.mpr p] at submission
      cases value <;> (try (dsimp only at submission; rw [BaseIO.pure_eq] at submission; cases submission))
      dsimp only at submission; rw [BaseIO.bind_eq] at submission
      have grant := (GrantRecoveryTrace.run_at (reserving authority) call e).1
      generalize ReservationGrantTrace.run (reserving authority) call e = run at grant submission
      obtain ⟨run, _⟩ := run
      dsimp only at grant submission
      generalize run.result = result at submission
      rcases result with _ | (_ | (_ | _ | _)) <;>
        simp only [BaseIO.bind_eq, BaseIO.pure_eq] at submission <;> cases submission
      all_goals
        rw [won] at grant
        cases h : (reserving authority).grant call.key call.operation call.request e with
        | error => rw [EIO.toBaseIO_eq_error.mpr h] at grant; cases grant
        | ok reply _ =>
          rw [EIO.toBaseIO_eq_ok.mpr h] at grant; cases grant
          obtain ⟨⟨⟩, f, reserved, issued⟩ := EIO.bind_ok h
          exact ⟨e, f, _, rfl, reserved, issued⟩
  obtain ⟨e, f, g, pending, reserved, issued⟩ := grantStep
  have decodedStep : ∃ text json rows citation, String.fromUTF8? other.evidence = some text ∧
      Json.parse text = .ok json ∧ (Capacity.Mode.named limits).decodePlacements json = .ok rows ∧
      RealizationEnrollment.citation json = .ok citation ∧ b = placed ∧
      hasExactOffer (RealizationEnrollment.filter other citation rows) call = true := by
    unfold realizationPlacements placements at placedOk; dsimp only at placedOk
    cases hutf : String.fromUTF8? other.evidence <;> rw [hutf] at placedOk
    case' some text =>
      cases hparse : Json.parse text <;> simp only [hparse, Option.elim, bind, Except.bind] at placedOk
      case' ok json =>
        cases hobj : json.getObj? <;> simp only [hobj] at placedOk
        case' ok fields =>
          cases hjoint : (fields.contains "jointReport" ||
              (some other).any (isJointSelection ·.origin.selection)) <;>
            simp only [hjoint, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at placedOk
          case' false =>
            cases hoff : (Capacity.Mode.named limits).decodePlacements json <;> simp only [hoff] at placedOk
            case' ok rows =>
              cases hcit : RealizationEnrollment.citation json <;> simp only [hcit] at placedOk
              case' ok citation =>
                obtain ⟨rfl, rfl⟩ := EIO.pure_ok (by exact placedOk)
                exact ⟨text, json, rows, citation, rfl, hparse, hoff, hcit, rfl, offered⟩
    all_goals
      (try obtain ⟨_, _, _, placedOk⟩ := EIO.bind_ok placedOk)
      cases (EIO.pure_ok (by exact placedOk)).1; simp [hasExactOffer] at offered
  obtain ⟨text, json, offers, citation, raw, parsed, placement, decoded, rfl, offered⟩ := decodedStep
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
