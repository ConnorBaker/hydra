module

public import HydraQueueSQLite.DurableQueue
public import HydraQueueSQLite.DurableQueue.Identity
public import HydraQueueLaws.Registry.ReportMaterialization.Interrupted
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
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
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
  unfold SQLiteIdentity.openBinding at ok
  generalize (if vector then "hydra_resource_reserved" else "hydra_reserved") = domain at ok
  split at ok
  · obtain ⟨⟨⟩, u, _, rest⟩ := EIO.bind_ok ok
    obtain ⟨⟨_, _⟩, v, _, done⟩ := EIO.bind_ok rest
    dsimp only at done
    rw [EIO.pure_eq] at done
    cases done
    exact ⟨rfl, rfl⟩
  · exact False.elim (by rw [EIO.bind_throw_eq] at ok; cases ok)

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

private theorem prepared {result : PreparedGrant.Result call}
    (sent : Submitted sqlite registrations scopes limits binding policy routes journal authority call result s t) :
    LiveAdmission.Routes.guard routes (authorizeSubmission binding {}
      (boundByKey sqlite registrations scopes (.named limits)) policy) call
      (PreparedGrant.run journal (reserving authority) call) s = .ok (some result) t := by
  unfold Submitted AdmissionLoop.submit at sent
  rw [BaseIO.bind_eq] at sent
  generalize LiveAdmission.Routes.guard routes (authorizeSubmission binding {}
      (boundByKey sqlite registrations scopes (.named limits)) policy) call
      (PreparedGrant.run journal (reserving authority) call) = action at sent ⊢
  cases hact : action s with
  | error e v =>
    rw [EIO.toBaseIO_eq_error.mpr hact] at sent
    dsimp only at sent
    rw [BaseIO.pure_eq] at sent
    cases sent
  | ok opt v =>
    rw [EIO.toBaseIO_eq_ok.mpr hact] at sent
    cases opt <;> dsimp only at sent <;> rw [BaseIO.pure_eq] at sent <;> cases sent
    rfl

private theorem checks {result : PreparedGrant.Result call}
    (sent : Submitted sqlite registrations scopes limits binding policy routes journal authority call result s t) :
    ∃ ready a u v w, routes s = .ok ready a ∧ ready call = true ∧
      boundByKey sqlite registrations scopes (.named limits) call a = .ok true u ∧
      (match policy with
       | none => u = v
       | some check => check.allows firstRealization call u = .ok true v) ∧
      binding.verify v = .ok () w ∧
      PreparedGrant.run journal (reserving authority) call w = ⟨result, t⟩ := by
  obtain ⟨ready, a, route, yes, ok⟩ := (LiveAdmission.Routes.guard_some_iff _ _ _ _ _ _ _).mp (prepared sent)
  unfold authorizeSubmission at ok
  have live : withdraws {} call a = .ok false a := by
    unfold withdraws
    dsimp only
    simp [EIO.pure_eq]
  erw [EIO.bind_of_ok _ live] at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨enrolled, u, read, rest⟩ := EIO.bind_ok ok
  cases enrolled
  · simp only [Bool.false_eq_true, ↓reduceIte] at rest
    rw [EIO.pure_eq] at rest
    cases rest
  simp only [↓reduceIte] at rest
  cases policy with
  | none =>
    obtain ⟨⟨⟩, w, pinned, done⟩ := EIO.bind_ok rest
    refine ⟨ready, a, u, u, w, route, yes, read, rfl, pinned, ?_⟩
    cases hsub : PreparedGrant.run journal (reserving authority) call w with
    | mk res w' =>
      rw [EIO.map_of_ok some (a := res) (t := w') (by rw [EIO.lift_BaseIO_eq, hsub])] at done
      cases done
      rfl
  | some check =>
    obtain ⟨allowed, v, permit, next⟩ := EIO.bind_ok rest
    cases allowed
    · simp only [Bool.false_eq_true, ↓reduceIte] at next
      rw [EIO.pure_eq] at next
      cases next
    obtain ⟨⟨⟩, w, pinned, done⟩ := EIO.bind_ok next
    refine ⟨ready, a, u, v, w, route, yes, read, permit, pinned, ?_⟩
    cases hsub : PreparedGrant.run journal (reserving authority) call w with
    | mk res w' =>
      rw [EIO.map_of_ok some (a := res) (t := w') (by rw [EIO.lift_BaseIO_eq, hsub])] at done
      cases done
      rfl

private theorem filtered {intent : SelectedIntent}
    (found : ∃ offers, realizationPlacements (.named limits) intent s = .ok offers t ∧
      hasExactOffer offers call = true) :
    ∃ text json offers citation, String.fromUTF8? intent.evidence = some text ∧
      Json.parse text = .ok json ∧ (Capacity.Mode.named limits).decodePlacements json = .ok offers ∧
      RealizationEnrollment.citation json = .ok citation ∧ s = t ∧
      hasExactOffer (RealizationEnrollment.filter intent citation offers) call = true := by
  obtain ⟨accepted, placed, ok⟩ := found
  unfold realizationPlacements placements at placed
  dsimp only at placed
  cases decoded : String.fromUTF8? intent.evidence <;> rw [decoded] at placed
  case' some text =>
    cases parsed : Json.parse text <;> simp only [parsed, Option.elim, bind, Except.bind] at placed
    case' ok json =>
      cases object : json.getObj? <;> simp only [object] at placed
      case' ok fields =>
        cases joint : (fields.contains "jointReport" ||
            (some intent).any (isJointSelection ·.origin.selection)) <;>
          simp only [joint, Bool.false_eq_true, ↓reduceIte] at placed
        case' true =>
          simp only [pure, Except.pure] at placed
          change (pure #[] : IO _) s = .ok accepted t at placed
          rw [EIO.pure_eq] at placed
          cases placed
          simp [hasExactOffer] at ok
        case' false =>
          cases offers : (Capacity.Mode.named limits).decodePlacements json <;>
            simp only [offers] at placed
          case' ok rows =>
            cases report : RealizationEnrollment.citation json <;>
              simp only [report, pure, Except.pure] at placed
            case' ok citation =>
              change (pure (RealizationEnrollment.filter intent citation rows) : IO _) s = .ok accepted t at placed
              rw [EIO.pure_eq] at placed
              cases placed
              exact ⟨text, json, rows, citation, rfl, parsed, offers, report, rfl, ok⟩
  all_goals
    obtain ⟨_, _, _, empty⟩ := EIO.bind_ok placed
    change (pure #[] : IO _) _ = .ok accepted t at empty
    rw [EIO.pure_eq] at empty
    cases empty
    simp [hasExactOffer] at ok

private theorem byKey {u : World}
    (realization : isEvaluationRequest call.key.request = false)
    (checked : boundByKey sqlite registrations scopes (.named limits) call s = .ok true u) :
    ∃ intent text json offers citation,
      SQLiteRealizationRegistration.byKey sqlite registrations call.key s = .ok (some intent) u ∧
      String.fromUTF8? intent.evidence = some text ∧ Json.parse text = .ok json ∧
      (Capacity.Mode.named limits).decodePlacements json = .ok offers ∧
      RealizationEnrollment.citation json = .ok citation ∧
      hasExactOffer (RealizationEnrollment.filter intent citation offers) call = true := by
  unfold boundByKey at checked
  simp only [realization, Bool.false_eq_true, ↓reduceIte] at checked
  obtain ⟨value, v, read, rest⟩ := EIO.bind_ok checked
  cases value with
  | none => dsimp only at rest; rw [EIO.pure_eq] at rest; cases rest
  | some intent =>
    obtain ⟨offers, _, parsed, returned⟩ := EIO.bind_ok rest
    rw [EIO.pure_eq] at returned
    obtain ⟨ok, rfl⟩ := EST.Out.ok.inj returned
    obtain ⟨text, json, rows, citation, raw, decode, choices, report, rfl, exact⟩ :=
      filtered (intent := intent) (call := call) ⟨offers, parsed, ok⟩
    exact ⟨intent, text, json, rows, citation, read, raw, decode, choices, report, exact⟩

private theorem granted {trace : ReservationGrantTrace.Run call} {assignment : Nat} {settled}
    (observed : PreparedGrant.run journal (reserving authority) call s =
      ⟨.submitted trace settled, t⟩)
    (won : trace.result = .ok (.grant (.recorded (.granted assignment)))) :
    ∃ a b c, journal.prepare call s = .ok .pending a ∧
      authority.reserve call.key a = .ok () b ∧
      authority.grant call.key call.operation call.request b =
        .ok (.grant (.recorded (.granted assignment))) c := by
  simp only [PreparedGrant.run, BaseIO.bind_eq] at observed
  cases p : journal.prepare call s with
  | error e u =>
    rw [EIO.toBaseIO_eq_error.mpr p] at observed
    dsimp only at observed
    rw [BaseIO.pure_eq] at observed
    cases observed
  | ok value a =>
    rw [EIO.toBaseIO_eq_ok.mpr p] at observed
    cases value <;> (try (dsimp only at observed; rw [BaseIO.pure_eq] at observed; cases observed))
    dsimp only at observed
    rw [BaseIO.bind_eq] at observed
    have grant := (GrantRecoveryTrace.run_at (reserving authority) call a).1
    generalize ReservationGrantTrace.run (reserving authority) call a = run at grant observed
    obtain ⟨run, c⟩ := run
    dsimp only at grant observed
    generalize run.result = result at observed
    rcases result with _ | (_ | (_ | _ | _)) <;> simp only [BaseIO.bind_eq, BaseIO.pure_eq] at observed <;> cases observed
    all_goals
      rw [won] at grant
      cases h : (reserving authority).grant call.key call.operation call.request a with
      | error => rw [EIO.toBaseIO_eq_error.mpr h] at grant; cases grant
      | ok reply v =>
        rw [EIO.toBaseIO_eq_ok.mpr h] at grant
        cases grant
        obtain ⟨⟨⟩, b, reserved, issued⟩ := EIO.bind_ok h
        exact ⟨a, b, _, rfl, reserved, issued⟩

local notation "State" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
open Hydra.Protocol.ReportMaterialization (recorded)

private theorem unique {state : State} {left right : SelectedIntent} {key : Key}
    (valid : state.Valid) (old : recorded state left key) (new : recorded state right key) :
    left = right := by
  obtain ⟨origin, ordinal, bytes⟩ := left
  obtain ⟨other, index, evidence⟩ := right
  have same := valid.2 _ _ _ _ old new rfl
  change origin = other at same
  subst other
  unfold recorded at old new
  obtain ⟨rfl, rfl, _⟩ := Hydra.Realization.Registration.Binding.mk.inj
    (Option.some.inj (old.symm.trans new))
  rfl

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
  obtain ⟨ready, a, b, c, d, route, available, check, eligible, pinned, submission⟩ := checks sent
  obtain ⟨source, cut, observed, matchesOrigin, ledger⟩ := RegistrationBinding.verified pinned
  obtain ⟨e, f, g, pending, reserved, issued⟩ := granted submission won
  obtain ⟨other, text, json, offers, citation, read, raw, parsed, placement, decoded, offered⟩ :=
    byKey realization check
  obtain ⟨final, done, _, retained⟩ := calls.retained beginning sound
  obtain ⟨current, valid, kept, recorded⟩ := history final done ready a route available other b read
  have same := unique valid (kept _ _ (retained _ member)) recorded
  change intent = other at same
  subst other
  cases (Except.ok.inj (decoded.symm.trans (codec text json raw parsed)))
  exact ⟨ready, a, b, c, source, cut, d, e, f, g, text, json, offers, route, available, read, raw, parsed,
    placement, decoded, offered, eligible, observed, matchesOrigin, ledger, pending, reserved, issued⟩

end Hydra.Controller.DurableQueue.ReportGrant
