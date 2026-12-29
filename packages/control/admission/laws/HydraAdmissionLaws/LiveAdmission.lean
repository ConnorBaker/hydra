module

public import HydraAdmission.PreparedGrant
public import HydraAdmission.GrantProposalJournal
public import HydraAdmission.ReservationGrantTrace
public import HydraAdmission.AdmissionLoop
public import HydraAdmission.LiveAdmission
public import HydraAdmission.SweepWake
public import HydraAdmission.SharedSubscribers
public import HydraAuthoritySession.Protocol.ReservationGrant
public import HydraEvaluationLaws.Prelaunch
public import HydraFoundationProof.WP
import all HydraAdmission.PreparedGrant
import all HydraAdmission.AdmissionLoop
import all HydraAdmission.LiveAdmission
import all HydraAdmission.ReservationGrantTrace
import all HydraAdmission.SweepWake
import all HydraAdmission.SharedSubscribers
import all HydraAuthoritySession.Protocol.ReservationGrant

section
open Hydra.WP Std.WP

section
open Hydra.Completion (Key ReservedStore)
open Hydra.Controller.GrantProposalJournal (Journal)
open Hydra.GrantProposal (Call)
variable {OperationId Claimant Descriptor Decision Read : Type}

namespace Hydra.Controller.AdmissionLoop

set_option experimental.vcgen true in
/-- Every entry in a completed inventory sweep has an observation of its
actual recovery, even if a journal or authority call returned an error. -/
public theorem recoverPending_covers [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {journal : Journal OperationId Claimant Descriptor}
    {authority : ReservedStore OperationId Claimant Descriptor Decision Read}
    {authorize : Authorize OperationId Claimant Descriptor}
    {pending : Array (Call OperationId Claimant Descriptor)} {s observations t}
    (run : recoverPending journal authority authorize pending s = ⟨(false, observations), t⟩) :
    ∀ call ∈ pending, ∃ receipt a b,
      PreparedGrant.recoverReceipt journal authority call a = ⟨receipt, b⟩ ∧
      Observation.recovered call receipt ∈ observations := by
  apply Triple.of_BaseIO run
  unfold recoverPending
  vcgen invariants · fun pref suff acc _ =>
    (suff = [] ∧ ∃ log, acc.1 = some (true, log)) ∨
    (acc.1 = none ∧ ∀ c ∈ pref, ∃ r a b, PreparedGrant.recoverReceipt journal authority c a = ⟨r, b⟩ ∧
      Observation.recovered c r ∈ acc.2)
  case vc1 => exact .inr fun _ h => nomatch h
  case vc2 => grind only
  case vc3 ih h eq _ c mem =>
    simp only [h, reduceCtorEq, exists_false, and_false, false_or, true_and,
      Std.Internal.ForIn.toList_array, Array.mem_toList_iff] at ih
    exact (Prod.mk.inj eq).2 ▸ ih c mem
  case vc4 | vc5 => exact .inl ⟨_, rfl⟩
  case vc6 | vc7 =>
    right; intro c hc
    grind only [List.mem_append, List.mem_singleton, Array.mem_push]

/-- A policy denial rules out its entire generation for the rest of this batch,
but in later batches only the exact calls in its ordered bucket stay excluded. -/
public theorem policy_exact [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (denied : Array (Call OperationId Claimant Descriptor)) (seen batch : Nat)
    (call : Call OperationId Claimant Descriptor) :
    refusal batch call (some .pending) = some .pendingCall ∧
    refusal batch call (some .attempted) = some .earlierCandidate ∧
    refusal batch call (some (.policy seen (denied.filter (·.key == call.key)))) =
      if seen == batch || denied.contains call then some .earlierCandidate else none := by
  simp only [refusal, Bool.or_eq_true, Array.contains_iff_mem, Array.mem_filter, beq_iff_eq, and_true]

end Hydra.Controller.AdmissionLoop

namespace Hydra.Controller.LiveAdmission
/-- The recheck uses only this observation. Failure or absence returns
a deferral in the state left by the reader. -/
public theorem Routes.guard_run (routes : IO (Routes OperationId Claimant Descriptor))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor)
    (call : Call OperationId Claimant Descriptor)
    (submit : BaseIO (PreparedGrant.Result call)) (s : World) :
    Routes.guard routes authorize call submit s =
      match routes s with
      | .error _ u => .ok none u
      | .ok ready u => if ready call then authorize call submit u else .ok none u := by
  simp only [Routes.guard, Routes.observe, EIO.bind_eq, EIO.lift_BaseIO_eq, BaseIO.bind_eq,
    EIO.toBaseIO_eq, BaseIO.pure_eq]
  cases routes s with
  | error => exact EIO.pure_eq _ _
  | ok ready u => cases h : ready call <;> simp only [Except.toOption, Option.getD, h,
      Bool.false_eq_true, ↓reduceIte, EIO.pure_eq]

/-- A reported submission requires an affirmative observation for the
exact call and the original authorization on the same action. -/
public theorem Routes.guard_some_iff (routes : IO (Routes OperationId Claimant Descriptor))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor)
    (call : Call OperationId Claimant Descriptor)
    (submit : BaseIO (PreparedGrant.Result call)) (result : PreparedGrant.Result call)
    (s t : World) :
    Routes.guard routes authorize call submit s = .ok (some result) t ↔
      ∃ ready u, routes s = .ok ready u ∧ ready call = true ∧
        authorize call submit u = .ok (some result) t := by
  rw [guard_run]
  cases routes s with
  | error => simp
  | ok ready u => cases yes : ready call <;> simp [yes]

end Hydra.Controller.LiveAdmission

section
open Cslib
open Hydra.Protocol.AuthorityCall (Event Phase caller)
open Hydra.Protocol.ReservationGrant (retryable)
open Hydra.GrantProposal (Call)
open Hydra.ReservedGrant (Result)
variable {Input : Type} {proposal : Call OperationId Claimant Descriptor}

namespace Hydra.Controller.ReservationGrantTrace

private def resultEvent (input : Input) : Except IO.Error Result → Event Input (fun _ => Result)
  | .ok answer => .response input answer
  | .error _ => .cut input

private def resultPhase : Except IO.Error Result → Phase Result
  | .ok answer => .answered answer
  | .error _ => .uncertain

private def eventsAfterCall (input : Input) (retries : List RetryReason)
    (result : Except IO.Error Result) : List (Event Input (fun _ => Result)) :=
  retries.flatMap (fun reason => [resultEvent input reason.result, .call input]) ++
    [resultEvent input result]

/-- Project the runtime log onto the exact retained call. The original I/O
error remains in `Run.result` even when projected as a transport cut. -/
public def Run.events (trace : Run proposal) :=
  .call proposal :: eventsAfterCall proposal trace.retries.toList trace.result

/-- The planner phase following the last observation. -/
public def Run.phase (trace : Run proposal) := resultPhase trace.result

private theorem observedRetries (observed : Input → Result → Prop) (input : Input)
    (retries : List RetryReason) (result : Except IO.Error Result)
    (heard : ∀ answer, .response input answer ∈ eventsAfterCall input retries result → observed input answer) :
    (caller input observed retryable).MTr .awaiting (eventsAfterCall input retries result) (resultPhase result) := by
  induction retries with
  | nil =>
    cases result with
    | error => exact .stepL ⟨.transportCut, rfl⟩ .refl
    | ok answer => exact .stepL ⟨.response answer (heard _ List.mem_cons_self), rfl⟩ .refl
  | cons reason _ ih =>
    have tail := ih fun answer m => heard answer (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    cases reason with
    | uncertain => exact .stepL ⟨.transportCut, rfl⟩ (.stepL ⟨.retry rfl, rfl⟩ tail)
    | reservationRefused =>
      exact .stepL ⟨.response .reservationRefused (heard _ List.mem_cons_self), rfl⟩
        (.stepL ⟨.retryReply _ rfl, rfl⟩ tail)

/-- The observed sequence follows the planner session given a justification
for each returned response. A transport cut needs no response witness. This
argument makes no claim about when the store committed relative to a cut. -/
public theorem Run.plannerTrace (trace : Run proposal)
    (Observed : Call OperationId Claimant Descriptor → Result → Prop)
    (heard : ∀ answer, .response proposal answer ∈ trace.events → Observed proposal answer) :
    (caller proposal Observed retryable).MTr .ready trace.events trace.phase :=
  .stepL ⟨.request, rfl⟩ <|
    observedRetries Observed proposal trace.retries.toList trace.result fun answer member =>
      heard answer (List.mem_cons_of_mem _ member)

/-- Correlation of the runtime log is unconditional: it does not require
trusting the store's response or knowing whether a lost attempt committed. -/
public theorem Run.retains_proposal (trace : Run proposal) :
    ∀ event ∈ trace.events, event.request = proposal :=
  Hydra.Protocol.AuthorityCall.trace_keeps_request (trace.plannerTrace (fun _ _ => True) (by simp))

end Hydra.Controller.ReservationGrantTrace
end
end

section
variable {α : Type} [BEq α]
namespace Hydra.Controller.SweepWake

/-- A failed or missing observation on either side preserves the full delay. -/
public theorem unavailable (previous : Bool) (stamp : Option α) :
    skip previous none stamp = false ∧ skip previous stamp none = false := by
  cases previous <;> cases stamp <;> exact ⟨rfl, rfl⟩

/-- Every finite trace keeps at least half its delays rounded down,
even if every observation spuriously signals new work. -/
public theorem bounded (previous : Bool) (samples : List (Option α × Option α)) :
    2 * skipped previous samples + previous.toNat ≤ samples.length + 1 := by
  induction samples generalizing previous with
  | nil => cases previous <;> simp [skipped, Bool.toNat]
  | cons s rest ih =>
    have tail := ih (skip previous s.1 s.2)
    cases previous <;> [cases h : skip false s.1 s.2; skip] <;>
      simp_all [skipped, skip, Bool.toNat] <;> omega

end Hydra.Controller.SweepWake
end

section
namespace Hydra.Controller.SharedSubscribers
open Completion SharedAdmission Protocol

namespace Handoff
open Evaluation.Prelaunch

private theorem choose_iff (attempt : Attempt) (state : Handoff) (live permit : Bool) (proposal : Handoff) :
    choose attempt state live permit proposal ↔ state = .offered ∧
      ((proposal = .begun ∧ live) ∨ (proposal = .prevented ∧ live = false ∧ permit)) := by
  cases state <;> cases proposal <;> simp [choose, binding, begin, prelaunch]

/-- No winner can grant a second permission, even if a command arrives
late or the permission policy changes. -/
public theorem exclusive {attempt : Attempt} {state next : Handoff} {live permit : Bool}
    (won : choose attempt state live permit next) (later : Attempt) (proposal : Handoff)
    (demand allowed : Bool) : choose later next demand allowed proposal = false := by
  obtain ⟨_, alternatives⟩ := (choose_iff ..).mp won
  rw [Bool.eq_false_iff, Ne, choose_iff]; rcases alternatives with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
end Handoff

end Hydra.Controller.SharedSubscribers
end
end
