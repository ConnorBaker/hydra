module

public import HydraAdmission.PreparedGrant
public import HydraAdmission.GrantProposalJournal
public import HydraAdmission.ReservationGrantTrace
public import HydraAdmission.AdmissionLoop
public import HydraAdmission.LiveAdmission
public import HydraAdmission.LiveAdmission.Placement
public import HydraAdmission.SweepWake
public import HydraAdmission.SharedSubscribers
public import HydraAuthoritySession.Protocol.ReservationGrant
public import HydraEvaluationLaws.Prelaunch
public import HydraPlanning.Planning
public import HydraRegistryApi.JobsetRunRegistry
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraSessions.AuthorityCall.Projection
public import Std.Data.HashSet.Basic
public import Std.Data.HashSet.Lemmas
public import HydraFoundationProof.WP
import all HydraAdmission.PreparedGrant
import all HydraAdmission.AdmissionLoop
import all HydraAdmission.LiveAdmission
import all HydraAdmission.ReservationGrantTrace
import all HydraAdmission.SweepWake
import all HydraAdmission.SharedSubscribers
import all HydraAuthoritySession.Protocol.ReservationGrant
import all HydraSessions.AuthorityCall

section
open Hydra.WP Std.WP

section
open Hydra.Completion (Key ReservedStore)
open Hydra.Completion.GrantRecovery (Receipt)
open Hydra.Controller.GrantProposalJournal (Journal Settlement)
open Hydra.GrantProposal (Call)
open Hydra.Scheduler (Snapshot)
variable {OperationId Claimant Descriptor Decision Read : Type}

namespace Hydra.Controller.PreparedGrant
set_option experimental.vcgen true in
/-- A recorded lookup invokes settlement with exactly that receipt. The
settlement result is carried separately, including any I/O failure. -/
public theorem recoverReceipt_recorded [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {journal : Journal OperationId Claimant Descriptor}
    {authority : ReservedStore OperationId Claimant Descriptor Decision Read}
    {call : Call OperationId Claimant Descriptor} {receipt : Receipt} {s a b}
    (pending : journal.lookup call.key call.operation s = .ok (.pending call) a)
    (found : authority.lookupGrantReceipt call.key call.operation call.request a =
      .ok (some (.recorded receipt)) b) :
    let saved := (journal.settle call (.grant (.recorded receipt))).toBaseIO b
    recoverReceipt journal authority call s =
      ⟨.lookedUp (.ok (some (.recorded receipt))) (some saved.val), saved.state⟩ := by
  cases hset : journal.settle call (.grant (.recorded receipt)) b with
  | ok => rw [EIO.toBaseIO_eq_ok.mpr hset]; apply Triple.BaseIO_of; unfold recoverReceipt; vcgen <;> grind
  | error => rw [EIO.toBaseIO_eq_error.mpr hset]; apply Triple.BaseIO_of; unfold recoverReceipt; vcgen <;> grind
end Hydra.Controller.PreparedGrant

namespace Hydra.Controller.AdmissionLoop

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
  unfold recoverPending at run; rw [← Array.forIn_toList] at run
  simp only [← Array.mem_toList_iff (xs := pending)]
  generalize pending.toList = calls at *; generalize (#[] : Array (Observation OperationId Claimant Descriptor)) = log at run
  let covered := fun c => ∃ r a b, PreparedGrant.recoverReceipt journal authority c a = ⟨r, b⟩ ∧ Observation.recovered c r ∈ observations
  suffices (∀ e ∈ log, e ∈ observations) ∧ ∀ c ∈ calls, covered c from this.2
  induction calls generalizing s log with
  | nil => simp only [List.forIn_nil, BaseIO.bind_eq, BaseIO.pure_eq] at run; cases run; simp
  | cons call calls ih =>
    simp only [BaseIO.bind_eq] at ih
    by_cases stop : (IO.checkCanceled s).val = true
    · simp [List.forIn_cons, BaseIO.bind_eq, BaseIO.pure_eq, stop] at run
    simp only [List.forIn_cons, BaseIO.bind_eq, stop, Bool.false_eq_true, ↓reduceIte] at run
    generalize read : PreparedGrant.recoverReceipt journal authority call (IO.checkCanceled s).state = receipt at run
    rcases receipt with ⟨receipt, v⟩
    have finish (next : Array (Observation OperationId Claimant Descriptor))
        (keep : ∀ e ∈ log.push (.recovered call receipt), e ∈ next)
        (rest : (∀ e ∈ next, e ∈ observations) ∧ ∀ c ∈ calls, covered c) :
        (∀ e ∈ log, e ∈ observations) ∧ ∀ c ∈ call :: calls, covered c :=
      ⟨fun e h => rest.1 _ (keep _ (Array.mem_push_of_mem _ h)),
        List.forall_mem_cons.mpr ⟨⟨_, _, _, read, rest.1 _ (keep _ (by simp))⟩, rest.2⟩⟩
    -- Only an empty lookup can append another observation before the tail.
    rcases receipt with _ | _ | _ | _ | ⟨(_ | (_ | _)), (_ | _)⟩
    all_goals try (simp only [BaseIO.pure_eq] at run; exact finish _ (fun _ h => h) (ih _ run))
    by_cases cancel : (IO.checkCanceled v).val = true
    · simp [BaseIO.bind_eq, BaseIO.pure_eq, cancel] at run
    simp only [BaseIO.bind_eq, BaseIO.pure_eq, cancel, Bool.false_eq_true, ↓reduceIte] at run
    exact finish _ (fun _ h => Array.mem_push_of_mem _ h) (ih _ run)

private theorem recorded {α : Type} {x : IO α} {a : α} {s t : World} (ok : x s = .ok a t) :
    x.toBaseIO s = ⟨.ok a, t⟩ := EIO.toBaseIO_eq_ok.mpr ok

private theorem emptyInsert (key : UInt64 × UInt64) :
    (∅ : Std.HashSet (UInt64 × UInt64)).containsThenInsert key = (false, (∅ : Std.HashSet (UInt64 × UInt64)).insert key) :=
  Prod.ext (Std.HashSet.containsThenInsert_fst.trans Std.HashSet.contains_empty) Std.HashSet.containsThenInsert_snd

/-- Two singleton planning replies on an uninterrupted pass. After an
authorization error the second read excludes exactly the uncertain
generation. For a second authorization that runs the action and returns
its result, the log retains both the error and the actual preparation result.
The failed callback may have changed the world before the second read. -/
public theorem after_authorization_error
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {journal : Journal OperationId Claimant Descriptor}
    {authority : ReservedStore OperationId Claimant Descriptor Decision Read}
    {planning : IO (PlanningPass OperationId Claimant Descriptor)}
    {authorize : Authorize OperationId Claimant Descriptor}
    {pass : PlanningPass OperationId Claimant Descriptor}
    {first other : Call OperationId Claimant Descriptor} {cause : IO.Error}
    {s a b c d e f g h i j k u : World}
    (beginPass : IO.checkCanceled s = ⟨false, a⟩) (empty : journal.pending a = .ok #[] b)
    (ready : IO.checkCanceled b = ⟨false, c⟩) (plan : planning c = .ok pass d)
    (budget : 2 ≤ pass.batches) (start : IO.checkCanceled d = ⟨false, e⟩)
    (initial : pass.candidates 0 (fun _ => false) #[] e = .ok #[first] f)
    (tryFirst : IO.checkCanceled f = ⟨false, g⟩)
    (failed : authorize first (PreparedGrant.run journal authority first) g = .error cause h)
    (again : IO.checkCanceled h = ⟨false, i⟩)
    (fresh : pass.candidates 1 (fun key =>
        (first.key.request, first.key.generation) == (key.request, key.generation)) #[] i =
      .ok #[other] j)
    (different : (first.key.request, first.key.generation) ≠ (other.key.request, other.key.generation))
    (tryOther : IO.checkCanceled j = ⟨false, k⟩)
    (allow : ∀ action, authorize other action k = .ok (some (action u).val) (action u).state) :
    let sent := PreparedGrant.run journal authority other u
    reconcilePass journal authority planning authorize s =
      ⟨#[.authorizationFailed first cause, .submission other sent.val], sent.state⟩ := by
  have sent := allow (PreparedGrant.run journal authority other)
  have count : ([:pass.batches] : Std.Legacy.Range).size = pass.batches := by simp [Std.Legacy.Range.size]
  obtain ⟨n, size⟩ := Nat.exists_eq_add_of_le budget; rw [Nat.add_comm] at size
  have miss : (authorize first (PreparedGrant.run journal authority first)).toBaseIO g =
      ⟨.error cause, h⟩ := EIO.toBaseIO_eq_error.mpr failed
  simp only [reconcilePass, BaseIO.bind_eq, beginPass, Bool.false_eq_true, ↓reduceIte,
    recorded empty, BaseIO.pure_eq, Array.foldl_empty, recoverPending, ← Array.forIn_toList,
    List.forIn_nil, Array.toList_empty, ready, recorded plan,
    Std.Legacy.Range.forIn_eq_forIn_range', count.trans size, List.range'_succ,
    List.forIn_cons, start, Std.HashSet.contains_empty, Bool.or_false, recorded initial,
    tryFirst, emptyInsert, Array.contains_empty, submit, miss, again,
    Std.HashSet.contains_insert, generation, Bool.false_or, recorded fresh, tryOther,
    beq_eq_false_iff_ne.mpr different, recorded sent]
  rfl

end Hydra.Controller.AdmissionLoop

namespace Hydra.Controller.LiveAdmission
set_option experimental.vcgen true in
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
  cases hr : routes s with
  | error _ u =>
    suffices Routes.guard routes authorize call submit s = .ok none u by simpa [hr] using this
    apply Triple.ok_of; unfold Routes.guard Routes.observe; vcgen <;> simp_all [Except.toOption, Option.getD]
  | ok ready u =>
    cases yes : ready call
    · suffices Routes.guard routes authorize call submit s = .ok none u by simpa [hr, yes] using this
      apply Triple.ok_of; unfold Routes.guard Routes.observe; vcgen <;> simp_all [Except.toOption, Option.getD]
    · suffices Routes.guard routes authorize call submit s = authorize call submit u by simpa [hr, yes] using this
      cases ha : authorize call submit u <;> [apply Triple.ok_of; apply Triple.error_of] <;>
        unfold Routes.guard Routes.observe <;> vcgen <;> simp_all [Except.toOption, Option.getD]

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

/-- The routing filter neither adds placements nor changes grant data. -/
public theorem Work.mem_routed_iff (work : Work OperationId Claimant Descriptor)
    (available ready : Call OperationId Claimant Descriptor → Bool)
    (offer : Placement OperationId Claimant Descriptor) :
    offer ∈ work.routed available ready ↔
      offer ∈ work.placements ∧ available (offer.firstCall work.key) = true ∧
        ready (offer.firstCall work.key) = true := by
  simp [routed]

end Hydra.Controller.LiveAdmission

section
open Cslib
open Hydra.Protocol.ReservationGrant (Proposal Event Phase planner)
open Hydra.ReservedGrant (Result)
variable {Input : Type} {proposal : Proposal OperationId Claimant Descriptor}

namespace Hydra.Controller.ReservationGrantTrace

private theorem observedResult (Observed : Input → Result → Prop) (input : Input) (result : Except IO.Error Result)
    (heard : ∀ answer, result = .ok answer → Observed input answer) :
    (planner Observed).MTr (.awaiting input) [resultEvent input result] (resultPhase input result) := by
  cases result with
  | error _ => exact .stepL ⟨.transportCut input, rfl⟩ .refl
  | ok result => cases result with
    | reservationRefused => exact .stepL ⟨.refused input (heard .reservationRefused rfl), rfl⟩ .refl
    | grant answer => exact .stepL ⟨.reply input answer (heard (.grant answer) rfl), rfl⟩ .refl

private theorem observedRetries (Observed : Input → Result → Prop) (input : Input) (retries : List RetryReason)
    (result : Except IO.Error Result)
    (heard : ∀ answer, .response input answer ∈ eventsAfterCall input retries result → Observed input answer) :
    (planner Observed).MTr (.awaiting input) (eventsAfterCall input retries result) (resultPhase input result) := by
  induction retries with
  | nil => exact observedResult Observed input result fun answer h => heard answer (by simp [eventsAfterCall, h, resultEvent])
  | cons reason _ ih =>
    have tail := ih fun answer m => heard answer (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    cases reason with
    | uncertain _ => exact .stepL ⟨.transportCut input, rfl⟩ (.stepL ⟨.retryUncertain input, rfl⟩ tail)
    | reservationRefused =>
      exact .stepL ⟨.refused input (heard .reservationRefused (by simp [eventsAfterCall, RetryReason.result, resultEvent])), rfl⟩
        (.stepL ⟨.retryReservation input, rfl⟩ tail)

/-- The observed sequence follows the planner session given a justification
for each returned response. A transport cut needs no response witness. This
argument makes no claim about when the store committed relative to a cut. -/
public theorem Run.plannerTrace (trace : Run proposal)
    (Observed : Proposal OperationId Claimant Descriptor → Result → Prop)
    (heard : ∀ answer, .response proposal answer ∈ trace.events → Observed proposal answer) :
    (planner Observed).MTr (.ready proposal) trace.events trace.phase :=
  .stepL ⟨.request proposal, rfl⟩ <|
    observedRetries Observed proposal trace.retries.toList trace.result fun answer member =>
      heard answer (List.mem_cons_of_mem _ member)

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

set_option experimental.vcgen true in
/-- For every input world the actual wait action returns exactly the
policy flag. On a miss its resulting world is that of the supplied delay. -/
public theorem pause_exact (delay : BaseIO Unit) (previous : Bool) (before after : Option α)
    (s : World) :
    pause delay previous before after s =
      ⟨skip previous before after, if skip previous before after then s else (delay s).state⟩ := by
  apply Triple.BaseIO_of; unfold pause; vcgen <;> grind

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
open AuthorityCall (Projected projected_iff Value)
variable {Credential Receipt Evidence : Type}
variable (policy : Policy Credential Receipt) (scope : Scope)

public theorem withdraw_iff (credential : Credential) (requested : Scope) (key : Key) (principal : String) :
    authorize policy scope ⟨requested, credential, .withdraw key⟩ = some principal ↔
      requested = scope ∧ policy.authenticate ⟨requested, credential, .withdraw key⟩ = some principal ∧
      ∃ member ∈ scope.members, member.key = key ∧ member.owner = principal := by
  simp [authorize, guard, Option.bind_eq_some_iff]

section
set_option experimental.vcgen true
/-- A positive reply witnesses the exact authenticated provider call,
including its input and output state. -/
public theorem submit_success_iff (apply : String → Change Receipt → IO Unit)
    (q : Request Credential Receipt) (start finish : World) :
    submit policy scope apply q start = .ok true finish ↔
      ∃ principal, authorize policy scope q = some principal ∧ apply principal q.change start = .ok () finish := by
  apply Triple.iff_ok; unfold submit; vcgen <;> grind

/-- Every returned authorization reply is a projected exchange. A provider
error has no such reply. Durability of a successful update is a provider law. -/
public theorem submit_projected (old : Value (Request Credential Receipt) Bool)
    {apply : String → Change Receipt → IO Unit} {q : Request Credential Receipt}
    {start finish : World} {reply : Bool} (returned : submit policy scope apply q start = .ok reply finish) :
    Projected (fun req r => (authorize policy scope req).isSome = r) q old [.request q, .response reply] := by
  apply projected_iff.mpr; refine ⟨reply, RequestReply.response_trace ?_⟩
  apply Triple.of_ok returned; unfold submit; vcgen <;> grind
end

public theorem register_iff (credential : Credential) (principal : String) :
    authorize policy scope ⟨scope, credential, .register⟩ = some principal ↔
      policy.authenticate ⟨scope, credential, .register⟩ = some principal ∧
      policy.admit scope principal ∧ policy.interruptUnused scope := by
  simp [authorize, guard, Option.bind_eq_some_iff]

public theorem acknowledge_iff (credential : Credential) (requested : Scope) (key : Key)
    (token : String) (receipt : Receipt) (principal : String) :
    authorize policy scope ⟨requested, credential, .acknowledge key token receipt⟩ = some principal ↔
      requested = scope ∧ policy.authenticate ⟨requested, credential, .acknowledge key token receipt⟩ = some principal ∧
      (∃ member ∈ scope.members, member.key = key ∧ member.occurrence = token) ∧
      policy.delivered scope principal key token receipt := by
  simp [authorize, guard, Option.bind_eq_some_iff]

namespace Handoff
open Evaluation.Prelaunch

public theorem choose_iff (attempt : Attempt) (state : Handoff) (live permit : Bool) (proposal : Handoff) :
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

variable {Evidence : Type}
public theorem Executor.decision_iff (executor : Executor Evidence) (attempt : Attempt)
    (observation : Option Evidence) (decision : Evidenced.Decision ByteArray) :
    executor.decision attempt observation = some decision ↔
      ∃ evidence, observation = some evidence ∧ executor.quiescent attempt evidence ∧
        executor.accept attempt evidence = some decision := by
  simp [Executor.decision, guard, Option.bind_eq_some_iff]

public theorem authorizeHeld_iff (requested : Scope) (credential : Credential)
    (key : Key) (attempt : Attempt) (principal : String) :
    authorizeHeld policy scope requested credential key attempt = some principal ↔
      attempt = scope.attempt ∧ requested = scope ∧
      policy.authenticate ⟨requested, credential, .withdraw key⟩ = some principal ∧
      ∃ member ∈ scope.members, member.key = key ∧ member.owner = principal := by
  unfold authorizeHeld; split <;> simp_all [withdraw_iff]

/-- Removal preserves the original grant call and exactly the ordered
list of reasons for the other generations, including on retries. -/
public theorem held_reasons {requested : Scope} {credential : Credential} {key : Key} {attempt : Attempt}
    {principal : String} (authorized : authorizeHeld policy scope requested credential key attempt = some principal)
    (ledger : Ledger String String UInt64 UInt64 String) (paid : List (Key × String)) (roster : ledger.members = scope.members) :
    (ledger.withdraw key principal).execution = ledger.execution ∧
    (ledger.withdraw key principal).reasons paid = (ledger.reasons paid).filter fun r => decide (r.1 ≠ key) := by
  obtain ⟨_, _, _, member, mem, ownerKey, owner⟩ := (authorizeHeld_iff ..).mp authorized
  have own : (ledger.members.any fun m => decide (m.key = key ∧ m.owner = principal)) = true :=
    List.any_eq_true.mpr ⟨member, by rw [roster]; exact mem, by simp [ownerKey, owner]⟩
  unfold Ledger.withdraw
  split
  · refine ⟨rfl, ?_⟩; simp only [Ledger.reasons, List.filter_filter]; congr 1; funext r; grind
  · rename_i gone
    have removed : key ∈ ledger.withdrawn := by grind
    refine ⟨rfl, Eq.symm (List.filter_eq_self.mpr fun r live => ?_)⟩
    simp only [Ledger.reasons, List.mem_filter, decide_eq_true_eq] at live
    exact decide_eq_true fun eq => live.2.1 (eq.symm ▸ removed)

end Hydra.Controller.SharedSubscribers
end
end
