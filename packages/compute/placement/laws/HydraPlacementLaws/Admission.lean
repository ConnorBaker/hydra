module

public import HydraEvaluationLaws.Execution.CausalAdmission
public import HydraEvaluationLaws.Execution.CausalAdmission.Recovery
public import HydraPlacementLaws.Visits
public import HydraPlacement.Snapshot
import all HydraPlacement.Snapshot
import all HydraEvaluationLaws.Execution.CausalAdmission
import all HydraEvaluationLaws.Execution.CausalAdmission.Recovery
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraStoreApi.Evaluation
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.ReservedGrant

/-! A candidate and its placement alternative must account for the same
resources at admission. Covering a planned charge and covering an actual
reservation require opposite bounds. The retry theorem tracks the same
operation through preparation, loss of service and receipt recovery. -/

namespace Hydra.CausalAdmission

open Hydra.Completion Hydra.Scheduler

/-- The placement fits when the counted charges bound the previous load
and the demand of this particular worker choice. -/
public theorem Ready.covers {R : Type} {s : Scope R} {c : Candidate}
    (ready : Ready s c) (r : R) {held demand : Nat}
    (baseline : held ≤ Capacity.load s.reservation.context.charge s.reservation.held r)
    (priced : demand ≤ s.reservation.context.charge (c.key, 0) r) :
    held + demand ≤ s.reservation.context.limit r := by
  obtain ⟨_, _, fresh, _, _, _, _, fits⟩ := ready
  have bound := fits r
  rw [Capacity.load, Finset.sum_insert fresh, Nat.add_comm] at bound
  exact (Nat.add_le_add baseline priced).trans bound

/-- Both candidates pass the same initial check separately if the authority
charges only the first worker. The snapshot has a full second worker and
charges each alternative to its own worker, so only the first fits. -/
public theorem worker_charge :
    let job : Job := ⟨"drv", [("dev", none)]⟩
    let seed : Reports := .initial ⟨1, 2, 3⟩
    let reports := (seed.offer ["a"] (.ok job)).2
    let a : Candidate := ⟨⟨1, 0⟩, 7, 1, ⟨4, (1, 2, 3), ["a"], job, "dev"⟩⟩
    let b : Candidate := { a with operation := 8, worker := 2 }
    let offer (c : Candidate) : Snapshot.Alternative :=
      ⟨toString c.operation, toString c.worker, if c.worker = 1 then #[1, 0] else #[0, 1]⟩
    let snapshot : Snapshot := ⟨"s", #[⟨"1", 1, 0⟩, ⟨"2", 1, 1⟩],
      #[⟨"a", .realization, #[offer a, offer b]⟩]⟩
    let plan (c : Candidate) : Snapshot.Plan := ⟨"s", #[⟨"a", .realization, offer c⟩]⟩
    let other : Attempt := (⟨0, 0⟩, 0)
    let context : Context (Fin 2) := ⟨fun _ => reports, fun _ _ _ => true,
      fun _ _ => true, fun _ _ => true, fun i => snapshot.resources[i.val].limit,
      fun k i => if k = other then snapshot.resources[i.val].held else (offer a).charges[i.val]?.getD 0⟩
    let s : Scope (Fin 2) := ⟨⟨{other}, context⟩, GrantRecovery.State.empty.reserve a.key⟩
    Admitted s a ∧ Admitted s b ∧
      (∀ i : Fin 2, snapshot.resources[i.val].held + (offer a).charges[i.val]?.getD 0 ≤
        snapshot.resources[i.val].limit) ∧
      context.charge (b.key, 0) 1 < (offer b).charges[1]?.getD 0 ∧
      snapshot.validate (plan b) ≠ .ok () := by
  intro job seed reports a b offer snapshot plan other context s
  have ready : Ready s a := (enabled_iff ..).mp (by decide +revert)
  refine ⟨admit ready, admit ((enabled_iff ..).mp ?_), ?_, ?_, ?_⟩
  · clear ready
    decide +revert
  · intro i
    apply ready.covers i
    · simp [Capacity.load, s, context]
    · exact le_rfl
  · exact Nat.lt_succ_self 0
  · intro valid
    exact (by decide : ¬ 1 + 1 ≤ 1) (snapshot.validate_capacity _ valid ⟨1, Nat.lt_succ_self 1⟩)

open Cslib SchedulerProgress Snapshot

variable {R : Type}

/-- During a recovery interval the selected offer still covers this exact
worker's charge. Competing holds may now include the rest of the selected
batch. Every authority dimension needs a corresponding snapshot bound. -/
@[expose] public def Covered (s : Snapshot) (p : Plan) (x : Selection)
    (scope : Scope R) (c : Candidate) : Prop :=
  (c.key, 0) ∉ scope.reservation.held ∧
  scope.reservation.context.allowed c.key c.worker c.work = true ∧
  scope.reservation.context.compatible c.worker c.work.job = true ∧
  scope.reservation.context.usable c.worker c.work = true ∧
  c.work.present (scope.reservation.context.reports c.work.invocation) = true ∧
  ∀ r, ∃ i : Fin s.resources.size,
    s.resources[i.val].limit ≤ scope.reservation.context.limit r ∧
    scope.reservation.context.charge (c.key, 0) r ≤ Visits.cost s i x.alternative ∧
    Capacity.load scope.reservation.context.charge scope.reservation.held r ≤
      s.resources[i.val].held +
        ((p.selected.toList.erase x).map fun y => Visits.cost s i y.alternative).sum

variable {s : Snapshot} {p : Plan} {x : Selection} {c : Candidate}

/-- Validation bounds all other selected charges and this choice together.
Freshness and the initial assignment comparison remain separate checks. -/
public theorem Covered.ready {scope : Scope R}
    (cover : Covered s p x scope c) (valid : s.validate p = .ok ()) (chosen : x ∈ p.selected)
    (fresh : scope.completion.records (c.key, c.operation) = none)
    (current : scope.completion.authority c.key = .pending none) : Ready scope c := by
  obtain ⟨unused, allowed, compatible, usable, present, budget⟩ := cover
  refine ⟨fresh, current, unused, allowed, compatible, usable, present, fun r => ?_⟩
  obtain ⟨i, limit, demand, load⟩ := budget r
  have fits := s.validate_capacity p valid i
  let price := fun y : Selection => Visits.cost s i y.alternative
  change s.resources[i.val].held + (p.selected.toList.map price).sum ≤ s.resources[i.val].limit at fits
  rw [((List.perm_cons_erase (Array.mem_def.mp chosen)).map price).sum_eq,
    List.map_cons, List.sum_cons] at fits
  rw [Capacity.load, Finset.sum_insert unused]
  change scope.reservation.context.charge (c.key, 0) r +
    Capacity.load scope.reservation.context.charge scope.reservation.held r ≤ _
  dsimp only [price] at fits; omega

variable [Fintype R]

/-- Tick zero is the durable preparation of the selected call. The prefix
before `resume` may include a committed grant with no delivered reply.
A restored controller continues the same record and caller projections.
Only an unrecorded operation needs the post-recovery budget and eligibility. -/
public structure Retry (s : Snapshot) (p : Plan) (x : Selection) (c : Candidate)
    (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (resume service response : Nat) : Prop where
  /-- Preparation stores the complete request, including the worker and operation. -/
  pending : (states 0).caller = .pending c.call
  /-- No result was recorded when the call was prepared. -/
  fresh : (states 0).record c.call = none
  /-- Each cycle, including replacement, preserves the focused protocol projections. -/
  steps : Reconciles states contacts c 0 (resume + service + response)
  /-- The original generation remains unassigned until its comparison. -/
  current : ∀ t, t ≤ resume + service + response → (states t).record c.call = none →
    (states t).authority.completion.authority c.key = .pending none
  /-- While the receipt is absent, the budget and policy cover the restored call. -/
  interval : ∀ t, resume ≤ t → t ≤ resume + service → (states t).record c.call = none →
    Covered s p x (states t).authority c
  /-- Bounded service from the restored authority, even if the reply is lost. -/
  contact : ∃ t, resume ≤ t ∧ t ≤ resume + service ∧ contacts t ≠ .unavailable
  /-- An observation in the response interval can include a receipt lookup. -/
  heard : ∃ t, resume + service ≤ t ∧ t ≤ resume + service + response ∧ contacts t = .observed

/-- A contact in the protected interval forces an opportunity by its end.
If the operation was recorded before recovery, its earlier first opportunity
already suffices. The later observation gives the caller the exact receipt. -/
public theorem Retry.first_grant {states : ωSequence (Focus R)} {contacts : ωSequence Contact}
    {resume service response : Nat} (retry : Retry s p x c states contacts resume service response)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected) :
    ∃ t, t ≤ resume + service ∧ contacts t ≠ .unavailable ∧
      (states t).caller = .pending c.call ∧ (states t).record c.call = none ∧
      Admitted (states t).authority c ∧
      (states (resume + service + response + 1)).caller = .settled c.call (.granted 0) ∧
      (states (resume + service + response + 1)).record c.call = some ⟨c.call.request, .granted 0⟩ := by
  obtain ⟨u, lo, hi, sent⟩ := retry.contact
  have opportunity : ∃ t, t ≤ u ∧ Opportunity (states t).authority c (contacts t) := by
    by_contra missing
    have absent := (wait_until retry.steps retry.pending retry.fresh (Nat.zero_le u) (by omega)
      (fun t _ lt yes => missing ⟨t, lt.le, yes⟩)).2
    have ready := (retry.interval u lo hi absent).ready (s.plan_valid p planned) chosen
      absent (retry.current u (by omega) absent)
    exact missing ⟨u, le_rfl, sent, (Bool.and_eq_true_iff.mp ((enabled_iff ..).mpr ready)).2⟩
  obtain ⟨t, le, found⟩ := opportunity
  have w : Window states contacts c 0 (resume + service + response) :=
    ⟨retry.fresh, retry.steps, ⟨t, Nat.zero_le _, by omega, found⟩, fun k _ bound _ => retry.current k bound⟩
  obtain ⟨first, low, high, reached, earlier, admitted, accepted, known⟩ := w.outcome retry.pending
  obtain ⟨pending, fresh⟩ := wait_until retry.steps retry.pending retry.fresh low high earlier
  obtain ⟨last, lower, upper, heard⟩ := retry.heard
  have firstLe : first ≤ t := le_of_not_gt fun lt => earlier t (Nat.zero_le _) lt found
  exact ⟨first, by omega, reached.1, pending, fresh, admitted, known.mpr ⟨last, by omega, upper, heard⟩, accepted.1⟩

/-- Project the admission and eventual receipt without retaining the state
immediately before the first successful submission. -/
public theorem Retry.outcome {states : ωSequence (Focus R)} {contacts : ωSequence Contact}
    {resume service response : Nat} (retry : Retry s p x c states contacts resume service response)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected) :
    ∃ t, t ≤ resume + service ∧ contacts t ≠ .unavailable ∧ Admitted (states t).authority c ∧
      (states (resume + service + response + 1)).caller = .settled c.call (.granted 0) ∧
      (states (resume + service + response + 1)).record c.call = some ⟨c.call.request, .granted 0⟩ := by
  obtain ⟨t, hi, sent, _, _, result⟩ := retry.first_grant planned chosen
  exact ⟨t, hi, sent, result⟩

/-- Count committed turns from the restored cursor on an append-only source.
At the first visit to this realization, assume the deployment maps the chosen
offer to worker and operation identities and durably prepares the same
generation and work. Retry ticks start with that call and allow a cut before
or after the authority commits. The conclusion covers historical admission
and caller knowledge. Dispatch and completion need further evidence. -/
public theorem paged_recovery {n : Nat} {i : Fin (n+1)} {snapshots : Nat → Snapshot}
    (w : Visits.Watch i snapshots) (key : Key) (work : Work)
    (candidate : Nat → Alternative → Candidate)
    (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (start resume service response : Nat)
    (kind : w.kind = .realization)
    (turns : ∀ t, start ≤ t → t ≤ start + (w.page start).delay w.rank →
      Visits.Step w.rank (w.page t) (w.page (t+1)) ∧ w.submitted t)
    (room : w.window start)
    (prepare : ∀ t, start ≤ t → t ≤ start + (w.page start).delay w.rank →
      (w.page t).visits w.rank → (∀ u, start ≤ u → u < t → ¬(w.page u).visits w.rank) →
      ∀ plan, (snapshots (Visits.slot i t)).plan = .ok plan →
      ∀ a ∈ (w.offers t).toList, Selection.mk w.id .realization a ∈ plan.selected →
      let c := candidate t a
      c.key = key ∧ c.work = work ∧
        Retry (snapshots (Visits.slot i t)) plan ⟨w.id, .realization, a⟩ c
          states contacts resume service response) :
    ∃ t, start ≤ t ∧ t ≤ start + (w.page start).delay w.rank ∧ (w.page t).visits w.rank ∧
      (∀ u, start ≤ u → u < t → ¬(w.page u).visits w.rank) ∧
      ∃ plan, (snapshots (Visits.slot i t)).plan = .ok plan ∧
      ∃ a ∈ (w.offers t).toList, Selection.mk w.id .realization a ∈ plan.selected ∧
      let c := candidate t a
      c.key = key ∧ c.work = work ∧ (states 0).caller = .pending c.call ∧
      ∃ u, u ≤ resume + service ∧ contacts u ≠ .unavailable ∧ Admitted (states u).authority c ∧
        (states (resume + service + response + 1)).caller = .settled c.call (.granted 0) ∧
        (states (resume + service + response + 1)).record c.call = some ⟨c.call.request, .granted 0⟩ := by
  classical
  have hit := Visits.bounded (pages := w.page) (k := w.rank) start (fun t lo hi => (turns t lo hi).1)
  obtain ⟨lo, hi, seen⟩ := Nat.find_spec hit
  have first : ∀ u, start ≤ u → u < Nat.find hit → ¬(w.page u).visits w.rank :=
    fun u lower earlier found => Nat.find_min hit earlier ⟨lower, by omega, found⟩
  have fits := room (Nat.find hit) lo hi
  obtain ⟨plan, planned, a, offered, chosen⟩ :=
    Visits.selected ((turns (Nat.find hit) lo hi).2 seen (List.ne_nil_of_mem fits.choose_spec.1)) fits
  change Selection.mk w.id w.kind a ∈ plan.selected at chosen
  rw [kind] at chosen
  obtain ⟨generation, exactWork, retry⟩ := prepare (Nat.find hit) lo hi seen first plan planned a offered chosen
  exact ⟨Nat.find hit, lo, hi, seen, first, plan, planned, a, offered, chosen, generation, exactWork,
    retry.pending, retry.outcome planned chosen⟩

/-! Shared one-slot budget setup used by `stale_budget` and `separated_capacity`. -/
namespace OneSlot

@[expose] public def job : Job := ⟨"drv", [("out", none)]⟩
@[expose] public def reports : Reports := ((.initial ⟨1, 2, 3⟩ : Reports).offer ["a"] (.ok job)).2
@[expose] public def candidate : Candidate := ⟨⟨1, 0⟩, 7, 1, ⟨4, (1, 2, 3), ["a"], job, "out"⟩⟩
@[expose] public def alt : Snapshot.Alternative := ⟨"7", "1", #[1]⟩
@[expose] public def snapshot : Snapshot := ⟨"s", #[⟨"pool", 1, 0⟩], #[⟨"a", .realization, #[alt]⟩]⟩
@[expose] public def selection : Snapshot.Selection := ⟨"a", .realization, alt⟩
@[expose] public def plan : Snapshot.Plan := ⟨"s", #[selection]⟩
@[expose] public def context : Context Unit :=
  ⟨fun _ => reports, fun _ _ _ => true, fun _ _ => true, fun _ _ => true, fun _ => 1, fun _ _ => 1⟩
@[expose] public def free : Focus Unit :=
  ⟨⟨⟨∅, context⟩, GrantRecovery.State.empty.reserve candidate.key⟩, .pending candidate.call⟩
@[expose] public def busy : Focus Unit :=
  { free with authority.reservation.held := {(⟨0, 0⟩, 0)} }

end OneSlot

#guard (OneSlot.snapshot.validate ⟨"s", #[]⟩).toOption.isSome

/-- A different allocation takes the sole unit after a valid first-fit
selection on a schema-checked snapshot. An observed refusal leaves the call
pending. The new hold exceeds the allowance for the rest of this plan. -/
public theorem stale_budget :
    OneSlot.snapshot.validate ⟨"s", #[]⟩ = .ok () →
    OneSlot.snapshot.plan = .ok OneSlot.plan ∧ OneSlot.selection ∈ OneSlot.plan.selected ∧
      Ready OneSlot.free.authority OneSlot.candidate ∧
      OneSlot.snapshot.resources[0].held + ((OneSlot.plan.selected.toList.erase OneSlot.selection).map fun y =>
        Visits.cost OneSlot.snapshot ⟨0, by decide⟩ y.alternative).sum <
          Capacity.load OneSlot.context.charge OneSlot.busy.authority.reservation.held () ∧
      (submit OneSlot.busy.authority OneSlot.candidate).1 = .reservationRefused ∧
      cycle Context.limit Context.charge authorize eligible OneSlot.busy .observed = OneSlot.busy := by
  intro checked
  have ready : Ready OneSlot.free.authority OneSlot.candidate := (enabled_iff ..).mp (by
    dsimp only [OneSlot.free, OneSlot.context, OneSlot.candidate, OneSlot.reports, OneSlot.job]; decide +revert)
  refine ⟨?_, by simp [OneSlot.plan], ready, ?_, ?_, ?_⟩
  · rw [Snapshot.plan_eq_fast]
    simp only [planFast, ((validate_iff _ _).mp checked).1, Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [OneSlot.snapshot, OneSlot.plan, OneSlot.selection, scan, pick, canPlace, limit, charge, OneSlot.alt]
  · simp [OneSlot.snapshot, OneSlot.plan, OneSlot.selection, Capacity.load, OneSlot.busy, OneSlot.free, OneSlot.context]
  · simp [OneSlot.busy, OneSlot.free, OneSlot.context, OneSlot.candidate, OneSlot.reports, OneSlot.job]; rfl
  · simp [OneSlot.busy, OneSlot.free, OneSlot.context, OneSlot.candidate, OneSlot.reports, OneSlot.job]; rfl

end Hydra.CausalAdmission
