module

public import HydraAuthorityLaws.Execution.PrefixService
public import HydraAuthorityLaws.Execution.GrantAuthorization
public import HydraEvaluationLaws.MembershipHistory
public import HydraEvaluationLaws.ReportReordering
import all HydraAuthorityLaws.Execution.PrefixService
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant
import all HydraAuthority.GrantProposal
import all HydraAuthorityLaws.Execution.SchedulerProgress
import all HydraIngestion.EvaluationIngestion
import all HydraEvaluationLaws.MembershipHistory
import all HydraEvaluationLaws.ReportReordering
import all HydraIngestion.ReportDelivery
import all HydraIngestion.ReportStream
import all HydraStoreApi.Evaluation
import all Batteries.Data.Except

/-! Bounded first admission on a fixed roster. A visit is one atomic
opportunity to prepare and submit a new operation at the current authority.
The delayed-contact variant treats preparation and a later authoritative
contact separately. Inputs, authorizations, roster membership and charges
are observations supplied by the deployment. Physical launch, evaluation
verdict and progress of external services require additional evidence. -/

namespace Hydra.CausalAdmission

open Hydra.Completion Cslib

/-- Positive job data. Output paths can remain unknown until realization. -/
public structure Job where
  /-- The reported derivation identity. -/
  derivation : String
  /-- Named outputs and any paths already known. -/
  outputs : List (String × Option String)
  deriving DecidableEq

/-- Accepted reports for one invocation. A false finish denotes failure. -/
public abbrev Reports := Evaluation.Prefix Nat Nat Nat (List String) Job String Bool

/-- The exact work carried by the policy claim and the grant. -/
public structure Work where
  /-- Invocation identity, independent of the input observation. -/
  invocation : Nat
  /-- The input observation identifier, effective inputs and provenance. -/
  source : Nat × Nat × Nat
  /-- Segmented job name. -/
  name : List String
  /-- Complete accepted job. -/
  job : Job
  /-- Selected member of its output list. -/
  output : String
  deriving DecidableEq

/-- A particular operation for the initial assignment of a request. -/
public structure Candidate where
  /-- The request generation. -/
  key : Key
  /-- The operation identity within that generation. -/
  operation : Nat
  /-- The selected worker. -/
  worker : Nat
  /-- The report and selection. -/
  work : Work
  deriving DecidableEq

/-- Allocation identity within a shared reservation domain. -/
public abbrev Attempt := Key × Authorized.Assignment

/-- A snapshot of the policy inputs at the reservation scope. -/
public structure Context (R : Type) where
  /-- Accepted discoveries, indexed by invocation. -/
  reports : Nat → Reports
  /-- Authorization for this generation, worker and exact selection. -/
  allowed : Key → Nat → Work → Bool
  /-- Compatibility of a worker with this job. -/
  compatible : Nat → Job → Bool
  /-- Usability of the inputs for the selected work at the worker. -/
  usable : Nat → Work → Bool
  /-- Limits for the whole scope. -/
  limit : R → Nat
  /-- Charges per attempt in each resource, including existing holds. -/
  charge : Attempt → R → Nat

/-- Shared completion and reservation state. -/
public abbrev Scope (R : Type) := ReservedGrant.State Attempt (Context R) Nat Nat Work Work

/-- The complete submission, including the first assignment's allocation. -/
@[expose] public def Candidate.call (c : Candidate) :
    GrantProposal.Call Nat Nat (ReservedGrant.Placement Attempt Work Work) :=
  ⟨c.key, c.operation, ⟨c.worker, none, ⟨c.work, [(c.key, 0)], c.work⟩⟩⟩

/-- Evidence needed at the selected invocation, without any finish test. -/
@[expose] public def Work.present (w : Work) (p : Reports) : Bool :=
  decide ((p.source.id, p.source.effectiveInputs, p.source.provenance) = w.source ∧
    p.report w.name = some (.ok w.job) ∧ w.output ∈ w.job.outputs.map Prod.fst)

/-- Positive evidence identifies the original source, the entire job and
a selected output. The path of that output may still be unknown. -/
public theorem Work.present_iff (w : Work) (p : Reports) :
    w.present p = true ↔
    p.result.membership w.name = some (⟨w.source.1, w.source.2.1, w.source.2.2⟩, w.job) ∧
    ∃ path, (w.output, path) ∈ w.job.outputs := by
  rw [Evaluation.Result.membership_iff_lookup, Evaluation.Discovery.lookup_present_iff]
  unfold present; rw [decide_eq_true_eq]
  simp only [Evaluation.Prefix.result, Evaluation.Prefix.discovery, List.mem_map]
  exact ⟨fun ⟨eq, rep, ⟨_, path⟩, m, rfl⟩ => ⟨⟨eq ▸ rfl, rep⟩, path, m⟩,
    fun ⟨⟨src, rep⟩, path, m⟩ => ⟨by simp [← src], rep, (w.output, path), m, rfl⟩⟩

variable {R : Type}

local notation "Proposed" => Reservation.Proposal Attempt (Key × Nat × Work)

/-- Check the policy authorization for the exact routed work. -/
@[expose] public def authorize (s : Reservation.State Attempt (Context R)) (p : Proposed) : Prop :=
  s.context.allowed p.claim.1 p.claim.2.1 p.claim.2.2 = true

/-- Check compatibility, usable inputs and accepted report at the transaction. -/
@[expose] public def eligible (s : Reservation.State Attempt (Context R)) (p : Proposed) : Prop :=
  let w := p.claim.2.2
  s.context.compatible p.claim.2.1 w.job = true ∧ s.context.usable p.claim.2.1 w = true ∧
    w.present (s.context.reports w.invocation) = true

/-- Decide the supplied authorization observation. -/
public instance : DecidableRel (authorize (R := R)) := fun _ _ => by unfold authorize; infer_instance

/-- Decide job eligibility from the observed facts. -/
public instance : DecidableRel (eligible (R := R)) := fun _ _ => by unfold eligible; infer_instance

/-- A first decision proposal can pass a supplied result policy and guard
only for the currently dispatched operation and full placement. Retries
of an already recorded decision belong to the separate recovery protocol. -/
@[expose] public def decideJob (accept : Work → Outcome → Bool)
    (s : Scope R) (c : Candidate) (outcome : Outcome) :
    Option (Authorized.ResolveResult × Scope R) :=
  if accept c.work outcome ∧ s.completion.pendingDispatch c.key =
      some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ then
    let resolved := s.completion.resolve c.key c.worker 0 outcome
    some (resolved.1, { s with completion := resolved.2 })
  else none

/-- Every first proposal must match the exact current dispatch and pass
the result policy. It commits under that assignment without releasing
any capacity. The guard does not establish a live hold. Admissibility
of the supplied result policy itself is external. -/
public theorem decision_safe {accept : Work → Outcome → Bool} {s next : Scope R}
    {c : Candidate} {outcome : Outcome} {result : Authorized.ResolveResult}
    (answered : decideJob accept s c outcome = some (result, next)) :
    accept c.work outcome = true ∧ s.completion.pendingDispatch c.key =
      some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ ∧
    result = .committed ∧ next.reservation = s.reservation ∧
    next.completion.authority c.key = .terminal 0 outcome := by
  unfold decideJob at answered; split at answered <;> cases answered
  rename_i permit; have current := permit.2; unfold GrantRecovery.State.pendingDispatch at current
  split at current <;> try cases current
  split at current <;> try cases current
  rename_i assignment _ _ assigned granted matching
  have worker := congrArg GrantRecovery.Dispatch.claimant (Option.some.inj current)
  have zero := congrArg GrantRecovery.Dispatch.assignment (Option.some.inj current)
  simp only at worker zero; subst assignment
  simp [permit.1, permit.2, GrantRecovery.State.resolve, assigned, granted, matching, worker,
    Authorized.State.resolve]

variable [Fintype R]

/-- The visible checks for a new initial operation on this exact candidate. -/
@[expose] public def Ready (s : Scope R) (c : Candidate) : Prop :=
  s.completion.records (c.key, c.operation) = none ∧
  s.completion.authority c.key = .pending none ∧
  (c.key, 0) ∉ s.reservation.held ∧
  s.reservation.context.allowed c.key c.worker c.work = true ∧
  s.reservation.context.compatible c.worker c.work.job = true ∧
  s.reservation.context.usable c.worker c.work = true ∧
  c.work.present (s.reservation.context.reports c.work.invocation) = true ∧
  Capacity.withinCapacity s.reservation.context.limit s.reservation.context.charge
    (insert (c.key, 0) s.reservation.held)

/-- The actual authority transition, even when a stale plan would overfill it. -/
@[expose] public def submit (s : Scope R) (c : Candidate) :=
  s.reserveGrant Context.limit Context.charge authorize eligible c.key c.operation c.call.request

/-- The scheduler's executable check before fresh submission. -/
@[expose] public def enabled (s : Scope R) (c : Candidate) : Bool :=
  (s.completion.records (c.key, c.operation)).isNone &&
    decide (s.completion.authority c.key = .pending none) &&
    (s.reservation.reserve Context.limit Context.charge authorize eligible
      (ReservedGrant.State.reservationProposal c.key c.call.request)).1

/-- The check uses the current permissions, inputs, reports and load. -/
public theorem enabled_iff (s : Scope R) (c : Candidate) :
    enabled s c = true ↔ Ready s c := by
  simp [enabled, Reservation.State.reserve_succeeds_iff, Reservation.State.admissible,
    ReservedGrant.State.reservationProposal, Candidate.call, authorize, eligible, Ready,
    Finset.disjoint_singleton_right, and_assoc]

/-- Admission records the original placement, current dispatch and complete
allocation. At that instant, the charged permission can be exercised if it
is pending. This does not assert the worker ever receives the permission. -/
@[expose] public def Admitted (s : Scope R) (c : Candidate) : Prop :=
  let result := submit s c
  result.1 = .grant (.recorded (.granted 0)) ∧
    GrantAuthorization.Live s.reservation.context c.call 0 result.2 ∧
    result.2.reservation.held = insert (c.key, 0) s.reservation.held ∧
    Capacity.withinCapacity result.2.reservation.context.limit result.2.reservation.context.charge
      result.2.reservation.held ∧
    GrantAuthorization.start Context.limit Context.charge authorize eligible s c.call 0 [] .pending =
      (.started, .active)

/-- Every passing visit supports a real fresh grant against the shared scope.
No end marker, producer progress or unreported name is needed. -/
public theorem admit {s : Scope R} {c : Candidate} (ready : Ready s c) : Admitted s c := by
  have ok := (enabled_iff s c).mpr ready
  simp only [enabled, Bool.and_eq_true, Reservation.State.reserve_succeeds_iff] at ok
  have granted : (submit s c).1 = .grant (.recorded (.granted 0)) :=
    (s.fresh_grant_iff Context.limit Context.charge authorize eligible c.key c.operation
      c.call.request 0 ready.1).mpr ⟨ok.2, by simp [Authorized.State.assign, Candidate.call, ready.2.1]⟩
  have inst := (s.fresh_grant_installs Context.limit Context.charge authorize eligible c.key c.operation c.call.request 0 ready.1 granted).1
  exact ⟨granted, GrantAuthorization.live_through_history Context.limit Context.charge authorize eligible s c.call 0 [] ready.1 granted (by simp),
    by rw [submit, inst]; simp [Candidate.call], by rw [submit, inst]; exact ok.2.2.2.2.2,
    ite_eq_left ⟨ready.1, granted, by simp [Candidate.call], by simp⟩⟩

/-- An accepted positive report and an output listed in it suffice for
selection at the original source, without a finish observation. -/
public theorem present_after_insert (w : Work) (p : Reports)
    (source : (p.source.id, p.source.effectiveInputs, p.source.provenance) = w.source)
    (inserted : (p.offer w.name (.ok w.job)).1 = .inserted)
    (selected : ∃ path, (w.output, path) ∈ w.job.outputs) :
    w.present (p.offer w.name (.ok w.job)).2 = true := by
  rw [Work.present_iff, Evaluation.Result.membership_iff_lookup]
  exact ⟨⟨by rw [p.offer_preserves_result_source, ← source]; rfl,
    p.offer_lookup_of_inserted _ _ inserted⟩, selected⟩

/-- A conflicting answer leaves the first selection intact. Recording
a failed finish preserves it too. Neither observation validates aggregate
success. This policy retains earlier evidence until separately withdrawn. -/
public theorem conflict_and_failure {w : Work} {p : Reports}
    (positive : w.present p = true) (opened : p.phase = .open)
    (later : Except String Job) (different : later ≠ .ok w.job) :
    p.offer w.name later = (.conflict, p) ∧
    w.present (p.finish false) = true ∧ (p.finish false).phase = .sealed false none := by
  unfold Work.present at positive
  have report := (decide_eq_true_eq.mp positive).2.1
  exact ⟨by simp [Evaluation.Prefix.offer, Evaluation.Phase.offerDisposition, opened, report, Ne.symm different],
    positive, by simp [Evaluation.Prefix.finish, Evaluation.Phase.finish, opened]⟩

/-- One roster observation. A candidate is tagged by the exact proposed
work and worker, not just an anonymous availability flag. -/
public structure Tag where
  /-- The exact proposed selection. -/
  candidate : Candidate
  /-- Can this selection use an initial grant now? -/
  enabled : Bool
  /-- The separately observable discovery barrier. -/
  finished : Bool

variable {n : Nat}

/-- The shared scope and all currently registered proposals. -/
public structure Frame (R : Type) (n : Nat) where
  /-- The scope immediately before this decision. -/
  scope : Scope R
  /-- A finite roster with at least one position. -/
  roster : Fin (n + 1) → Candidate

/-- The information supplied to a scheduling strategy at a tick. -/
@[expose] public def Frame.observe (f : Frame R n) (index : Fin (n + 1)) : Tag :=
  let c := f.roster index
  ⟨c, enabled f.scope c,
    match (f.scope.reservation.context.reports c.work.invocation).phase with
    | .open => false
    | .sealed .. => true⟩

/-- A fixed strategy can defer or visit one position using any observation
through the current tick. It has no access to the continuation. -/
public abbrev Strategy (n : Nat) :=
  (tick : Nat) → (Fin (tick + 1) → Fin (n + 1) → Tag) → Option (Fin (n + 1))

/-- The chosen position before the authority's current eligibility check. -/
@[expose] public def visit (policy : Strategy n) (run : ωSequence (Frame R n)) (tick : Nat) :=
  policy tick (fun i => (run i.val).observe)

/-- Prepare the exact observed operation on a permitted visit. -/
@[expose] public def propose (policy : Strategy n) (run : ωSequence (Frame R n)) (tick : Nat) :
    Option Candidate := do
  let index ← visit policy run tick
  let tag := (run tick).observe index
  if tag.enabled then some tag.candidate else none

/-- A legal change in future arrivals, failures or verdicts cannot affect
the chosen operation under equal tagged observation prefixes. -/
public theorem causal (policy : Strategy n) (left right : ωSequence (Frame R n)) (tick : Nat)
    (same : ∀ i ≤ tick, (left i).observe = (right i).observe) :
    propose policy left tick = propose policy right tick := by
  have equal : visit policy left tick = visit policy right tick :=
    congrArg (policy tick) (funext fun i => same _ (Nat.le_of_lt_succ i.isLt))
  unfold propose; rw [equal, same tick le_rfl]

/-- Every preparation made this way is enabled in that frame. An atomic
submission then installs exactly that work, regardless of strategy. -/
public theorem proposed_safe {policy : Strategy n} {run : ωSequence (Frame R n)} {tick : Nat}
    {c : Candidate} (proposed : propose policy run tick = some c) :
    (∃ i, visit policy run tick = some i ∧ (run tick).roster i = c) ∧
    Ready (run tick).scope c ∧ Admitted (run tick).scope c := by
  unfold propose at proposed; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Frame.observe] at proposed
  obtain ⟨i, chosen, picked⟩ := proposed
  by_cases acc : enabled (run tick).scope ((run tick).roster i) = true <;> simp [acc] at picked
  subst c; have ready := (enabled_iff ..).mp acc; exact ⟨⟨i, chosen, rfl⟩, ready, admit ready⟩

/-- Round-robin visits all tags, including jobs of a stalled evaluator. -/
@[expose] public def rotating : Strategy n :=
  fun tick _ => some ⟨tick % (n + 1), Nat.mod_lt _ (by omega)⟩

/-- Changing only seal observations has no effect on this strategy. -/
public theorem seal_independent (left right : ωSequence (Frame R n)) (tick : Nat)
    (same : ∀ i, ((left tick).observe i).candidate = ((right tick).observe i).candidate ∧
      ((left tick).observe i).enabled = ((right tick).observe i).enabled) :
    propose rotating left tick = propose rotating right tick := by
  let i : Fin (n + 1) := ⟨tick % (n + 1), Nat.mod_lt _ (by omega)⟩
  change (if ((left tick).observe i).enabled then some ((left tick).observe i).candidate else none) =
    (if ((right tick).observe i).enabled then some ((right tick).observe i).candidate else none)
  rw [(same i).1, (same i).2]

/-- A visit to each slot occurs within one rotation, without
any fairness assumption about how many other slots are ready. -/
public theorem turn (run : ωSequence (Frame R n)) (start : Nat) (i : Fin (n + 1)) :
    ∃ t, start ≤ t ∧ t < start + (n + 1) ∧ visit rotating run t = some i := by
  let base := start / (n + 1) * (n + 1)
  have repr : start % (n + 1) + base = start := by dsimp [base]; rw [Nat.mul_comm, Nat.mod_add_div]
  have bound := Nat.mod_lt start (show 0 < n + 1 by omega)
  let t := if start % (n + 1) ≤ i.val then i.val + base else i.val + base + (n + 1)
  refine ⟨t, by dsimp [t]; split <;> omega, by dsimp [t]; split <;> omega,
    congrArg some (Fin.ext (by change t % (n + 1) = i.val; dsimp [t]; split <;> simp [base, Nat.mod_eq_of_lt i.isLt]))⟩

private theorem first_turn (run : ωSequence (Frame R n)) (start : Nat) (i : Fin (n + 1)) :
    ∃ t, start ≤ t ∧ t < start + (n + 1) ∧ visit rotating run t = some i ∧
      ∀ u, start ≤ u → u < t → visit rotating run u ≠ some i := by
  have h := turn run start i
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2,
    fun u lo lt seen => Nat.find_min h lt ⟨lo, lt_trans lt (Nat.find_spec h).2.1, seen⟩⟩

/-- The one-candidate projection, including its actual readiness, whether
it is visited, and the phase of the cited discovery. -/
@[expose] public def watch (run : ωSequence (Frame R n)) (i : Fin (n + 1)) :
    ωSequence PrefixService.Observation :=
  ⟨fun t => ⟨((run t).observe i).enabled, decide (visit rotating run t = some i),
    ((run t).observe i).finished⟩⟩

/-- Every position receives the recurring visits required by prefix service. -/
public theorem recurring (run : ωSequence (Frame R n)) (i : Fin (n + 1)) :
    ∃ᶠ t in Filter.atTop, (watch run i t).visited = true :=
  Filter.frequently_atTop.mpr fun start =>
    let ⟨t, later, _, seen⟩ := turn run start i; ⟨t, later, decide_eq_true seen⟩

/-- Each proposal produces the exact authority state of the next frame.
Other ticks may expose new reports, policy changes or competing actions. -/
@[expose] public def Serves (run : ωSequence (Frame R n)) : Prop :=
  ∀ t c, propose rotating run t = some c → (run (t + 1)).scope = (submit (run t).scope c).2

/-- A fixed candidate stays ready while waiting for its first turn. No
capacity, eligibility or fresh-operation premise is imposed after it. -/
@[expose] public def Waiting (run : ωSequence (Frame R n)) (start : Nat) (i : Fin (n + 1))
    (c : Candidate) : Prop :=
  ∀ t, start ≤ t → t < start + (n + 1) →
    (∀ u, start ≤ u → u < t → visit rotating run u ≠ some i) →
    (run t).roster i = c ∧ Ready (run t).scope c

/-- For every reliably serviced position that stays ready until its first
turn, the actual next scope has its charge, grant record and exact dispatch
within one rotation. Other positions may compete for the same resources.
Even permanent absence of a finish event does not obstruct this step. -/
public theorem within_rotation {run : ωSequence (Frame R n)} (served : Serves run)
    {start : Nat} {i : Fin (n + 1)} {c : Candidate} (waiting : Waiting run start i c) :
    ∃ t, start ≤ t ∧ t < start + (n + 1) ∧ visit rotating run t = some i ∧
      propose rotating run t = some c ∧ Admitted (run t).scope c ∧
      GrantAuthorization.Live (run t).scope.reservation.context c.call 0 (run (t + 1)).scope := by
  obtain ⟨t, lower, upper, visitAt, first⟩ := first_turn run start i
  obtain ⟨same, checks⟩ := waiting t lower upper first
  have prop : propose rotating run t = some c := by simp [propose, visitAt, Frame.observe, same, (enabled_iff ..).mpr checks]
  exact ⟨t, lower, upper, visitAt, prop, admit checks, by rw [served t c prop]; exact (admit checks).2.1⟩

/-- A seal-only update, including a failure or empty coverage certificate,
leaves every position's executable readiness unchanged. -/
public theorem finish_independent (s : Scope R) (inv : Nat) (verdict : Bool)
    (certificate : Option (Set (List String))) (c : Candidate) :
    let reports := s.reservation.context.reports
    let changed := Function.update reports inv ((reports inv).finish verdict certificate)
    let later := { s with reservation.context.reports := changed }
    enabled later c = enabled s c := by
  intro reports changed later; rw [Bool.eq_iff_iff, enabled_iff, enabled_iff]
  by_cases same : c.work.invocation = inv <;> simp [Ready, later, changed, reports, same]
  subst inv; intros; rfl

/-- The rotating slot also supplies visits to the separate prepared-call
protocol. Here preparation is local and can precede the authority contact.
Only the retained receipt follows after the service window. -/
public theorem delayed_service {run : ωSequence (Frame R n)} {i : Fin (n + 1)}
    {c : Candidate} (fixed : ∀ t, (run t).roster i = c)
    {states : ωSequence (SchedulerProgress.State Attempt (Context R) Nat Nat Work Work)}
    {contacts : ωSequence SchedulerProgress.Contact}
    (same : ∀ t, (states t).authority = (run t).scope)
    (prepare : PrefixService.PreparesBy PrefixService.eager (watch run i)
      (fun t => (states t).caller) c.call)
    (stable : ∀ t, (states t).caller = .unprepared → Ready (run t).scope c →
      visit rotating run t ≠ some i → Ready (run (t + 1)).scope c)
    (retry : ∀ t, (states t).caller = .unprepared → (states (t + 1)).caller = .pending c.call →
      PrefixService.RetryWindow Context.limit Context.charge authorize eligible
        (states.drop (t + 1)) (contacts.drop (t + 1)) c.call)
    (start : Nat) (idle : (states start).caller = .unprepared)
    (ready : Ready (run start).scope c) :
    ∃ t ≥ start, propose rotating run t = some c ∧ (states (t + 1)).caller = .pending c.call ∧
      ∃ a u, t + 1 < u ∧ (states u).caller = .settled c.call (.granted a) ∧
        (run u).scope.completion.records (c.key, c.operation) =
          some ⟨c.call.request, .granted a⟩ := by
  have en (t : Nat) : (watch run i t).enabled = true ↔ Ready (run t).scope c := by
    change enabled (run t).scope ((run t).roster i) = true ↔ _; rw [fixed, enabled_iff]
  obtain ⟨t, later, before, on, hit, pending⟩ := PrefixService.eventually_pending PrefixService.eager_prompt
    prepare (fun t b on m => (en _).mpr (stable t b ((en _).mp on) (fun h => m (decide_eq_true h))))
    (recurring run i) start idle ((en _).mpr ready)
  have turnAt : visit rotating run t = some i := of_decide_eq_true hit
  have prop : propose rotating run t = some c := by
    simp [propose, turnAt, Frame.observe, fixed, (enabled_iff ..).mpr ((en _).mp on)]
  obtain ⟨fresh, follows, srv, rsp, _, served, obs, holds⟩ := retry t before pending
  obtain ⟨a, u, _, _, settled, rec⟩ := SchedulerProgress.settles_within Context.limit Context.charge
    authorize eligible _ _ c.call follows 0 srv rsp (by rw [ωSequence.get_drop, Nat.add_zero]; exact pending)
    fresh (fun j _ upper => holds j (by omega)) ⟨srv, by omega, by omega, served⟩ ⟨rsp, by omega, by omega, obs⟩
  rw [ωSequence.get_drop] at settled rec
  refine ⟨t, later, prop, pending, a, t + 1 + u, ?_, settled, by rw [← same]; exact rec⟩
  by_contra! early; obtain rfl : u = 0 := by omega
  rw [Nat.add_zero, pending] at settled; contradiction

/-- Two positive jobs compete with an evaluator's existing hold. Both
fit the last slot in isolation. The first gets a live dispatch before
finish, while the second is refused against the actual updated ledger.
Changing only the cited input or selecting an absent output also fails. -/
public theorem shared_open_slot :
    let job : Job := ⟨"drv", [("dev", none)]⟩
    let seed : Reports := .initial ⟨1, 2, 3⟩
    let reports := ((seed.offer ["a"] (.ok job)).2.offer ["b"] (.ok job)).2
    let a : Candidate := ⟨⟨1, 0⟩, 7, 1, ⟨4, (1, 2, 3), ["a"], job, "dev"⟩⟩
    let b : Candidate := ⟨⟨2, 0⟩, 8, 1, ⟨4, (1, 2, 3), ["b"], job, "dev"⟩⟩
    let context : Context Unit := ⟨fun _ => reports, fun _ _ _ => true,
      fun _ _ => true, fun _ _ => true, fun _ => 2, fun _ _ => 1⟩
    let evaluator : Attempt := (⟨0, 0⟩, 0)
    let s : Scope Unit := ⟨⟨{evaluator}, context⟩,
      (GrantRecovery.State.empty.reserve a.key).reserve b.key⟩
    let next := (submit s a).2
    reports.phase = .open ∧ enabled s a = true ∧ enabled s b = true ∧
      enabled s { a with work.source := (1, 2, 5) } = false ∧
      enabled s { a with work.output := "out" } = false ∧
      Admitted s a ∧ evaluator ∈ next.reservation.held ∧
      (submit next b).1 = .reservationRefused ∧ (submit next b).2 = next := by
  intro job seed reports a b context evaluator s next
  have ready : enabled s a = true := by decide +revert
  have refused : submit next b = (.reservationRefused, next) :=
    next.reservation_refusal_unchanged Context.limit Context.charge authorize eligible
      b.key b.operation b.call.request (by clear ready; decide +revert) (by clear ready; decide +revert)
  refine ⟨rfl, ready, ?_, ?_, ?_, admit ((enabled_iff ..).mp ready), ?_,
    congrArg Prod.fst refused, by rw [refused]⟩
  all_goals clear refused ready; decide +revert

/-!
One receiver follows one protected evaluator history. Page attribution,
journal continuity across replacement and the policy observations supplied
at a grant are premises at the adapter boundary. The shared authority
orders first dispatches, including attempts by different controllers.
-/

namespace Discovery

open Hydra.Evaluator ReportDelivery ReportDelivery.State Hydra.Completion

public abbrev Delivery := Event (List String) Job String Bool
public abbrev Inbox := State (List String) Job String Bool

/-- The protected prefix can include a terminal marker. Its coverage and
outcome need independent evidence for this invocation and input. -/
public structure Producer where
  /-- Identity of this run, even for repeated evaluation of the same inputs. -/
  invocation : Nat
  /-- The observed inputs and their provenance. -/
  source : Evaluation.InputObservation Nat Nat Nat
  /-- Reports and any terminal marker from the protected history. -/
  journal : List Delivery
  /-- All entries agree by position and name and respect the declared bound. -/
  consistent : ∃ inbox, Witnesses inbox journal
  /-- Independent evidence rule for terminal results and coverage. -/
  certifies : Nat → Evaluation.InputObservation Nat Nat Nat →
    ReportStream.EndMarker (List String) Bool → Prop
  /-- The actual marker meets that rule for this invocation and source. -/
  verified : ∀ m, .ended m ∈ journal → certifies invocation source m

/-- A policy refresh changes permissions or input availability while
keeping the shared ledger and its charges. -/
public structure Policy where
  /-- Current permission for the key, worker and work. -/
  allowed : Key → Nat → Work → Bool
  /-- Current worker compatibility with this job. -/
  compatible : Nat → Job → Bool
  /-- Availability of the required inputs at the worker. -/
  usable : Nat → Work → Bool

/-- A page may repeat or omit entries, including the end marker. -/
public inductive Contact where
  /-- Read reports or a terminal marker with their attribution. -/
  | page (invocation : Nat) (source : Evaluation.InputObservation Nat Nat Nat)
      (events : List Delivery)
  /-- Lose contact and resume with the durable state unchanged. -/
  | cut
  /-- Observe a policy change at the authority. -/
  | refresh (policy : Policy)
  /-- Request first assignment under the current policy. -/
  | attempt (candidate : Candidate)

/-- Journal inclusion specifies an authenticated page independently of
the wire format. -/
public noncomputable def accepted (p : Producer) : Contact → List Delivery := by
  classical
  exact fun
    | .page inv src xs =>
      if inv = p.invocation ∧ src = p.source ∧ xs ⊆ p.journal then xs else []
    | _ => []

public abbrev Checkpoint (R : Type) := Inbox × Scope R

variable {R : Type}

/-- Use only the current inbox for the followed invocation, even if a
previous controller left a different report map in the context. -/
public noncomputable def current (p : Producer) (s : Checkpoint R) : Scope R :=
  let shared := s.2
  let context := shared.reservation.context
  { shared with reservation.context.reports :=
      Function.update context.reports p.invocation (s.1.project p.source) }

private def refresh (shared : Scope R) (policy : Policy) : Scope R :=
  { shared with reservation.context := { shared.reservation.context with
      allowed := policy.allowed
      compatible := policy.compatible
      usable := policy.usable } }

variable [Fintype R]

/-- A first dispatch is visible only at the transaction that allocates
its assignment. A retried operation is not another first dispatch. -/
public noncomputable def step (p : Producer) (s : Checkpoint R) (contact : Contact) :
    Option Candidate × Checkpoint R :=
  match contact with
  | .refresh policy => (none, s.1, refresh s.2 policy)
  | .attempt c =>
    let now := current p s
    if c.work.invocation = p.invocation ∧ enabled now c = true then
      (some c, s.1, (submit now c).2)
    else (none, s)
  | _ => (none, s.1.run (accepted p contact), s.2)

/-- Resume from the last checkpoint, including the shared ledger. -/
public noncomputable def run (p : Producer) (s : Checkpoint R) (xs : List Contact) :
    Checkpoint R :=
  xs.foldl (fun state contact => (step p state contact).2) s

public theorem resume (p : Producer) (s : Checkpoint R) (xs ys : List Contact) :
    run p s (xs ++ .cut :: ys) = run p (run p s xs) ys := by
  simp [run, step, accepted, State.run]

public theorem receive (p : Producer) (s : Checkpoint R) (xs : List Contact) :
    (run p s xs).1 = s.1.run (xs.flatMap (accepted p)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x _ ih =>
    change (run p (step p s x).2 _).1 = _
    rw [ih, List.flatMap_cons, State.run, State.run, List.foldl_append]
    cases x with | attempt _ => simp [step, accepted]; split <;> rfl | _ => rfl

private theorem valid (p : Producer) (xs : List Contact) : xs.flatMap (accepted p) ⊆ p.journal := by
  intro _ he; obtain ⟨x, _, m⟩ := List.mem_flatMap.mp he
  cases x <;> simp [accepted] at m; exact m.1.2.2 m.2

private theorem witnessed (p : Producer) (xs : List Contact) :
    ∃ w, Witnesses w (xs.flatMap (accepted p)) :=
  let ⟨w, ok⟩ := p.consistent; ⟨w, ok.subset (valid p xs)⟩

/-- A suffix refines offers and seals from the actual checkpoint. -/
public theorem suffix (p : Producer) (s : Checkpoint R) (xs : List Contact) :
    (run p s xs).1.project p.source =
      (s.1.trace (xs.flatMap (accepted p))).foldl Action.apply (s.1.project p.source) := by
  rw [receive, State.run_refines]

/-- Replaying from the beginning permits different page boundaries,
reordering and repetitions. Intermediate decisions can still differ. -/
public theorem replay (p : Producer) (a b : Scope R) (xs ys : List Contact)
    (same : ∀ e, e ∈ xs.flatMap (accepted p) ↔ e ∈ ys.flatMap (accepted p)) :
    (run p (.initial, a) xs).1.project p.source =
      (run p (.initial, b) ys).1.project p.source := by
  obtain ⟨_, ok⟩ := witnessed p xs
  rw [receive, receive]
  exact project_eq_of_same_events ok same p.source

/-- The terminal observation carries the original certificate, and the
receiver needs every ordinal before using that certificate. -/
public theorem terminal (p : Producer) (a : Scope R) (xs : List Contact)
    (m : ReportStream.EndMarker (List String) Bool) :
    (run p (.initial, a) xs).1.ready = some m ↔
      p.certifies p.invocation p.source m ∧ .ended m ∈ xs.flatMap (accepted p) ∧
      ∀ i < m.reportCount, ∃ n answer, .report i n answer ∈ xs.flatMap (accepted p) := by
  obtain ⟨_, ok⟩ := witnessed p xs
  rw [receive]
  exact (ready_iff_all_positions ok m).trans ⟨fun h => ⟨p.verified m (valid p xs h.1), h⟩, And.right⟩

/-- Neither finish nor receipt of other jobs is a precondition. -/
public theorem dispatch_iff (p : Producer) (s : Checkpoint R) (c : Candidate) :
    (step p s (.attempt c)).1 = some c ↔
      c.work.invocation = p.invocation ∧ Ready (current p s) c := by
  rw [← enabled_iff]; simp only [step]; split <;> simp_all

/-- A first dispatch cites an actual delivered ordinal, the original
input observation and a selected output. The post-state installs both
the dispatch record and its charge in the shared authority. -/
public theorem dispatch (p : Producer) (a : Scope R) (xs : List Contact)
    (x : Contact) (c : Candidate)
    (sent : (step p (run p (.initial, a) xs) x).1 = some c) :
    let s := run p (.initial, a) xs
    let next := (step p s x).2.2
    x = .attempt c ∧
      c.work.invocation = p.invocation ∧
      c.work.source = (p.source.id, p.source.effectiveInputs, p.source.provenance) ∧
      (∃ i, .report i c.work.name (.ok c.work.job) ∈ xs.flatMap (accepted p)) ∧
      (∃ path, (c.work.output, path) ∈ c.work.job.outputs) ∧
      Ready (current p s) c ∧
      GrantAuthorization.Live (current p s).reservation.context c.call 0 next ∧
      next.reservation.held = insert (c.key, 0) s.2.reservation.held ∧
      Capacity.withinCapacity next.reservation.context.limit next.reservation.context.charge
        next.reservation.held := by
  intro s next; cases x with
  | cut | page | refresh => cases sent
  | attempt proposal =>
    change (step p s (.attempt proposal)).1 = some c at sent
    simp only [step] at sent; split at sent <;> cases sent; rename_i ok
    have ready := (enabled_iff ..).mp ok.2
    have present := ready.2.2.2.2.2.2.1; simp only [current, ok.1, Function.update_self] at present
    obtain ⟨_, paths⟩ := (Work.present_iff ..).mp present
    obtain ⟨source, report, _⟩ := decide_eq_true_eq.mp present
    rw [State.project, ReportStream.Reports.project_report] at report
    obtain ⟨i, position⟩ := (ReportStream.Reports.report_eq_some_iff ..).mp report
    have retained : Retains s.1 (.report i c.work.name (.ok c.work.job)) := position
    unfold s at retained; rw [receive] at retained
    obtain ⟨_, witness⟩ := witnessed p xs; have grant := admit ready
    have same : next = (submit (current p s) c).2 := by simp [next, step, ok]
    rw [same, State.project_eq] at *
    exact ⟨rfl, ok.1, source.symm, ⟨i, (retains_iff_mem witness _).mp retained⟩, paths, ready, grant.2.1, grant.2.2.1, grant.2.2.2.1⟩

/-- A prepared candidate does not carry the old worker directory into
the next decision. Even a matching prior discovery cannot reinstate it. -/
public theorem revoked (p : Producer) (s : Checkpoint R) (policy : Policy) (c : Candidate)
    (removed : policy.allowed c.key c.worker c.work = false) :
    let next := (step p s (.refresh policy)).2
    step p next (.attempt c) = (none, next) := by
  intro next
  have denied : enabled (current p next) c = false := Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (removed.symm.trans ((enabled_iff ..).mp h).2.2.2.1)
  simp [step, denied]

private theorem held (p : Producer) (s : Checkpoint R) (xs : List Contact) :
    s.2.reservation.held ⊆ (run p s xs).2.reservation.held := by
  induction xs generalizing s with
  | nil => exact fun _ h => h
  | cons x _ ih =>
    refine Finset.Subset.trans ?_ (ih (step p s x).2)
    cases x <;> simp only [step] <;> try exact Finset.Subset.rfl
    split
    · rename_i ok; rw [(admit ((enabled_iff ..).mp ok.2)).2.2.1]; exact Finset.subset_insert ..
    · exact Finset.Subset.rfl

/-- Across any intervening discovery contacts, including policy changes,
cuts and other controllers' transactions, the same generation cannot
obtain another first assignment. There are no releases in this session. -/
public theorem no_second_dispatch (p : Producer) (a : Scope R) (xs ys : List Contact)
    (x : Contact) (c rival : Candidate)
    (sent : (step p (run p (.initial, a) xs) x).1 = some c) (same : rival.key = c.key) :
    let next := run p (.initial, a) (xs ++ x :: ys)
    (step p next (.attempt rival)).1 ≠ some rival := by
  intro next again
  obtain ⟨_, _, _, _, _, _, _, charged, _⟩ := dispatch p a xs x c sent
  apply ((dispatch_iff ..).mp again).2.2.2.1
  change (rival.key, 0) ∈ next.2.reservation.held; unfold next; rw [run, List.foldl_append, List.foldl_cons]
  exact held p _ ys (by
    change (rival.key, 0) ∈ (step p (run p (.initial, a) xs) x).2.2.reservation.held
    rw [charged, same]; exact Finset.mem_insert_self ..)

namespace Example

public def candidate : Candidate :=
  ⟨⟨1, 0⟩, 7, 1, ⟨4, (1, 2, 3), ["a"], ⟨"drv", [("dev", none)]⟩, "dev"⟩⟩

public def row : Delivery := .report 1 ["a"] (.ok candidate.work.job)

private theorem row_at_one :
    (State.initial.deliver row).reports.positions[1]? = some (["a"], .ok candidate.work.job) :=
  ReportStream.Reports.receive_fresh _ _ _ _ _ rfl
    (by simp [State.initial, ReportStream.Reports.empty]) (by simp [State.initial, ReportStream.Reports.empty])

public def producer : Producer where
  invocation := 4
  source := ⟨1, 2, 3⟩
  journal := [row]
  consistent := ⟨State.initial.deliver row, fun _ mem => by cases List.mem_singleton.mp mem; exact row_at_one, by simp [row]⟩
  certifies := fun _ _ _ => False
  verified := by simp [row]

public def authority : Scope Unit :=
  ⟨⟨∅, ⟨fun _ => .initial producer.source, fun _ _ _ => true, fun _ _ => true,
    fun _ _ => true, fun _ => 1, fun _ _ => 1⟩⟩, GrantRecovery.State.empty.reserve candidate.key⟩

/-- Reusing the source with the wrong invocation cannot authorize a job.
A matching page can dispatch after a cut, before position zero or a seal. -/
public theorem early_dispatch :
    let start : Checkpoint Unit := (.initial, authority)
    let wrong := run producer start [.page 5 producer.source [row]]
    let right := run producer wrong [.page 4 producer.source [row], .cut]
    (step producer wrong (.attempt candidate)).1 = none ∧ right.1.ready = none ∧
      (step producer right (.attempt candidate)).1 = some candidate := by
  intro start wrong right
  have skipped : wrong = start := by simp [wrong, run, step, accepted, producer, State.run]
  have delivered : right = (State.initial.deliver row, authority) := by
    simp [right, skipped, start, run, step, accepted, producer, State.run]
  rw [skipped, delivered, dispatch_iff]
  have absent : enabled (current producer start) candidate = false := by
    simp only [current, start, initial_project]; decide +revert
  have present : candidate.work.present ((State.initial.deliver row).project producer.source) = true := by
    rw [Work.present, decide_eq_true_eq]
    exact ⟨rfl, by rw [State.project, ReportStream.Reports.project_report]; exact (ReportStream.Reports.report_eq_some_iff ..).mpr ⟨1, row_at_one⟩, by decide⟩
  exact ⟨by simp [step, absent], rfl, rfl, rfl, by decide, Finset.notMem_empty _, rfl, rfl, rfl, present,
    by unfold Capacity.withinCapacity; decide⟩

end Example

end Discovery

/-!
# Recovering an initial grant after contention

A planning turn prepares the exact call. A full pool at a later submission
does not consume the operation. The first contact that clears reservation
checks must still find the expected generation. Only the retained receipt
and caller state need survive the intervening actions before recovery.
-/

section Recovery

open SchedulerProgress

/-- Caller state and authority for one shared-scope operation. -/
public abbrev Focus (R : Type) := SchedulerProgress.State Attempt (Context R) Nat Nat Work Work
local notation "cycleAt" => cycle Context.limit Context.charge authorize eligible

/-- A serviced contact meets the reservation policy and fits the counted
load at that instant. The assignment comparison is a separate check. -/
@[expose] public def Opportunity (s : Scope R) (c : Candidate) (contact : Contact) : Prop :=
  contact ≠ .unavailable ∧
  (s.reservation.reserve Context.limit Context.charge authorize eligible
    (ReservedGrant.State.reservationProposal c.key c.call.request)).1 = true

/-- Finite restriction of the focused protocol. Each step includes intervening
work, which may change everything except the watched record and caller.
An observed reply here includes local settlement of a matching receipt. -/
@[expose] public def Reconciles (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (c : Candidate) (start last : Nat) : Prop :=
  ∀ t, start ≤ t → t ≤ last →
    let after := cycleAt (states t) (contacts t)
    (states (t + 1)).record c.call = after.record c.call ∧
      (states (t + 1)).caller = after.caller

variable {states : ωSequence (Focus R)} {contacts : ωSequence Contact} {c : Candidate}
  {start last : Nat}

private theorem wait_until {t : Nat} (steps : Reconciles states contacts c start last)
    (pending : (states start).caller = .pending c.call)
    (fresh : (states start).record c.call = none)
    (lower : start ≤ t) (upper : t ≤ last)
    (miss : ∀ u, start ≤ u → u < t → ¬Opportunity (states u).authority c (contacts u)) :
    (states t).caller = .pending c.call ∧ (states t).record c.call = none := by
  induction t, lower using Nat.le_induction with
  | base => exact ⟨pending, fresh⟩
  | succ t le ih =>
    obtain ⟨waiting, absent⟩ := ih (by omega) (fun u lo hi => miss u lo (by omega))
    obtain ⟨record, caller⟩ := steps t le (by omega); rw [caller, record]
    by_cases reached : contacts t = .unavailable
    · rw [reached]; exact ⟨waiting, absent⟩
    have refused := (states t).authority.reservation_refusal_unchanged Context.limit Context.charge authorize eligible
      c.key c.operation c.call.request absent (Bool.eq_false_iff.mpr fun fits => miss t le (by omega) ⟨reached, fits⟩)
    simp only [Candidate.call] at refused
    cases kind : contacts t <;> try contradiction
    all_goals simp [cycle, waiting, GrantProposal.State.retry, refused, GrantProposal.State.advance, State.record, Candidate.call] at absent ⊢; exact absent

private theorem commit {t : Nat} (steps : Reconciles states contacts c start last)
    (lower : start ≤ t) (upper : t ≤ last) (reached : contacts t ≠ .unavailable)
    (waiting : (states t).caller = .pending c.call)
    (admitted : Admitted (states t).authority c) :
    Accepted (states (t + 1)) c.call 0 ∧
    ((states (t + 1)).caller = .settled c.call (.granted 0) ↔ contacts t = .observed) := by
  obtain ⟨record, caller⟩ := steps t lower upper
  have r1 := admitted.1; have r2 := admitted.2.1.1; unfold submit at r1 r2
  cases kind : contacts t <;> try contradiction
  all_goals simp_all [Accepted, cycle, GrantProposal.State.retry, State.record, GrantProposal.State.advance, Candidate.call]

private theorem recover {t : Nat} (steps : Reconciles states contacts c start last)
    (lower : start ≤ t) (upper : t ≤ last)
    (accepted : Accepted (states (t + 1)) c.call 0)
    (initial : (states (t + 1)).caller = .settled c.call (.granted 0) ↔ contacts t = .observed) :
    Accepted (states (last + 1)) c.call 0 ∧
      ((states (last + 1)).caller = .settled c.call (.granted 0) ↔
        ∃ u, t ≤ u ∧ u ≤ last ∧ contacts u = .observed) := by
  induction last, upper using Nat.le_induction with
  | base => exact ⟨accepted, initial.trans ⟨fun seen => ⟨t, le_rfl, le_rfl, seen⟩, fun ⟨u, lo, hi, seen⟩ => by rwa [le_antisymm lo hi]⟩⟩
  | succ k le ih =>
    obtain ⟨active, known⟩ := ih (fun u lo hi => steps u lo (by omega))
    obtain ⟨record, caller⟩ := steps (k + 1) (by omega) le_rfl
    have acc : Accepted (states (k + 2)) c.call 0 := by
      have after := cycle_preserves_acceptance Context.limit Context.charge authorize eligible
        (states (k + 1)) c.call 0 (contacts (k + 1)) active
      unfold Accepted at after ⊢; rwa [record, caller]
    refine ⟨acc, ?_⟩; rw [caller]
    by_cases heard : contacts (k + 1) = .observed
    · rw [heard]; exact iff_of_true (observed_cycle_settles Context.limit Context.charge authorize eligible _ _ _ active) ⟨k + 1, by omega, le_rfl, heard⟩
    have unchanged : (cycleAt (states (k + 1)) (contacts (k + 1))).caller = (states (k + 1)).caller := by
      cases op : contacts (k + 1) with | observed => contradiction | unavailable => rfl | lost =>
        rcases active.2 with pending | pending <;> simp [cycle, pending, GrantProposal.State.retry, GrantProposal.State.advance]
    rw [unchanged, known]
    exact ⟨fun ⟨u, lo, hi, seen⟩ => ⟨u, lo, by omega, seen⟩,
      fun ⟨u, lo, hi, seen⟩ => ⟨u, lo, by have : u ≠ k + 1 := fun eq => heard (eq ▸ seen); omega, seen⟩⟩

/-- Finite contention and transport assumptions after preparation.
A single serviced opportunity suffices. A competing mutation of the expected
assignment matters only when the fresh operation reaches comparison. -/
public structure Window (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (c : Candidate) (start last : Nat) : Prop where
  /-- The chosen operation is initially unused. -/
  fresh : (states start).record c.call = none
  /-- Reconcile the original submission through this finite prefix. -/
  steps : Reconciles states contacts c start last
  /-- Contact and feasibility must coincide at least once. -/
  service : ∃ t, start ≤ t ∧ t ≤ last ∧ Opportunity (states t).authority c (contacts t)
  /-- No competing assignment consumes the initial comparison. -/
  current : ∀ t, start ≤ t → t ≤ last → Opportunity (states t).authority c (contacts t) →
    (states t).record c.call = none → (states t).authority.completion.authority c.key = .pending none

/-- The first serviced reservation opportunity installs the initial grant.
The caller records that exact assignment by the end iff it observes a contact
from that point onward. Earlier observed refusals cannot supply evidence. -/
public theorem Window.outcome (w : Window states contacts c start last)
    (pending : (states start).caller = .pending c.call) :
    ∃ t, start ≤ t ∧ t ≤ last ∧ Opportunity (states t).authority c (contacts t) ∧
      (∀ u, start ≤ u → u < t → ¬Opportunity (states u).authority c (contacts u)) ∧
      Admitted (states t).authority c ∧ Accepted (states (last + 1)) c.call 0 ∧
      ((states (last + 1)).caller = .settled c.call (.granted 0) ↔
        ∃ u, t ≤ u ∧ u ≤ last ∧ contacts u = .observed) := by
  classical
  let t := Nat.find w.service
  obtain ⟨lo, hi, contact⟩ := Nat.find_spec w.service
  have first : ∀ u, start ≤ u → u < t → ¬Opportunity (states u).authority c (contacts u) :=
    fun u lower earlier found => Nat.find_min w.service earlier ⟨lower, by omega, found⟩
  obtain ⟨waiting, absent⟩ := wait_until w.steps pending w.fresh lo hi first
  have installed := admit ((enabled_iff ..).mp (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Option.isNone_iff_eq_none.mpr absent, decide_eq_true (w.current t lo hi contact absent)⟩, contact.2⟩))
  obtain ⟨accepted, initial⟩ := commit w.steps lo hi contact.1 waiting installed
  exact ⟨t, lo, hi, contact, first, installed, recover w.steps lo hi accepted initial⟩

/-- Within one rotation the planning visit need only be ready at the turn.
A finite retry window with a final observed contact then suffices, including
direct delivery. Neither the roster nor spare capacity needs to stay fixed
while awaiting the serviced opportunity.
The recovered grant is historical and may no longer be dispatchable. -/
public theorem rotating_recovery {run : ωSequence (Frame R n)} (i : Fin (n + 1))
    (same : ∀ t, (states t).authority = (run t).scope)
    (prepare : PrefixService.PreparesBy PrefixService.eager (watch run i)
      (fun t => (states t).caller) c.call)
    (idle : (states start).caller = .unprepared)
    (onTurn : ∀ t, start ≤ t → t < start + (n + 1) → visit rotating run t = some i →
      (run t).roster i = c ∧ Ready (run t).scope c)
    (retry : ∀ t, start ≤ t → t < start + (n + 1) → (states t).caller = .unprepared →
      propose rotating run t = some c →
      (states (t + 1)).caller = .pending c.call →
        Window states contacts c (t + 1) last)
    (observed : contacts last = .observed) :
    ∃ t, start ≤ t ∧ t < start + (n + 1) ∧ propose rotating run t = some c ∧
      (states (t + 1)).caller = .pending c.call ∧
      ∃ u, t < u ∧ u ≤ last ∧ contacts u ≠ .unavailable ∧ Admitted (run u).scope c ∧
        (states (last + 1)).caller = .settled c.call (.granted 0) ∧
        (run (last + 1)).scope.completion.records (c.key, c.operation) =
          some ⟨c.call.request, .granted 0⟩ := by
  obtain ⟨t, lo, hi, seen, first⟩ := first_turn run start i
  have before : ∀ u, start ≤ u → u ≤ t → (states u).caller = .unprepared := fun u lower upper => by
    induction u, lower using Nat.le_induction with
    | base => exact idle
    | succ u le ih =>
      have off : (watch run i u).visited = false := decide_eq_false (first u le (by omega))
      simpa [off] using prepare u (ih (by omega))
  obtain ⟨fixed, ready⟩ := onTurn t lo hi seen
  have en : (watch run i t).enabled = true := by
    change enabled (run t).scope ((run t).roster i) = true; rw [fixed, enabled_iff]; exact ready
  have hit : (watch run i t).visited = true := decide_eq_true seen
  have prop : propose rotating run t = some c := by
    change visit rotating run t = some i at seen; simp [propose, seen, Frame.observe, fixed, (enabled_iff ..).mpr ready]
  have pending : (states (t + 1)).caller = .pending c.call := by
    simpa [en, hit, PrefixService.eager_prompt _ _ en hit, GrantProposal.State.advance] using prepare t (before t lo le_rfl)
  obtain ⟨u, later, bound, contact, _, installed, accepted, heard⟩ := (retry t lo hi (before t lo le_rfl) prop pending).outcome pending
  exact ⟨t, lo, hi, prop, pending, u, later, bound, contact.1, by rwa [← same],
    heard.mpr ⟨last, bound, le_rfl, observed⟩, by rw [← same]; exact accepted.1⟩

/-- The caller observes a refusal while a competitor holds the only slot.
The next contact gets the grant but loses the reply. A response somewhere
in the window is insufficient, even with exact reconciliation. -/
public theorem observed_too_early :
    ∃ (trace : ωSequence (Focus Unit)) (events : ωSequence Contact) (candidate : Candidate),
      Window trace events candidate 0 1 ∧
      (trace 0).caller = .pending candidate.call ∧ events 0 = .observed ∧
      (submit (trace 0).authority candidate).1 = .reservationRefused ∧
      events 1 = .lost ∧ Accepted (trace 2) candidate.call 0 ∧
      (trace 2).caller = .pending candidate.call := by
  let job : Job := ⟨"drv", [("out", none)]⟩
  let seed : Reports := .initial ⟨1, 2, 3⟩
  let reports := (seed.offer ["a"] (.ok job)).2
  let candidate : Candidate := ⟨⟨1, 0⟩, 7, 1, ⟨4, (1, 2, 3), ["a"], job, "out"⟩⟩
  let context : Context Unit := ⟨fun _ => reports, fun _ _ _ => true,
    fun _ _ => true, fun _ _ => true, fun _ => 1, fun _ _ => 1⟩
  let free : Focus Unit := ⟨⟨⟨∅, context⟩, Completion.GrantRecovery.State.empty.reserve candidate.key⟩,
    .pending candidate.call⟩
  let rival : Attempt := (⟨0, 0⟩, 0)
  let busy := { free with authority.reservation.held := {rival} }
  let events : ωSequence Contact := ⟨fun | 0 => .observed | _ => .lost⟩
  let trace : ωSequence (Focus Unit) := ⟨fun | 0 => busy | 1 => free | _ => cycleAt free .lost⟩
  have w : Window trace events candidate 0 1 :=
    ⟨rfl, fun t _ _ => by rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> exact ⟨rfl, rfl⟩,
      ⟨1, by decide, le_rfl, by decide +revert, by decide +revert⟩,
      fun t _ _ _ _ => by rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> rfl⟩
  obtain ⟨_, _, _, _, _, _, result, _⟩ := w.outcome rfl
  exact ⟨trace, events, candidate, w, rfl, rfl, rfl, rfl, result, rfl⟩

end Recovery

end Hydra.CausalAdmission
