module

public import HydraAuthorityLaws.Execution.PrefixService
public import HydraAuthorityLaws.Execution.GrantAuthorization
public import HydraEvaluationLaws.MembershipHistory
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
  unfold present
  rw [decide_eq_true_eq]
  simp only [Evaluation.Prefix.result, Evaluation.Prefix.discovery, List.mem_map]
  constructor
  · rintro ⟨eq, report, ⟨name, path⟩, member, rfl⟩
    exact ⟨⟨by rw [← eq], report⟩, path, member⟩
  · rintro ⟨⟨source, report⟩, path, member⟩
    exact ⟨by simp [← source], report, (w.output, path), member, rfl⟩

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
  unfold decideJob at answered
  split at answered
  · rename_i permit
    cases answered
    refine ⟨permit.1, permit.2, ?_, rfl, ?_⟩
    all_goals
      have current := permit.2
      unfold GrantRecovery.State.pendingDispatch at current
      split at current
      · rename_i assignment op record assigned granted
        split at current
        · rename_i matching
          have worker := congrArg GrantRecovery.Dispatch.claimant (Option.some.inj current)
          have zero := congrArg GrantRecovery.Dispatch.assignment (Option.some.inj current)
          simp only at worker zero
          subst assignment
          simp [GrantRecovery.State.resolve, assigned, granted, matching, worker,
            Authorized.State.resolve]
        · cases current
      · cases current
  · cases answered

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
  have live : GrantAuthorization.Live s.reservation.context c.call 0 (submit s c).2 :=
    GrantAuthorization.live_through_history Context.limit Context.charge authorize eligible s
      c.call 0 [] ready.1 granted (by simp)
  have installed := (s.fresh_grant_installs Context.limit Context.charge authorize eligible
    c.key c.operation c.call.request 0 ready.1 granted).1
  refine ⟨granted, live, ?_, ?_, ?_⟩
  · unfold submit
    rw [installed]
    simp [Candidate.call]
  · unfold submit
    rw [installed]
    exact ok.2.2.2.2.2
  · unfold GrantAuthorization.start
    exact ite_eq_left ⟨ready.1, granted, by simp [Candidate.call], by simp⟩

/-- An accepted positive report and an output listed in it suffice for
selection at the original source, without a finish observation. -/
public theorem present_after_insert (w : Work) (p : Reports)
    (source : (p.source.id, p.source.effectiveInputs, p.source.provenance) = w.source)
    (inserted : (p.offer w.name (.ok w.job)).1 = .inserted)
    (selected : ∃ path, (w.output, path) ∈ w.job.outputs) :
    w.present (p.offer w.name (.ok w.job)).2 = true := by
  rw [Work.present_iff, Evaluation.Result.membership_iff_lookup]
  refine ⟨⟨?_, p.offer_lookup_of_inserted _ _ inserted⟩, selected⟩
  rw [p.offer_preserves_result_source, ← source]
  rfl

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
  exact ⟨by simp [Evaluation.Prefix.offer, Evaluation.Phase.offerDisposition, opened,
      report, Ne.symm different], positive, by simp [Evaluation.Prefix.finish,
        Evaluation.Phase.finish, opened]⟩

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
  unfold propose
  rw [equal, same tick le_rfl]

/-- Every preparation made this way is enabled in that frame. An atomic
submission then installs exactly that work, regardless of strategy. -/
public theorem proposed_safe {policy : Strategy n} {run : ωSequence (Frame R n)} {tick : Nat}
    {c : Candidate} (proposed : propose policy run tick = some c) :
    (∃ i, visit policy run tick = some i ∧ (run tick).roster i = c) ∧
    Ready (run tick).scope c ∧ Admitted (run tick).scope c := by
  unfold propose at proposed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Frame.observe] at proposed
  obtain ⟨i, chosen, picked⟩ := proposed
  by_cases accepted : enabled (run tick).scope ((run tick).roster i) = true
  · simp only [accepted, ite_true, Option.some.injEq] at picked
    subst c
    have ready := (enabled_iff ..).mp accepted
    exact ⟨⟨i, chosen, rfl⟩, ready, admit ready⟩
  · simp [accepted] at picked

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
  have repr : start % (n + 1) + base = start := by
    unfold base
    rw [Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have bound := Nat.mod_lt start (show 0 < n + 1 by omega)
  by_cases before : start % (n + 1) ≤ i.val
  · refine ⟨i.val + base, by omega, by omega, congrArg some (Fin.ext ?_)⟩
    change (i.val + base) % (n + 1) = i.val
    simp [base, Nat.mod_eq_of_lt i.isLt]
  · refine ⟨i.val + base + (n + 1), by omega, by omega, congrArg some (Fin.ext ?_)⟩
    change (i.val + base + (n + 1)) % (n + 1) = i.val
    simp [base, Nat.mod_eq_of_lt i.isLt]

/-- The one-candidate projection, including its actual readiness, whether
it is visited, and the phase of the cited discovery. -/
@[expose] public def watch (run : ωSequence (Frame R n)) (i : Fin (n + 1)) :
    ωSequence PrefixService.Observation :=
  ⟨fun t => ⟨((run t).observe i).enabled, decide (visit rotating run t = some i),
    ((run t).observe i).finished⟩⟩

/-- Every position receives the recurring visits required by prefix service. -/
public theorem recurring (run : ωSequence (Frame R n)) (i : Fin (n + 1)) :
    ∃ᶠ t in Filter.atTop, (watch run i t).visited = true := by
  apply Filter.frequently_atTop.mpr
  intro start
  obtain ⟨t, later, _, seen⟩ := turn run start i
  exact ⟨t, later, decide_eq_true seen⟩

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
  have existsTurn := turn run start i
  let t := Nat.find existsTurn
  obtain ⟨lower, upper, visitAt⟩ := Nat.find_spec existsTurn
  have first : ∀ u, start ≤ u → u < t → visit rotating run u ≠ some i := by
    intro u early before seen
    exact Nat.find_min existsTurn before ⟨early, lt_trans before upper, seen⟩
  obtain ⟨same, checks⟩ := waiting t lower upper first
  have proposal : propose rotating run t = some c := by
    change visit rotating run t = some i at visitAt
    simp [propose, visitAt, Frame.observe, same, (enabled_iff ..).mpr checks]
  have admitted := admit checks
  exact ⟨t, lower, upper, visitAt, proposal, admitted, by rw [served t c proposal]; exact admitted.2.1⟩

/-- A seal-only update, including a failure or empty coverage certificate,
leaves every position's executable readiness unchanged. -/
public theorem finish_independent (s : Scope R) (inv : Nat) (verdict : Bool)
    (certificate : Option (Set (List String))) (c : Candidate) :
    let reports := s.reservation.context.reports
    let changed := Function.update reports inv ((reports inv).finish verdict certificate)
    let later := { s with reservation.context.reports := changed }
    enabled later c = enabled s c := by
  intro reports changed later
  rw [Bool.eq_iff_iff, enabled_iff, enabled_iff]
  by_cases same : c.work.invocation = inv
  · subst inv
    simp [Ready, later, changed, reports]
    intros; rfl
  · simp [Ready, later, changed, reports, Function.update_of_ne same]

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
  have enabledAt (t : Nat) : (watch run i t).enabled = true ↔ Ready (run t).scope c := by
    change enabled (run t).scope ((run t).roster i) = true ↔ _
    rw [fixed, enabled_iff]
  have persists : ∀ t, (states t).caller = .unprepared → (watch run i t).enabled = true →
      (watch run i t).visited ≠ true → (watch run i (t + 1)).enabled = true := by
    intro t before on missed
    exact (enabledAt _).mpr (stable t before ((enabledAt _).mp on)
      (fun hit => missed (decide_eq_true hit)))
  obtain ⟨t, later, before, on, hit, pending⟩ :=
    PrefixService.eventually_pending PrefixService.eager_prompt prepare persists
      (recurring run i) start idle ((enabledAt _).mpr ready)
  have turnAt : visit rotating run t = some i := of_decide_eq_true hit
  have proposal : propose rotating run t = some c := by
    simp [propose, turnAt, Frame.observe, fixed, (enabled_iff ..).mpr ((enabledAt _).mp on)]
  obtain ⟨fresh, follows, service, response, lt, served, observed, holds⟩ := retry t before pending
  have initial : (states.drop (t + 1) 0).caller = .pending c.call := by
    rw [ωSequence.get_drop, Nat.add_zero]
    exact pending
  obtain ⟨a, u, _, _, settled, record⟩ :=
    SchedulerProgress.settles_within Context.limit Context.charge authorize eligible _ _ c.call
      follows 0 service response initial fresh (fun j _ upper => holds j (by omega))
      ⟨service, by omega, by omega, served⟩ ⟨response, by omega, by omega, observed⟩
  rw [ωSequence.get_drop] at settled record
  refine ⟨t, later, proposal, pending, a, t + 1 + u, ?_, settled, ?_⟩
  · by_contra! early
    obtain rfl : u = 0 := by omega
    rw [Nat.add_zero, pending] at settled
    contradiction
  · rw [← same]
    exact record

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

end Hydra.CausalAdmission
