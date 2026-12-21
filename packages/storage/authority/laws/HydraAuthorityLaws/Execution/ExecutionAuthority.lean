module

public import HydraAuthority.WorkerExecution
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraCompletionApi.AuthorizedCompletion
public import HydraCompletionApi.GrantRecovery
public import HydraCompletionApi.Reservation
import all HydraAuthority.WorkerExecution
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.Completion
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.Reservation

/-!
# Execution authority, settlement, retirement, and successful dispatch

An assignment in a request generation names one physical attempt, one
worker, and one allocation with fixed resource charges. A common history
covers every writer and execution boundary in the resource scope, settlement
requires confirmed quiescence before releasing holds, retirement separates
physical release from logical proposal, and successful dispatch reads stay
pinned to the winning grant receipt.
-/

namespace Hydra.ExecutionAuthority

open Completion WorkerExecution

/-- A fresh assignment distinguishes retries of the same work. -/
public abbrev Attempt := Key × Authorized.Assignment

/-- The binding is fixed for the history. Policy and availability are
evaluated against the observation at the operation that needs them. -/
public structure Policy (Context Principal Worker Work Resource : Type*) where
  /-- Original principal and requested operation for each generation. -/
  request : Key → Principal × Work
  /-- Worker bound to the exact attempt. -/
  worker : Attempt → Worker
  /-- Authorization for this operation by this principal. -/
  authorized : Context → Principal → Work → Prop
  /-- Worker eligibility for the operation. -/
  eligible : Context → Worker → Work → Prop
  /-- All inputs of the operation are usable by this worker. -/
  usable : Context → Worker → Work → Prop
  /-- Capacity of each resource at the current cut. -/
  limit : Context → Resource → ℕ
  /-- Reserved amounts for one immutable attempt. -/
  charge : Attempt → Resource → ℕ

/-- A coherent observation of the holders, assignments and worker phases. -/
public structure State (Context : Type*) where
  /-- Counted attempts and current policy observation. -/
  reservation : Reservation.State Attempt Context
  /-- Request generations with current assignments and decisions. -/
  authority : Authorized.State
  /-- Unallocated identities use the settled phase until first grant. -/
  phase : Attempt → Phase

variable {Context Principal Worker Work Resource : Type*}
    (p : Policy Context Principal Worker Work Resource)

/-- A reservation can precede input staging. Both authorization and worker
eligibility are checked on the same attempt as the capacity charge. -/
public def Admissible (s : State Context) (a : Attempt) : Prop :=
  s.reservation.admissible p.limit (fun _ => p.charge)
    (fun r q => p.authorized r.context (p.request q.claim.1).1 (p.request q.claim.1).2)
    (fun r q => p.eligible r.context (p.worker q.claim) (p.request q.claim.1).2)
    (⟨a, [a]⟩ : Reservation.Proposal Attempt Attempt)

/-- Check the exact binding and usable inputs again at the point of use.
Terminal assignments and superseded assignments cannot pass. -/
public def MayUse (s : State Context) (a : Attempt) : Prop :=
  let ctx := s.reservation.context
  let request := p.request a.1
  s.authority a.1 = .pending (some a.2) ∧ a ∈ s.reservation.held ∧
    p.authorized ctx request.1 request.2 ∧ p.eligible ctx (p.worker a) request.2 ∧
    p.usable ctx (p.worker a) request.2

/-- Changing permissions or limits does not release existing holds. -/
public def State.change (s : State Context) (context : Context) : State Context :=
  {s with reservation := {s.reservation with context}}

/-- Compare the expected assignment and reserve the new attempt. The
transition below admits this candidate state only on a successful grant. -/
public def State.install (s : State Context) (a : Attempt)
    (expected : Option Authorized.Assignment) : State Context :=
  ⟨{s.reservation with held := insert a s.reservation.held},
    (s.authority.assign a.1 expected).2, Function.update s.phase a .held⟩

/-- One worker event can remove its own hold only upon settlement. -/
public def State.advance (s : State Context) (a : Attempt) (event : Event Unit) : State Context :=
  let next := (s.phase a).advance event
  let held := if next = .settled then s.reservation.held.erase a else s.reservation.held
  {s with reservation := {s.reservation with held}, phase := Function.update s.phase a next}

/-- Issue and exercise check current authority. Revocation and settlement
remain available even after all permissions have been withdrawn. -/
public def Guard (s : State Context) (a : Attempt) : Event Unit → Prop
  | .begin => s.phase a = .held ∧ MayUse p s a
  | .start => s.phase a = .pending ∧ MayUse p s a
  | _ => True

/-- Successful state transitions in one shared scope. A recovery or
refused operation can stutter. The relation assumes atomic checks. -/
public inductive Step : State Context → State Context → Prop where
  /-- Open a logical generation without charging for an attempt. -/
  | reserve (s : State Context) (key : Key) :
      Step s {s with authority := s.authority.reserve key}
  /-- Install a fresh assignment with its reservation in one step. -/
  | grant (s : State Context) (a : Attempt) (expected : Option Authorized.Assignment)
      (assigned : (s.authority.assign a.1 expected).1 = some a.2)
      (accepted : Admissible p s a) : Step s (s.install a expected)
  /-- Apply the worker transition to one existing hold. -/
  | worker (s : State Context) (a : Attempt) (event : Event Unit)
      (held : a ∈ s.reservation.held) (allowed : Guard p s a event) :
      Step s (s.advance a event)
  /-- Propose a decision through the assignment guard, preserving holds. -/
  | resolve (s : State Context) (a : Attempt) (outcome : Completion.Outcome) :
      Step s {s with authority := (s.authority.resolve a.1 a.2 outcome).2}
  /-- Adopt new policy observations only when all existing holds fit. -/
  | change (s : State Context) (ctx : Context)
      (fits : Capacity.withinCapacity (p.limit ctx) p.charge s.reservation.held) :
      Step s (s.change ctx)

/-- Every held identity is counted once until its worker is settled. -/
public def Safe (s : State Context) : Prop :=
  Capacity.withinCapacity (p.limit s.reservation.context) p.charge s.reservation.held ∧
    ∀ a, a ∈ s.reservation.held ↔ (s.phase a).holds

private theorem fits_subset {limit : Resource → ℕ} {charge : Attempt → Resource → ℕ}
    {small large : Finset Attempt} (subset : small ⊆ large)
    (fits : Capacity.withinCapacity limit charge large) :
    Capacity.withinCapacity limit charge small := fun r =>
  le_trans (by unfold Capacity.load; rw [← Finset.sum_sdiff (f := fun a => charge a r) subset]; exact Nat.le_add_left _ _) (fits r)

/-- A newly installed assignment can share the scope with older work only
when both fit, including every older permission which has yet to settle. -/
public theorem Admissible.iff (s : State Context) (a : Attempt) :
    Admissible p s a ↔ a ∉ s.reservation.held ∧
      p.authorized s.reservation.context (p.request a.1).1 (p.request a.1).2 ∧
      p.eligible s.reservation.context (p.worker a) (p.request a.1).2 ∧
      Capacity.withinCapacity (p.limit s.reservation.context) p.charge
        (insert a s.reservation.held) := by
  simp [Admissible, Reservation.State.admissible]

/-- The exact accounting invariant survives a policy change, grant,
completion, settlement or any finite composition of these transitions. -/
public theorem safe_history {s t : State Context}
    (path : Relation.ReflTransGen (Step p) s t) (initial : Safe p s) : Safe p t := by
  induction path with
  | refl => exact initial
  | tail _ step ih =>
    obtain ⟨fits, holds⟩ := ih
    cases step with
    | reserve | resolve => exact ⟨fits, holds⟩
    | change _ within => exact ⟨within, holds⟩
    | grant a _ _ accepted =>
      exact ⟨((Admissible.iff p _ a).mp accepted).2.2.2, fun b => by by_cases same : b = a <;> simp [State.install, same, holds, Phase.holds]⟩
    | worker a _ _ _ =>
      refine ⟨fits_subset (by simp only [State.advance]; split <;> simp [Finset.erase_subset]) fits, fun b => ?_⟩
      by_cases same : b = a
      · subst b; simp only [State.advance, Function.update_self, Phase.holds]; split <;> simp_all
      · simp only [State.advance, Function.update_of_ne same]; split <;> simp [same, holds]

/-- Any finite inventory of distinct active and exercisable attempts in
the observed history fits the current vector of bounds. -/
public theorem outstanding_capacity {s t : State Context}
    (path : Relation.ReflTransGen (Step p) s t) (initial : Safe p s)
    (attempts : Finset Attempt) (live : ∀ a ∈ attempts, (t.phase a).outstanding) :
    Capacity.withinCapacity (p.limit t.reservation.context) p.charge attempts := by
  obtain ⟨fits, holds⟩ := safe_history p path initial
  exact fits_subset (fun a member => (holds a).mpr (Phase.outstanding_holds (live a member))) fits

/-- A first physical start requires a launch permission, a pending current
assignment and authorization, eligibility and inputs at this exact cut. -/
public theorem start_guarded {s t : State Context} (step : Step p s t) (a : Attempt)
    (before : s.phase a ≠ .active) (after : t.phase a = .active) :
    s.phase a = .pending ∧ MayUse p s a := by
  cases step with
  | reserve | resolve | change => exact (before after).elim
  | grant b _ _ _ => by_cases same : a = b <;> simp [State.install, same, before] at after
  | worker b event _ guard =>
    by_cases same : a = b
    · subst b; simp only [State.advance, Function.update_self] at after
      cases event <;> first | exact guard | cases h : s.phase a <;> simp_all [Phase.advance]
    · simp [State.advance, same, before] at after

/-- Only the quiescent phase can justify a reduction in the held set.
Replacing the current assignment, even after a lost reply, cannot do so. -/
public theorem release_requires_quiescence {s t : State Context}
    (step : Step p s t) (a : Attempt)
    (held : a ∈ s.reservation.held) (released : a ∉ t.reservation.held)
    (safe : Safe p s) : s.phase a = .quiescent := by
  cases step with
  | reserve | resolve | change => exact (released held).elim
  | grant => exact (released (Finset.mem_insert_of_mem held)).elim
  | worker b event _ _ =>
    simp only [State.advance] at released; split at released
    · have same : a = b := by simpa [held] using released
      subst b; have live := (safe.2 a).mp held
      cases event <;> cases h : s.phase a <;> simp_all [Phase.advance, Phase.holds, Phase.start]
    · exact (released held).elim

private def epoch (entry : Authorized.Entry) : ℕ := entry.assignment.elim 0 Nat.succ

private theorem step_epoch {s t : State Context} (step : Step p s t) (key : Key) :
    epoch (s.authority key) ≤ epoch (t.authority key) := by
  apply Authorized.State.assignmentCount_le_of_steps (before := s.authority) (after := t.authority) _ key
  cases step with | reserve k => exact .single (.reserve _ k) | grant a e _ _ => exact .single (.assign _ a.1 e) | worker | change => exact .refl | resolve a o => exact .single (.resolve _ a.1 a.2 o)

private theorem steps_epoch {s t : State Context} (path : Relation.ReflTransGen (Step p) s t) (key : Key) :
    epoch (s.authority key) ≤ epoch (t.authority key) := by
  induction path with | refl => exact le_rfl | tail _ step ih => exact ih.trans (step_epoch p step _)

/-- A successor assignment fences earlier permissions through every later
policy change and recovery without making the old charge disappear. -/
public theorem replacement_fence (s : State Context) (old : Attempt)
    (current : s.authority old.1 = .pending (some old.2))
    (held : old ∈ s.reservation.held)
    (accepted : Admissible p s (old.1, old.2 + 1)) :
    let replacement := (old.1, old.2 + 1)
    let next := s.install replacement (some old.2)
    Step p s next ∧ old ∈ next.reservation.held ∧ replacement ∈ next.reservation.held ∧
      ∀ later, Relation.ReflTransGen (Step p) next later → ¬ MayUse p later old := by
  intro replacement next
  obtain ⟨assigned, installed⟩ := s.authority.assign_successor old.1 old.2 current
  refine ⟨.grant s replacement (some old.2) assigned accepted, Finset.mem_insert_of_mem held, Finset.mem_insert_self _ _, fun later path permitted => ?_⟩
  have mono := steps_epoch p path old.1
  change next.authority old.1 = .pending (some (old.2 + 1)) at installed
  rw [installed, permitted.1] at mono; exact Nat.not_succ_le_self _ (Nat.le_of_succ_le_succ mono)

/-- After a successful first grant with usable inputs the worker can start.
A quiescence observation then permits settlement of that exact hold. -/
public theorem first_lifetime (s : State Context) (key : Key)
    (waiting : s.authority key = .pending none)
    (allowed : Admissible p s (key, 0))
    (ready : p.usable s.reservation.context (p.worker (key, 0)) (p.request key).2) :
    let a := (key, 0)
    let installed := s.install a none
    let issued := installed.advance a .begin
    let active := issued.advance a .start
    let stopped := active.advance a .confirmQuiescence
    let settled := stopped.advance a .settle
    Step p s installed ∧ Step p installed issued ∧ Step p issued active ∧
      active.phase a = .active ∧ Step p active stopped ∧ Step p stopped settled ∧
      settled.reservation.held = s.reservation.held := by
  intro a installed issued active stopped settled
  obtain ⟨fresh, authorized, eligible, _⟩ := (Admissible.iff p s a).mp allowed
  have granted : (s.authority.assign key none).1 = some 0 := by simp [Authorized.State.assign, waiting]
  have usable : MayUse p installed a :=
    ⟨by simp [installed, State.install, a, Authorized.State.assign, waiting], Finset.mem_insert_self _ _, authorized, eligible, ready⟩
  have h0 : installed.phase a = .held ∧ issued.phase a = .pending ∧ active.phase a = .active ∧ stopped.phase a = .quiescent := by
    simp [installed, issued, active, stopped, State.install, State.advance, Phase.advance, Phase.start]
  have hRes : issued.reservation = installed.reservation ∧ active.reservation = installed.reservation ∧
      stopped.reservation = installed.reservation := by
    simp [issued, active, stopped, State.advance, h0.1, Phase.advance, Phase.start]
  have permitted : MayUse p issued a := by unfold MayUse; rwa [hRes.1]
  refine ⟨.grant s a none granted allowed, .worker installed a .begin usable.2.1 ⟨h0.1, usable⟩,
    .worker issued a .start permitted.2.1 ⟨h0.2.1, permitted⟩, h0.2.2.1,
    .worker active a .confirmQuiescence (hRes.2.1 ▸ usable.2.1) trivial,
    .worker stopped a .settle (hRes.2.2 ▸ usable.2.1) trivial, ?_⟩
  simp only [settled, State.advance, hRes.2.2, h0.2.2.2, Phase.advance, ite_true]; exact Finset.erase_insert fresh

/-- A previously usable permission can become stale without any change to
the held set or to the worker's local phase. Neither the phase nor the
earlier authorization justifies starting in the changed context. -/
public theorem stale_permission :
    let key : Key := ⟨0, 0⟩
    let a : Attempt := (key, 0)
    let policy : Policy Bool Unit Unit Unit Unit :=
      ⟨fun _ => ((), ()), fun _ => (), fun allowed _ _ => allowed = true,
        fun _ _ _ => True, fun _ _ _ => True, fun _ _ => 1, fun _ _ => 1⟩
    let s : State Bool := ⟨⟨{a}, true⟩, Function.update Authorized.State.empty key (.pending (some 0)),
      Function.update (fun _ => .settled) a .pending⟩
    let next := s.change false
    Safe policy s ∧ Guard policy s a .start ∧ Step policy s next ∧
      (next.phase a).start.1 = .started ∧ a ∈ next.reservation.held ∧
      ¬ Guard policy next a .start := by
  intro key a policy s next
  have fits : Capacity.withinCapacity (policy.limit true) policy.charge s.reservation.held := fun _ => by simp [s, policy, Capacity.load]
  exact ⟨⟨fits, fun b => by by_cases same : b = a <;> simp [s, same, Phase.holds]⟩, by simp [Guard, MayUse, s, policy, a],
    .change s false fits, by simp [next, State.change, Guard, MayUse, s, policy, Phase.start]⟩

private theorem first_exit {α : Type*} (P : α → Prop) {s t : α} {xs : List α}
    (last : (s :: xs).getLast? = some t) (start : P s) (stop : ¬ P t) :
    ∃ pre u v post, s :: xs = pre ++ u :: v :: post ∧ P u ∧ ¬ P v ∧
      (v :: post).getLast? = some t := by
  induction xs generalizing s with
  | nil => exact (stop ((by simpa using last : s = t) ▸ start)).elim
  | cons x xs ih =>
    have rest : (x :: xs).getLast? = some t := by simpa using last
    by_cases next : P x
    · obtain ⟨pre, u, v, post, eq, hu, hv, final⟩ := ih rest next
      exact ⟨s :: pre, u, v, post, congrArg (s :: ·) eq, hu, hv, final⟩
    · exact ⟨[], s, x, xs, rfl, start, next, rest⟩

private theorem changes {s t : State Context} {a : Attempt}
    (step : Step p s t) (held : a ∈ s.reservation.held) (changed : t.phase a ≠ s.phase a) :
    ∃ e, t = s.advance a e ∧ (s.phase a).advance e ≠ s.phase a := by
  cases step with
  | reserve | change | resolve => exact (changed rfl).elim
  | grant b _ _ admitted =>
    exact (changed (by simp [State.install, show a ≠ b from fun eq => ((Admissible.iff p _ b).mp admitted).1 (eq ▸ held)])).elim
  | worker b e _ _ =>
    by_cases same : a = b
    · subst b; exact ⟨e, rfl, by simpa [State.advance] using changed⟩
    · exact (changed (by simp [State.advance, same])).elim

private theorem absent_step {s t : State Context} (step : Step p s t) (a : Attempt)
    (issued : a.2 < epoch (s.authority a.1)) (gone : a ∉ s.reservation.held) :
    a ∉ t.reservation.held := by
  cases step with
  | reserve | resolve | change => exact gone
  | worker => simp only [State.advance]; split <;> simp [gone]
  | grant b _ assign _ =>
    have ne : a ≠ b := by
      rintro rfl
      cases h : s.authority a.1 with
      | unknown | terminal => simp [Authorized.State.assign, h] at assign
      | pending _ => simp [Authorized.State.assign, h] at assign; split at assign <;> simp_all [epoch, Authorized.Entry.assignment]
    simpa [State.install, ne] using gone

private theorem settled_after {s t : State Context} (path : Relation.ReflTransGen (Step p) s t)
    (a : Attempt) (issued : a.2 < epoch (s.authority a.1)) (gone : a ∉ s.reservation.held) :
    a ∉ t.reservation.held := by
  induction path with
  | refl => exact gone
  | tail sub step ih => exact absent_step p step a (lt_of_lt_of_le issued (steps_epoch p sub _)) ih

/-- Every finite interleaving that loses a live attempt's hold contains
a confirmation for that attempt and a later settlement. The two cuts may
be adjacent. The intervening states belong to the original trace. -/
public theorem release_after_start {s t : State Context} {xs : List (State Context)}
    (steps : List.IsChain (Step p) (s :: xs)) (last : (s :: xs).getLast? = some t)
    (safe : Safe p s) (a : Attempt) (live : (s.phase a).live) (gone : a ∉ t.reservation.held) :
    ∃ pre u us mid v post,
      s :: xs = pre ++ u :: u.advance a .confirmQuiescence :: us ∧ (u.phase a).live ∧
      u.advance a .confirmQuiescence :: us = mid ++ v :: v.advance a .settle :: post ∧
      v.phase a = .quiescent := by
  have covered := List.IsChain.induction (Safe p) _ steps (fun _ _ step => safe_history p (.single step)) (fun _ => safe)
  have settled : t.phase a = .settled :=
    Classical.byContradiction fun ne => gone (((covered t (List.mem_of_getLast? last)).2 a).mpr ne)
  obtain ⟨pre, u, q, us, first, active, quiet, ending⟩ :=
    first_exit (fun z : State Context => (z.phase a).live) last live (by simp [settled, Phase.live])
  rw [first] at steps covered; obtain ⟨_, change, rest⟩ := List.isChain_append_cons_cons.mp steps
  have held := ((covered u (by simp)).2 a).mpr (Phase.outstanding_holds (.inl active))
  obtain ⟨e, rfl, _⟩ := changes p change held (fun same => quiet (same.symm ▸ active))
  have event : e = .confirmQuiescence := by cases old : u.phase a <;> cases e <;> simp [State.advance, old, Phase.live, Phase.advance, Phase.start] at active quiet ⊢
  subst e
  have ready : (u.advance a .confirmQuiescence).phase a = .quiescent := by cases old : u.phase a <;> simp [State.advance, old, Phase.live, Phase.advance] at active ⊢
  obtain ⟨mid, v, z, post, second, quiescent, changed, _⟩ := first_exit (fun w : State Context => w.phase a = .quiescent) ending ready (by simp [settled])
  rw [second] at rest covered
  have member := ((covered v (by simp)).2 a).mpr (by simp [Phase.holds, quiescent])
  obtain ⟨e, rfl, effect⟩ := changes p (List.isChain_append_cons_cons.mp rest).2.1 member (fun same => changed (same.trans quiescent))
  have event : e = .settle := by cases e <;> simp [quiescent, Phase.advance, Phase.start] at effect ⊢
  subst e; exact ⟨pre, u, us, mid, v, post, first, active, second, quiescent⟩

/-- Once issued and released, even a superseded attempt remains uncharged
through every later history under the same authority. -/
public theorem no_regrant {s t u : State Context} (a : Attempt)
    (issued : (s.authority a.1).assignment = some a.2)
    (before : Relation.ReflTransGen (Step p) s t) (gone : a ∉ t.reservation.held)
    (after : Relation.ReflTransGen (Step p) t u) : a ∉ u.reservation.held :=
  settled_after p after a (lt_of_lt_of_le (by simp [epoch, issued]) (steps_epoch p before _)) gone

/-- For a live attempt with a recorded assignment, its charge is absent at
the end exactly when this trace confirms and then settles that identity. -/
public theorem released_iff {s t : State Context} {xs : List (State Context)}
    (steps : List.IsChain (Step p) (s :: xs)) (last : (s :: xs).getLast? = some t)
    (safe : Safe p s) (a : Attempt) (live : (s.phase a).live)
    (issued : (s.authority a.1).assignment = some a.2) :
    a ∉ t.reservation.held ↔
    ∃ pre u us mid v post,
      s :: xs = pre ++ u :: u.advance a .confirmQuiescence :: us ∧ (u.phase a).live ∧
      u.advance a .confirmQuiescence :: us = mid ++ v :: v.advance a .settle :: post ∧
      v.phase a = .quiescent := by
  refine ⟨release_after_start p steps last safe a live, fun ⟨pre, u, us, mid, v, post, first, _, second, quiet⟩ => ?_⟩
  have reached := List.IsChain.induction (Relation.ReflTransGen (Step p) s) _ steps (fun _ _ step path => path.tail step) (fun _ => .refl)
  rw [first, second] at reached steps last
  have suffix := (List.isChain_cons_append_cons_cons.mp steps.right_of_append).2.2
  have final : t ∈ v.advance a .settle :: post := List.mem_of_getLast? (by simpa [List.getLast?_append, List.getLast?_cons] using last)
  have path := List.IsChain.induction (Relation.ReflTransGen (Step p) (v.advance a .settle)) _ suffix (fun _ _ step path => path.tail step) (fun _ => .refl)
  exact no_regrant p a issued (reached _ (by simp)) (by simp [State.advance, quiet, Phase.advance]) (path t final)

private def unitPolicy : Policy Unit Unit Unit Unit Unit :=
  ⟨fun _ => ((), ()), fun _ => (), fun _ _ _ => True, fun _ _ _ => True, fun _ _ _ => True, fun _ _ => 1, fun _ _ => 1⟩

private theorem unitSafe (auth : Authorized.State) (ph : Phase) (holds : ph.holds) :
    let a : Attempt := (⟨0, 0⟩, 0)
    Safe unitPolicy ⟨⟨{a}, ()⟩, auth, Function.update (fun _ => .settled) a ph⟩ :=
  ⟨fun _ => by simp [unitPolicy, Capacity.load], fun b => by by_cases h : b = (⟨0, 0⟩, 0) <;> simp [h, Phase.holds]; exact holds⟩

/-- Capacity accounting alone allows an inconsistent starting snapshot.
The worker is active but the authority has no record of the assignment.
After settlement the same identity can then start again. -/
public theorem missing_assignment :
    ∃ (policy : Policy Unit Unit Unit Unit Unit) (a : Attempt) (s t u : State Unit),
      Safe policy s ∧ s.phase a = .active ∧ s.authority a.1 = .pending none ∧
      Relation.ReflTransGen (Step policy) s t ∧ a ∉ t.reservation.held ∧
      Relation.ReflTransGen (Step policy) t u ∧ u.phase a = .active ∧
      a ∈ u.reservation.held := by
  let k : Key := ⟨0, 0⟩; let a : Attempt := (k, 0)
  let s : State Unit := ⟨⟨{a}, ()⟩, Function.update Authorized.State.empty k (.pending none), Function.update (fun _ => .settled) a .active⟩
  let t := (s.advance a .confirmQuiescence).advance a .settle
  have fresh : Admissible unitPolicy t a := by rw [Admissible.iff]; simp [t, s, State.advance, Phase.advance, unitPolicy]; exact fun _ => by simp [Capacity.load]
  obtain ⟨grant, issue, start, active, _⟩ := first_lifetime unitPolicy t k (by simp [t, s, State.advance]) fresh trivial
  have early : Relation.ReflTransGen (Step unitPolicy) s t :=
    .tail (.single (.worker s a .confirmQuiescence (by simp [s]) trivial)) (.worker _ a .settle (by simp [s, State.advance, Phase.advance]) trivial)
  have late := (Relation.ReflTransGen.single grant).tail issue |>.tail start
  refine ⟨unitPolicy, a, s, t, _, unitSafe _ .active (by simp [Phase.holds]), by simp [s], by simp [s, a], early,
    ((Admissible.iff unitPolicy t a).mp fresh).1, late, active,
    ((safe_history unitPolicy (early.trans late) (unitSafe _ .active (by simp [Phase.holds]))).2 a).mpr (by rw [show _ = Phase.active from active]; exact fun h => nomatch h)⟩

/-- Losing one charged assignment in a single step fixes the whole update
and the decrease on each resource. The assignments visible to held-filtered
dispatch stay the same exactly when the released attempt is no longer
pending and current. An adapter must justify one such step on its
protected history, including the binding of charges to this attempt. -/
public theorem release_effect {s t : State Context} (step : Step p s t) (a : Attempt)
    (held : a ∈ s.reservation.held) (released : a ∉ t.reservation.held)
    (safe : Safe p s) :
    t = s.advance a .settle ∧
    (∀ r, Capacity.load p.charge t.reservation.held r + p.charge a r =
      Capacity.load p.charge s.reservation.held r) ∧
    ((∀ b : Attempt, (t.authority b.1 = .pending (some b.2) ∧ b ∈ t.reservation.held) ↔
      (s.authority b.1 = .pending (some b.2) ∧ b ∈ s.reservation.held)) ↔
      s.authority a.1 ≠ .pending (some a.2)) := by
  have ready := release_requires_quiescence p step a held released safe
  have changed : t.phase a ≠ s.phase a := fun same =>
    released (((safe_history p (.single step) safe).2 a).mpr (same.symm ▸ (safe.2 a).mp held))
  obtain ⟨e, rfl, different⟩ := changes p step held changed
  have settled : e = .settle := by cases e <;> simp [ready, Phase.advance, Phase.start] at different ⊢
  subst e
  refine ⟨rfl, fun r => by simp only [State.advance, ready, Phase.advance, ite_true, Capacity.load]; exact Finset.sum_erase_add _ _ held,
    ⟨fun same current => released ((same a).mpr ⟨current, held⟩).2, fun stale b => by by_cases equal : b = a <;> simp [State.advance, ready, Phase.advance, equal, stale]⟩⟩

/-- The quiescent phase permits settlement even for the current pending
winner. Such a release hides the assignment from held-filtered dispatch
without changing the request authority. -/
public theorem current_release_hides_dispatch :
    ∃ (p : Policy Unit Unit Unit Unit Unit) (s t : State Unit) (a : Attempt),
      Safe p s ∧ Step p s t ∧ s.phase a = .quiescent ∧
      s.authority a.1 = .pending (some a.2) ∧ a ∈ s.reservation.held ∧
      t.authority = s.authority ∧ a ∉ t.reservation.held := by
  let k : Key := ⟨0, 0⟩; let a : Attempt := (k, 0)
  let s : State Unit := ⟨⟨{a}, ()⟩, Function.update Authorized.State.empty k (.pending (some 0)),
    Function.update (fun _ => .settled) a .quiescent⟩
  exact ⟨unitPolicy, s, s.advance a .settle, a, unitSafe _ .quiescent (by simp [Phase.holds]),
    .worker s a .settle (by simp [s]) trivial, by simp [s], by simp [s, a], by simp [s], rfl,
    by simp [s, State.advance, Phase.advance]⟩

end Hydra.ExecutionAuthority

namespace Hydra.RequestResolution.Request

open Completion

variable {Context Principal Intent Claimant Provenance Time Reference Failure OperationId Descriptor : Type*}
  [Preorder Time] [DecidableEq Claimant] [DecidableEq Reference]

variable (request : Request Principal Intent Time)
  (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
  (report : Attempt Claimant Provenance Time) (observation : WorkerObservation Reference Failure)
  (execution : ExecutionAuthority.State Context) (retiring : ExecutionAuthority.Attempt)
  (history : { h : Evidenced.State OperationId Claimant Descriptor Reference //
    execution.authority = h.authority.authority })

/-- Retire the named occurrence after confirmed quiescence. Only its own
report can then propose a decision. An abstention preserves the completion
history, including the pending assignment stamp. -/
public noncomputable def settleJoined :
    ExecutionAuthority.State Context ×
      (Option Authorized.ResolveResult × Evidenced.State OperationId Claimant Descriptor Reference) :=
  if retiring ∈ execution.reservation.held ∧ execution.phase retiring = .quiescent then
    let decided := if (report.key, report.assignment) = retiring then
      request.resolve policy report observation history.val
      else (none, history.val)
    ({ execution.advance retiring .settle with authority := decided.2.authority.authority }, decided)
  else (execution, none, history.val)

local notation "settlement" => request.settleJoined policy report observation execution retiring history

/-- The two returned views continue to agree on assignment authority. -/
public theorem settleJoined_authority :
    settlement.1.authority = settlement.2.2.authority.authority := by
  classical
  unfold settleJoined; split <;> [rfl; exact history.property]

/-- A report cannot provide the missing physical precondition for release. -/
public theorem settleJoined_without_quiescence (running : execution.phase retiring ≠ .quiescent) :
    settlement = (execution, none, history.val) := by simp [settleJoined, running]

/-- On a charged quiescent occurrence, the released set and retired phase
are identical for every policy and payload. -/
public theorem settleJoined_retires
    (held : retiring ∈ execution.reservation.held) (quiet : execution.phase retiring = .quiescent) :
    settlement.1.reservation.held = execution.reservation.held.erase retiring ∧
      settlement.1.phase retiring = .settled := by
  simp [settleJoined, held, quiet, ExecutionAuthority.State.advance, WorkerExecution.Phase.advance]

/-- Abstention or a crossed occurrence preserves the full logical history.
Physical retirement still releases the independently confirmed attempt. -/
public theorem settleJoined_abstains
    (held : retiring ∈ execution.reservation.held) (quiet : execution.phase retiring = .quiescent)
    (noProposal : (report.key, report.assignment) ≠ retiring ∨
      request.propose policy report observation = none) :
    settlement = (execution.advance retiring .settle, none, history.val) := by
  classical
  have authority := history.property
  rcases noProposal with crossed | abstains <;> simp [settleJoined, Request.resolve, ExecutionAuthority.State.advance, *]

/-- The same quiescent retirement can include a terminal decision. Its
exact evidence is visible only after the claimant and assignment guard commits. -/
public theorem settleJoined_commits
    (held : retiring ∈ execution.reservation.held) (quiet : execution.phase retiring = .quiescent)
    (same : (report.key, report.assignment) = retiring)
    (admitted : request.admits policy report observation) {decision : Evidenced.Decision Reference}
    (proposal : observation.proposal = some decision)
    (commits : (history.val.authority.resolve report.key report.claimant report.assignment
      decision.status).1 = .committed) :
    settlement.2.1 = some .committed ∧ settlement.2.2.read request.key = .terminal decision := by
  simpa [settleJoined, held, quiet, same] using request.resolve_committed policy report observation decision history.val admitted proposal commits

private theorem resolveSteps
    {Owner Worker Work Resource : Type*}
    (placement : ExecutionAuthority.Policy Context Owner Worker Work Resource)
    (state : ExecutionAuthority.State Context)
    (before : Evidenced.State OperationId Claimant Descriptor Reference)
    (agree : state.authority = before.authority.authority)
    (key : Key) (claimant : Claimant) (assignment : Authorized.Assignment)
    (decision : Evidenced.Decision Reference) :
    Relation.ReflTransGen (ExecutionAuthority.Step placement) state
      { state with authority := (before.resolve key claimant assignment decision).2.authority.authority } := by
  have unchanged : { state with authority := before.authority.authority } = state := by rw [← agree]
  rw [Evidenced.State.resolve_forget]; unfold GrantRecovery.State.resolve
  split <;> [rw [unchanged]; split <;> [exact (by simp only [Prod.map, ← agree]; exact .single (.resolve state (key, assignment) decision.status)); rw [unchanged]]]

/-- The combined operation projects to a legal execution trace. Its
decision transition projects the evidenced guard, including refusals. -/
public theorem settleJoined_steps
    {Owner Worker Work Resource : Type*}
    (placement : ExecutionAuthority.Policy Context Owner Worker Work Resource) :
    Relation.ReflTransGen (ExecutionAuthority.Step placement) execution settlement.1 := by
  classical
  unfold settleJoined; split
  · rename_i ready
    let retired := execution.advance retiring .settle
    have agree : retired.authority = history.val.authority.authority := history.property
    have stutter : Relation.ReflTransGen (ExecutionAuthority.Step placement) retired
        { retired with authority := history.val.authority.authority } := by rw [← agree]
    refine Relation.ReflTransGen.trans (.single (.worker execution retiring .settle ready.1 trivial)) ?_
    dsimp only; split
    · unfold Request.resolve; split <;> [exact stutter; exact resolveSteps placement retired history.val agree _ _ _ _]
    · exact stutter
  · exact .refl

variable [DecidableEq OperationId] [DecidableEq Descriptor]

/-- Retirement with no terminal proposal leaves the prior stamp available
for comparison. After admissible placement, the fresh operation's receipt
records the same successor stamp as the execution history. -/
public theorem settleJoined_grants_successor
    {Owner Worker Work Resource : Type*}
    (placement : ExecutionAuthority.Policy Context Owner Worker Work Resource)
    (held : retiring ∈ execution.reservation.held) (quiet : execution.phase retiring = .quiescent)
    (noProposal : (report.key, report.assignment) ≠ retiring ∨
      request.propose policy report observation = none)
    (pending : execution.authority retiring.1 = .pending (some retiring.2))
    (operation : OperationId) (next : GrantRecovery.Request Claimant Descriptor)
    (expected : next.expected = some retiring.2)
    (fresh : history.val.authority.records (retiring.1, operation) = none)
    (eligible : ExecutionAuthority.Admissible placement (execution.advance retiring .settle)
      (retiring.1, retiring.2.succ)) :
    let successor := (retiring.1, retiring.2.succ)
    let physical := settlement.1.install successor next.expected
    let logical := settlement.2.2.grant retiring.1 operation next
    ExecutionAuthority.Step placement settlement.1 physical ∧
      (logical.1, logical.2.authority.authority) =
        (.recorded (.granted successor.2), physical.authority) ∧
      retiring ∉ physical.reservation.held ∧ successor ∈ physical.reservation.held ∧
      physical.phase retiring = .settled := by
  rw [settleJoined_abstains _ _ _ _ _ _ _ held quiet noProposal]
  dsimp only
  have assigned := (execution.authority.assign_successor retiring.1 retiring.2 pending).1
  have sound := history.val.authority.fresh_grant_refines retiring.1 operation next fresh
  have different : retiring ≠ (retiring.1, retiring.2.succ) := fun same => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Prod.snd same)
  have authority : (execution.advance retiring .settle).authority = execution.authority := by simp [ExecutionAuthority.State.advance]
  refine ⟨.grant _ _ _ (by simpa [expected, authority] using assigned) eligible,
    by simpa [Evidenced.State.grant, ExecutionAuthority.State.install, authority, ← history.property, expected, assigned] using sound,
    ?_, by simp [ExecutionAuthority.State.install], ?_⟩ <;>
    simp [ExecutionAuthority.State.install, ExecutionAuthority.State.advance, quiet, WorkerExecution.Phase.advance, different]

/-- One diagnostic is definitive for a one-shot policy with original
provenance, and retryable for another policy. With joined work both policies
retire the same occurrence. Missing provenance leaves completion pending.
Reporting the same diagnostic during active work keeps the hold charged. -/
public theorem same_exit_changes_outcome :
    let key : Key := ⟨5, 0⟩
    let retiring : ExecutionAuthority.Attempt := (key, 0)
    let request : Request Unit Unit Nat := ⟨key, (), (), none, none⟩
    let report : Attempt Unit Bool Nat := ⟨key, (), 0, true, 0, none⟩
    let observation : WorkerObservation Unit Nat := .failure 1
    let oneShot : Policy Unit Unit Unit Bool Nat Unit Nat :=
      ⟨fun _ _ _ => False, fun _ attempt _ => attempt.provenance = true⟩
    let retrying := { oneShot with establishesFailure := fun _ _ _ => False }
    let empty : Evidenced.State Nat Unit Unit Unit := .empty
    let pending := empty.reserve key
    let history := (pending.grant key 0 ⟨(), none, ()⟩).2
    let held : ExecutionAuthority.State Unit :=
      ⟨⟨{retiring}, ()⟩, history.authority.authority,
        Function.update (fun _ => .settled) retiring .held⟩
    let active := (held.advance retiring .begin).advance retiring .start
    let joined := active.advance retiring .confirmQuiescence
    let activeHistory := (⟨history, by
      simp [active, held, ExecutionAuthority.State.advance]⟩ :
        {h // active.authority = h.authority.authority})
    let joinedHistory := (⟨history, by
      simp [joined, active, held, ExecutionAuthority.State.advance]⟩ :
        {h // joined.authority = h.authority.authority})
    let once := request.settleJoined oneShot report observation joined retiring joinedHistory
    let retry := request.settleJoined retrying report observation joined retiring joinedHistory
    let unknown := request.settleJoined oneShot { report with provenance := false } observation
      joined retiring joinedHistory
    let early := request.settleJoined oneShot report observation active retiring activeHistory
    once.2.1 = some .committed ∧ once.2.2.read key = .terminal .failed ∧
      once.1.reservation = retry.1.reservation ∧ once.1.phase = retry.1.phase ∧
      retry.2 = (none, history) ∧ retry.2.2.read key = .pending ∧ retry.1.reservation.held = ∅ ∧
      unknown = retry ∧ early = (active, none, history) ∧ retiring ∈ early.1.reservation.held := by
  intro key retiring request report observation oneShot retrying empty pending history held active
    joined activeHistory joinedHistory once retry unknown early
  have obs : joined.phase retiring = .quiescent ∧ retiring ∈ joined.reservation.held ∧ active.phase retiring = .active ∧ retiring ∈ active.reservation.held := by
    simp [joined, active, held, ExecutionAuthority.State.advance, WorkerExecution.Phase.advance, WorkerExecution.Phase.start]
  have finished := settleJoined_commits request oneShot report observation joined retiring joinedHistory
    obs.2.1 obs.1 rfl (by simp [admits, report, request, oneShot, observation]) (decision := .failed) rfl rfl
  have retried : retry = (joined.advance retiring .settle, none, history) :=
    settleJoined_abstains _ _ _ _ _ _ _ obs.2.1 obs.1 (.inr (by simp [propose, admits, request, report, observation, retrying]))
  have lacking : unknown = (joined.advance retiring .settle, none, history) :=
    settleJoined_abstains _ _ _ _ _ _ _ obs.2.1 obs.1 (.inr (by simp [propose, admits, request, report, observation, oneShot]))
  have tooSoon : early = (active, none, history) := settleJoined_without_quiescence _ _ _ _ _ _ _ (by simp [obs.2.2.1])
  refine ⟨finished.1, finished.2, by simp [once, retried, settleJoined, obs.2.1, obs.1], by simp [once, retried, settleJoined, obs.2.1, obs.1],
    retried ▸ rfl, retried ▸ rfl, by rw [retried]; simp [joined, active, held, ExecutionAuthority.State.advance, WorkerExecution.Phase.advance, WorkerExecution.Phase.start],
    lacking.trans retried.symm, tooSoon, by simpa only [tooSoon] using obs.2.2.2⟩

end Hydra.RequestResolution.Request

namespace Hydra.Completion.GrantRecovery.State

variable {O C D : Type*}

/-- The original dispatch of the winning assignment. A pending, failed
or cancelled generation supplies no successful dispatch. -/
public def successfulDispatch (s : State O C D) (key : Key) : Option (Dispatch O C D) :=
  match s.authority key, s.currentRecord key with
  | .terminal assignment .succeeded, some (operation, record) =>
    if record.receipt = .granted assignment then
      some ⟨operation, record.request.claimant, assignment, record.request.descriptor⟩
    else none
  | _, _ => none

/-- Read optional evidence at that exact dispatch in a fixed history.
A decision alone contributes no evidence. -/
public def observation (s : State O C D) (key : Key)
    (read : Key → Dispatch O C D → Option α) : Option α :=
  (s.successfulDispatch key).bind (read key)

variable [DecidableEq O] [DecidableEq C] [DecidableEq D] {s t : State O C D}
  {key : Key} {a : Authorized.Assignment}

private theorem keep (step : Step s t) (won : s.authority key = .terminal a .succeeded) :
    t.authority key = .terminal a .succeeded ∧ t.latest key = s.latest key := by
  refine ⟨Authorized.State.terminal_survives_steps (authority_steps (.single step)) won, ?_⟩
  cases step with
  | reserve => rfl
  | resolve => unfold resolve; split <;> [rfl; split <;> rfl]
  | grant target op request =>
    unfold grant; split
    · by_cases eq : key = target
      · subst target; simp [remember, Authorized.State.assign, won]
      · simp [remember, ite_apply, eq]
    · rfl

/-- From a reachable success, one original receipt determines the
dispatch for every later finite history. Even a read made after
intervening grants and resolutions uses that same operation. -/
public theorem successful_of_steps (reachable : Relation.ReflTransGen Step empty s)
    (won : s.authority key = .terminal a .succeeded) :
    ∃ op request, s.records (key, op) = some ⟨request, .granted a⟩ ∧
      ∀ t, Relation.ReflTransGen Step s t →
        t.successfulDispatch key = some ⟨op, request.claimant, a, request.descriptor⟩ := by
  obtain ⟨op, request, latest, receipt⟩ := recoverable_of_steps reachable key a (by simp [won, Authorized.Entry.assignment])
  refine ⟨op, request, receipt, fun t steps => ?_⟩
  have latestEq : t.latest key = some op := by
    induction steps with
    | refl => exact latest
    | tail sub step ih => exact (keep step (Authorized.State.terminal_survives_steps (authority_steps sub) won)).2.trans ih
  simp [successfulDispatch, Authorized.State.terminal_survives_steps (authority_steps steps) won,
    currentRecord, latestEq, records_survive_steps steps receipt]

omit [DecidableEq O] [DecidableEq C] [DecidableEq D] in
/-- A dispatch can answer a successful read only for its own winning
assignment. This excludes all pending or negative outcomes. -/
public theorem successful_authority {d : Dispatch O C D}
    (chosen : s.successfulDispatch key = some d) :
    s.authority key = .terminal d.assignment .succeeded := by
  unfold successfulDispatch at chosen
  split at chosen <;> [split at chosen <;> cases chosen; cases chosen]; assumption

private theorem assignment_change (steps : Relation.ReflTransGen Step s t)
    (assigned : (s.authority key).assignment = some a) :
    ∃ b, (t.authority key).assignment = some b ∧
      (a < b ∨ (a = b ∧ t.latest key = s.latest key)) := by
  induction steps with
  | refl => exact ⟨a, assigned, .inr ⟨rfl, rfl⟩⟩
  | @tail before after _ step ih =>
    obtain ⟨b, current, prior⟩ := ih
    cases step with
    | reserve target =>
      exact ⟨b, (authority_reserve_assignment before.authority target key).trans current, prior⟩
    | resolve target claimant assignment outcome =>
      unfold State.resolve
      split <;> [exact ⟨b, current, prior⟩; split <;> [exact ⟨b, (authority_resolve_assignment before.authority target key _ _).trans current, prior⟩; exact ⟨b, current, prior⟩]]
    | grant target op request =>
      unfold State.grant; split
      · simp only [remember, Prod.map, id_eq]
        have entry := authority_assign_entry before.authority target key request.expected
        by_cases same : key = target
        · subst target
          cases e : before.authority key with
          | unknown => simp [e, Authorized.Entry.assignment] at current
          | terminal => simp only [Authorized.State.assign, e, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; exact ⟨b, e ▸ current, prior⟩
          | pending pending =>
            simp [e, Authorized.Entry.assignment] at current; subst pending
            by_cases expected : request.expected = some b
            · exact ⟨b + 1, by simp [Authorized.State.assign, e, expected, Authorized.Entry.assignment],
                .inl (Nat.lt_succ_of_le (prior.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1))⟩
            · simp only [Authorized.State.assign, e, expected, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; exact ⟨b, rfl, prior⟩
        · exact ⟨b, by simpa only [entry, ite_eq_right same] using current, by split <;> simp [same, prior]⟩
      · exact ⟨b, current, prior⟩

/-- A reconciliation lookup and guarded success may be separated by any
finite sequence of grant authority steps. A commit or positive retry selects
the entire dispatch read earlier, including operation and descriptor, and
these are the only replies that can leave that dispatch as the winner. -/
public theorem resolve_success_iff {d : Dispatch O C D}
    (found : s.pendingDispatch key = some d) (steps : Relation.ReflTransGen Step s t) :
    let result := t.resolve key d.claimant d.assignment .succeeded
    result.1 = .committed ∨ result.1 = .alreadyCommitted ↔
      result.2.successfulDispatch key = some d := by
  have assigned := pending_dispatch_authority s key found
  obtain ⟨b, current, change⟩ := assignment_change steps (key := key) (a := d.assignment) (by simp [assigned, Authorized.Entry.assignment])
  unfold pendingDispatch at found; split at found <;> try contradiction
  rename_i n op record entry original
  split at found <;> try contradiction
  rename_i granted; cases found
  unfold currentRecord at original; split at original <;> try contradiction
  rename_i operation first; simp at original; obtain ⟨stored, rfl⟩ := original
  have kept := records_survive_steps steps stored
  rcases change with newer | ⟨rfl, latest⟩
  · have saved : t.records (key, operation) = some ⟨record.request, .granted n⟩ := by rw [kept, ← granted]
    have stale := (replay_superseded .refl key operation record.request .succeeded saved current newer).2
    simp only [stale, reduceCtorEq, or_self, false_iff]
    intro chosen; rw [successful_authority chosen] at current; exact Nat.ne_of_lt newer (Option.some.inj current)
  · rw [first] at latest
    cases e : t.authority key with
    | unknown => simp [e, Authorized.Entry.assignment] at current
    | pending p => simp [e, Authorized.Entry.assignment] at current; subst p; simp [resolve, e, currentRecord, latest, kept, granted, Authorized.State.resolve, successfulDispatch]
    | terminal a out => simp [e, Authorized.Entry.assignment] at current; subst a; cases out <;> simp [resolve, e, currentRecord, latest, kept, granted, Authorized.State.resolve, successfulDispatch]

/-- Two branches can reuse even the operation, claimant and assignment
while disagreeing on the work. The success guard cannot detect the fork. -/
public theorem forked_dispatch :
    let k : Key := ⟨1, 0⟩
    let base := (empty : State Unit Unit Bool).reserve k
    let left := (base.grant k () ⟨(), none, false⟩).2
    let right := (base.grant k () ⟨(), none, true⟩).2
    let d : Dispatch Unit Unit Bool := ⟨(), (), 0, false⟩
    let result := right.resolve k d.claimant d.assignment .succeeded
    left.pendingDispatch k = some d ∧ result.1 = .committed ∧
      result.2.successfulDispatch k = some {d with descriptor := true} ∧
      result.2.successfulDispatch k ≠ some d :=
  ⟨rfl, rfl, rfl, by decide⟩

/-- Once selected, the dispatch used by every later observation stays
fixed. Only the optional evidence available for this grant can vary. -/
public theorem observation_after {d : Dispatch O C D}
    (reachable : Relation.ReflTransGen Step empty s) (steps : Relation.ReflTransGen Step s t)
    (chosen : s.successfulDispatch key = some d)
    (read : Key → Dispatch O C D → Option α) : t.observation key read = read key d := by
  obtain ⟨op, request, _, fixed⟩ := successful_of_steps reachable (successful_authority chosen)
  simp [observation, (fixed t steps).trans ((fixed s .refl).symm.trans chosen)]

/-- Positive observations survive a finite extension of the grant history
exactly when their values survive at the already successful dispatches.
Pending and superseded attempts impose no such constraint. -/
public theorem preserves_iff (reachable : Relation.ReflTransGen Step empty s)
    (steps : Relation.ReflTransGen Step s t)
    (before after : Key → Dispatch O C D → Option α) :
    (∀ k v, s.observation k before = some v → t.observation k after = some v) ↔
      ∀ k d v, s.successfulDispatch k = some d → before k d = some v → after k d = some v := by
  refine ⟨fun keep k d v chosen found => ?_, fun keep k v found => ?_⟩
  · rw [← observation_after reachable steps chosen after]
    exact keep k v ((observation_after reachable .refl chosen before).trans found)
  · obtain ⟨d, chosen, hit⟩ := Option.bind_eq_some_iff.mp found
    exact (observation_after reachable steps chosen after).trans (keep k d v chosen hit)

/-- Replacing a grant can leave its original receipt and evidence intact.
Even with the same claimant and descriptor, the success is the replacement's. -/
public theorem replaced_observation :
    let k : Key := ⟨1, 0⟩
    let first := ((empty : State Bool Unit Unit).reserve k).grant k false ⟨(), none, ()⟩
    let next := first.2.grant k true ⟨(), some 0, ()⟩
    let done := (next.2.resolve k () 1 .succeeded).2
    let oldOnly := fun (_ : Key) (d : Dispatch Bool Unit Unit) =>
      if d = ⟨false, (), 0, ()⟩ then some () else none
    done.records (k, false) = some ⟨⟨(), none, ()⟩, .granted 0⟩ ∧
      oldOnly k ⟨false, (), 0, ()⟩ = some () ∧
      done.successfulDispatch k = some ⟨true, (), 1, ()⟩ ∧
      done.observation k oldOnly = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end Hydra.Completion.GrantRecovery.State
