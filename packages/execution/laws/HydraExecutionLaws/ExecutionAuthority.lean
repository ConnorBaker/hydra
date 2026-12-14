module

public import HydraCompletionApi.Reservation
public import HydraAuthority.WorkerExecution
public import HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Reservation
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Capacity

/-!
# Authority at reservation and use

An assignment in a request generation names one physical attempt, one
worker and one allocation with fixed resource charges. A common history
covers every writer and execution boundary in the resource scope. Recovery
of a writer preserves the state at that cut. Policy observations may change,
including the permissions for already granted work. A change can prevent a
start without proving that an older process has stopped.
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
    Capacity.withinCapacity limit charge small := by
  intro r
  refine le_trans ?_ (fits r)
  unfold Capacity.load
  rw [← Finset.sum_sdiff (f := fun a => charge a r) subset]
  exact Nat.le_add_left _ _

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
    | grant a expected _ accepted =>
      refine ⟨((Admissible.iff p _ a).mp accepted).2.2.2, ?_⟩
      intro b
      by_cases same : b = a
      · subst b
        simp [State.install, Phase.holds]
      · simp [State.install, same, holds]
    | worker a event member _ =>
      constructor
      · apply fits_subset _ fits
        simp only [State.advance]
        split
        · exact Finset.erase_subset _ _
        · exact Finset.Subset.refl _
      · intro b
        by_cases same : b = a
        · subst b
          simp only [State.advance, Function.update_self, Phase.holds]
          split <;> simp_all
        · simp only [State.advance, Function.update_of_ne same]
          split <;> simp [same, holds]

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
  | grant b _ _ _ =>
    by_cases same : a = b <;> simp [State.install, same, before] at after
  | worker b event _ guard =>
    by_cases same : a = b
    · subst b
      simp only [State.advance, Function.update_self] at after
      cases event with
      | start => exact guard
      | _ => cases h : s.phase a <;> simp_all [Phase.advance]
    · simp [State.advance, same, before] at after

/-- Only the quiescent phase can justify a reduction in the held set.
Replacing the current assignment, even after a lost reply, cannot do so. -/
public theorem release_requires_quiescence {s t : State Context}
    (step : Step p s t) (a : Attempt)
    (held : a ∈ s.reservation.held) (released : a ∉ t.reservation.held)
    (safe : Safe p s) : s.phase a = .quiescent := by
  cases step with
  | reserve | resolve | change => exact (released held).elim
  | grant _ _ _ _ => exact (released (Finset.mem_insert_of_mem held)).elim
  | worker b event _ _ =>
    simp only [State.advance] at released
    split at released
    · next settled =>
      have same : a = b := by simpa [held] using released
      subst b
      have live := (safe.2 a).mp held
      cases event <;> cases h : s.phase a <;> simp_all [Phase.advance, Phase.holds, Phase.start]
    · exact (released held).elim

private def epoch (entry : Authorized.Entry) : ℕ := entry.assignment.elim 0 Nat.succ

private theorem step_epoch {s t : State Context} (step : Step p s t) (key : Key) :
    epoch (s.authority key) ≤ epoch (t.authority key) := by
  cases step with
  | worker | change => exact le_rfl
  | reserve k =>
    cases prior : s.authority k <;> simp only [Authorized.State.reserve, prior]
    · by_cases same : key = k
      · subst key
        simp [prior, epoch, Authorized.Entry.assignment]
      · simp [same]
    all_goals exact le_rfl
  | grant a expected assigned _ =>
    simp only [State.install, Authorized.State.assign]
    split
    · next current currentAt =>
      split
      · by_cases same : key = a.1
        · subst key
          cases current <;> simp [currentAt, epoch, Authorized.Entry.assignment]
        · simp [same]
      · exact le_rfl
    · exact le_rfl
  | resolve a outcome =>
    simp only [Authorized.State.resolve]
    split
    · exact le_rfl
    · next current currentAt =>
      split
      · next agree =>
        by_cases same : key = a.1
        · subst key
          simp [currentAt, ← agree, epoch, Authorized.Entry.assignment]
        · simp [same]
      · exact le_rfl
    · split_ifs <;> exact le_rfl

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
  refine ⟨.grant s replacement (some old.2) assigned accepted,
    Finset.mem_insert_of_mem held, Finset.mem_insert_self _ _, ?_⟩
  intro later path permitted
  have mono : epoch (next.authority old.1) ≤ epoch (later.authority old.1) := by
    clear permitted
    induction path with
    | refl => exact le_rfl
    | tail _ step ih => exact ih.trans (step_epoch p step _)
  change next.authority old.1 = .pending (some (old.2 + 1)) at installed
  rw [installed, permitted.1] at mono
  exact Nat.not_succ_le_self _ (Nat.le_of_succ_le_succ mono)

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
  have granted : (s.authority.assign key none).1 = some 0 := by
    simp [Authorized.State.assign, waiting]
  have usable : MayUse p installed a := by
    refine ⟨?_, Finset.mem_insert_self _ _, authorized, eligible, ready⟩
    simp [installed, State.install, a, Authorized.State.assign, waiting]
  have initial : installed.phase a = .held := Function.update_self _ _ _
  have pending : issued.phase a = .pending := by
    simp [issued, State.advance, initial, Phase.advance]
  have launched : active.phase a = .active := by
    simp [active, State.advance, pending, Phase.advance, Phase.start]
  have finished : stopped.phase a = .quiescent := by
    simp [stopped, State.advance, launched, Phase.advance]
  have issuedHeld : issued.reservation = installed.reservation := by
    simp [issued, State.advance, initial, Phase.advance]
  have activeHeld : active.reservation = installed.reservation := by
    simp [active, State.advance, pending, Phase.advance, Phase.start, issuedHeld]
  have stoppedHeld : stopped.reservation = installed.reservation := by
    simp [stopped, State.advance, launched, Phase.advance, activeHeld]
  have permitted : MayUse p issued a := by
    unfold MayUse
    rw [issuedHeld]
    exact usable
  refine ⟨.grant s a none granted allowed, .worker installed a .begin usable.2.1 ⟨initial, usable⟩,
    .worker issued a .start permitted.2.1 ⟨pending, permitted⟩, launched,
    .worker active a .confirmQuiescence ?_ trivial, .worker stopped a .settle ?_ trivial, ?_⟩
  · rw [activeHeld]
    exact usable.2.1
  · rw [stoppedHeld]
    exact usable.2.1
  · simp only [settled, State.advance, stoppedHeld, finished, Phase.advance, ite_true]
    exact Finset.erase_insert fresh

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
  have fits : Capacity.withinCapacity (policy.limit true) policy.charge s.reservation.held := by
    intro r
    simp [s, policy, Capacity.load]
  refine ⟨⟨fits, ?_⟩, ?_, .change s false fits, ?_⟩
  · intro b
    by_cases same : b = a <;> simp [s, same, Phase.holds]
  · simp [Guard, MayUse, s, policy, a]
  · simp [next, State.change, Guard, MayUse, s, policy, Phase.start]

end Hydra.ExecutionAuthority
