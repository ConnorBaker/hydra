module

public import HydraElasticityLaws.WarmPool.History
import all HydraAuthority.WorkerExecution

/-! Separate an accepted request for zero replicas at a protected worker
from its delayed deletion of a concrete instance. A deployment may change
the template on reactivation. Neither its desired state nor a grant names
the actual endpoint that consumed permission. -/

namespace Hydra.Controller.WarmPool.Incarnation

open History Hydra.WorkerExecution

/-- The observed issue of permission for this distinct attempt, before
any exercise or retry at the execution boundary. -/
@[expose] public def Issue (phase : Nat → Option Phase) (i : Nat) : Prop :=
  phase i = some .held ∧ phase (i + 1) = some .pending

/-- Trace any outstanding work back to an enabled issue after a quiet cut.
A grant alone is insufficient. Delayed starts and revocations preserve
this origin. -/
public theorem issue_of_outstanding {gate : Gate} {phase : Nat → Option Phase}
    {start last : Nat} (order : start ≤ last)
    (quiet : ∀ p, phase start = some p → ¬ p.outstanding)
    (steps : ∀ i, start ≤ i → i < last →
      Step (gate i).observation (phase i) (phase (i + 1))) :
    ∀ p, phase last = some p → p.outstanding →
      ∃ i, start ≤ i ∧ i < last ∧ (gate i).observation = true ∧ Issue phase i := by
  induction last, order using Nat.le_induction with
  | base => exact fun p atStart busy => (quiet p atStart busy).elim
  | succ k lo ih =>
    intro p atEnd busy
    by_cases old : ∃ prev, phase k = some prev ∧ prev.outstanding
    · obtain ⟨prev, eq, prevBusy⟩ := old
      obtain ⟨i, a, b, c, d⟩ := ih (fun j l h => steps j l (by omega)) prev eq prevBusy
      exact ⟨i, a, by omega, c, d⟩
    refine ⟨k, lo, Nat.lt_succ_self _, ?_⟩
    have quietNow : ∀ q, phase k = some q → ¬ q.outstanding :=
      fun q eq prevBusy => old ⟨q, eq, prevBusy⟩
    have step := steps k lo (Nat.lt_succ_self _)
    have enabled : (gate k).observation = true := by
      cases h : (gate k).observation with
      | true => rfl
      | false => rw [h] at step; exact (closed_step step quietNow p atEnd busy).elim
    refine ⟨enabled, ?_⟩
    rcases step with same | ⟨_, new⟩ | ⟨q, e, eq, event, _⟩
    · exact (quietNow p (same.symm.trans atEnd) busy).elim
    · cases atEnd.symm.trans new
      simp [Phase.outstanding, Phase.live] at busy
    · specialize quietNow q eq
      cases atEnd.symm.trans event
      cases q <;> cases e <;>
        simp_all [Issue, Phase.outstanding, Phase.advance, Phase.live, Phase.start]

variable {Tag Name : Type}

/-- A desired replica either keeps the previous live template or has a
marker distinct from all earlier templates. A marker may be absent on the
initial template by taking Tag to be an option. -/
@[expose] public def Rotates (wanted : Nat → Bool) (tag : Nat → Tag) (last : Nat) : Prop :=
  ∀ i, i < last → wanted (i + 1) = true →
    (wanted i = true ∧ tag (i + 1) = tag i) ∨ ∀ j, j ≤ i → tag (i + 1) ≠ tag j

/-- After a zero write, every subsequent desired template is distinct
from every pre-write template, including across retries and later zeros. -/
public theorem fresh_after {wanted : Nat → Bool} {tag : Nat → Tag} {last commit : Nat}
    (change : Rotates wanted tag last) (zero : wanted (commit + 1) = false) :
    ∀ i, commit < i → i ≤ last → wanted i = true → ∀ j, j ≤ commit → tag i ≠ tag j := by
  intro i lo
  induction i, lo using Nat.le_induction with
  | base => simp [zero]
  | succ k start ih =>
    intro hi live j old
    rcases change k hi live with ⟨before, same⟩ | fresh
    · rw [same]
      exact ih (by omega) before j old
    · exact fresh j (by omega)

/-- Distinguish the target of a deletion from the template it belonged
to. Name is the address the provider actually uses for that deletion. -/
public structure Instance (Name Tag : Type) where
  /-- Reference used to target an individual worker. -/
  name : Name
  /-- Template marker actually carried by that worker. -/
  marker : Tag

/-- An outstanding execution at a delayed deletion must have received
permission after the contraction commit. If permission went to the
current desired rollout and the delayed deletion targets an old rollout,
the two markers differ. This makes no assertion about names or routing. -/
public theorem separate {gate : Gate} {version : Nat → String} {read close commit last : Nat}
    {phase : Nat → Option Phase} {p : Phase}
    (ordered : read ≤ close) (span : close ≤ commit) (delay : commit ≤ last)
    (closed : (gate close).observation = false)
    (idle : ∀ q, phase close = some q → ¬ q.holds)
    (cas : version read = version commit) (unique : NoABA version)
    (opens : Openings gate version close commit)
    (steps : ∀ i, close ≤ i → i < last →
      Step (gate i).observation (phase i) (phase (i + 1)))
    (current : phase last = some p) (outstanding : p.outstanding)
    {wanted : Nat → Bool} {tag : Nat → Tag}
    (change : Rotates wanted tag last) (zero : wanted (commit + 1) = false)
    (server target : Instance Name Tag)
    (routed : ∀ i, commit < i → i < last → Issue phase i →
      wanted i = true ∧ server.marker = tag i)
    (old : ∃ j, j ≤ commit ∧ target.marker = tag j) :
    (∃ i, commit < i ∧ i < last ∧ (gate i).observation = true ∧ Issue phase i) ∧
    server.marker ≠ target.marker := by
  have quiet := safe ordered closed idle cas unique opens
    (fun i lo hi => steps i lo (hi.trans_le delay)) commit span le_rfl
  obtain ⟨i, first, before, enabled, issue⟩ :=
    issue_of_outstanding (gate := gate) delay quiet
      (fun i lo hi => steps i (span.trans lo) hi) p current outstanding
  have late : commit < i := by
    obtain rfl | lt := first.eq_or_lt
    · rw [closed_until ordered closed cas unique opens _ span le_rfl] at enabled
      contradiction
    · exact lt
  obtain ⟨live, bound⟩ := routed i late before issue
  obtain ⟨j, prior, stamp⟩ := old
  have distinct : server.marker ≠ target.marker := by
    rw [bound, stamp]
    exact fresh_after change zero i late before.le live j prior
  exact ⟨⟨i, late, before, enabled, issue⟩, distinct⟩

/-- Marker separation excludes a shared deletion address only under a
stable association while the delayed delete remains possible. -/
public theorem distinct_name (server target : Instance Name Tag)
    (separated : server.marker ≠ target.marker) (owner : Name → Option Tag)
    (a : owner server.name = some server.marker) (b : owner target.name = some target.marker) :
    server.name ≠ target.name := by
  intro eq
  exact separated (Option.some.inj (a.symm.trans ((congrArg owner eq).trans b)))

/-- Three ways the same successful rollout can still expose the new
execution to an old deletion by name. At five the previous endpoint can
consume the permission over a stale connection. Even a correct new endpoint
can inherit the deleted name. A deletion choosing its target only at seven
can address the current worker directly. -/
public theorem ambiguous_target :
    let wanted := fun i : Nat => decide (i ≤ 2 ∨ 4 ≤ i)
    let tag := fun i : Nat => decide (4 ≤ i)
    let prior : Instance Nat Bool := ⟨8, tag 2⟩
    let reused : Instance Nat Bool := ⟨8, tag 5⟩
    let current : Instance Nat Bool := ⟨9, tag 5⟩
    Rotates wanted tag 7 ∧ wanted 3 = false ∧ wanted 5 = true ∧
    (exampleGate 5).observation = true ∧
    Step (exampleGate 5).observation (some .held) (some .pending) ∧
    Step (exampleGate 6).observation (some .pending) (some .active) ∧
    prior.marker ≠ tag 5 ∧ reused.marker = tag 5 ∧ reused.name = prior.name ∧
    current.marker = tag 7 ∧ (∀ j, j ≤ 2 → current.marker ≠ tag j) := by
  refine ⟨?_, rfl, rfl, rfl, later_launch.2.1, later_launch.2.2.1,
    by decide, rfl, rfl, rfl, ?_⟩
  · intro i bound live
    simp only [decide_eq_true_eq] at live
    by_cases atThree : i = 3
    · subst i
      right
      intro j hj
      simp [show ¬ 4 ≤ j by omega]
    · left
      have h : i ≤ 2 ∨ 4 ≤ i := by omega
      simp [h, show 4 ≤ i + 1 ↔ 4 ≤ i by omega]
  · intro j hj
    simp [show ¬ 4 ≤ j by omega]

end Hydra.Controller.WarmPool.Incarnation
