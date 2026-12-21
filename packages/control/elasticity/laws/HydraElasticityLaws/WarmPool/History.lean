module

public import HydraElasticityLaws.Protocol.WarmPool
public import HydraElasticity.WarmPool.Lifecycle
public import HydraFoundationProof.WP
public import HydraSemantics.FencedCell
public import HydraAuthority.WorkerExecution
import all HydraAuthority.WorkerExecution
import all HydraWorkerRecovery.WorkerInstance
import all HydraElasticity.WarmPool
import all HydraElasticity.WarmPool.Lifecycle

/-! Safety at a conditional scale-down commit for a single protected
claimant, incarnation tracking across delayed deletions, and two-phase CAS
actuator history. -/

namespace Hydra.Controller.WarmPool.History

open Hydra.WorkerExecution
open Hydra.Semantics.FencedCell (Cell)
open Hydra.WP Std.WP

/-- A gate history includes the epoch authorized at each cut. -/
public abbrev Gate := Nat → Cell Bool

/-- A provider version identifies one interval of the ordered history. -/
@[expose] public def NoABA (version : Nat → String) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → version i = version k → version j = version i

/-- A two-value step at zero satisfies `NoABA`. -/
public theorem noABA_two (a b : String) (ne : a ≠ b) :
    NoABA (fun i : Nat => if i = 0 then a else b) := by
  intro i j k ij jk eq; dsimp only at eq ⊢; split_ifs at eq ⊢ <;> simp_all

/-- An opening after a particular idle close must be an authorized
publication. The issuer observed a version change by the ready read.
A turn begun before the close can still be in flight only from a superseded
writer. Calls under the same epoch must be serialized through their effects,
including across failed replies. -/
@[expose] public def Openings (gate : Gate) (version : Nat → String) (close commit : Nat) : Prop :=
  ∀ i, close ≤ i → i < commit →
    (gate i).observation = false → (gate (i + 1)).observation = true →
    ∃ before ready issuer,
      before ≤ ready ∧ ready ≤ i ∧ version ready ≠ version before ∧
      (before < close → issuer < (gate close).epoch) ∧
      (gate close).epoch ≤ (gate i).epoch ∧
      gate (i + 1) = (gate i).publish issuer true

/-- Between the idle close and the commit testing the original version,
every attempted reopening either belongs to an older gate writer or would
require a version change followed by reuse. -/
public theorem closed_until {gate : Gate} {version : Nat → String} {read close commit : Nat}
    (ordered : read ≤ close) (closed : (gate close).observation = false)
    (cas : version read = version commit) (unique : NoABA version)
    (opens : Openings gate version close commit) :
    ∀ i, close ≤ i → i ≤ commit → (gate i).observation = false := by
  intro i le
  induction i, le using Nat.le_induction with
  | base => exact fun _ => closed
  | succ i start ih =>
    intro last
    have prev := ih (by omega)
    cases current : (gate (i + 1)).observation with
    | false => rfl
    | true =>
      obtain ⟨before, ready, epoch, pair, seen, change, prior, mono, write⟩ :=
        opens i start last prev current
      by_cases old : before < close
      · rw [write, Cell.publish_stale _ (Nat.lt_of_lt_of_le (prior old) mono), prev] at current
        contradiction
      · exact (change ((unique read ready commit (by omega) (by omega) cas).trans
          (unique read before commit (by omega) (by omega) cas).symm)).elim

/-- Project one distinct execution identity from the worker ledger. Before
its grant the identity is absent. A new grant starts held, while only
issuing permission requires an open gate. Events include lost or delayed
physical starts, revocation, completion and settlement. -/
@[expose] public def Step (enabled : Bool) (prev next : Option Phase) : Prop :=
  next = prev ∨ (prev = none ∧ next = some .held) ∨
  ∃ (p : Phase) (e : Event Unit), prev = some p ∧ next = some (p.advance e) ∧
    (e = .begin → enabled = true)

/-- A closed gate cannot turn a non-outstanding identity into pending,
active or stopping work, even when a new grant is admitted. -/
public theorem closed_step {prev next : Option Phase} (step : Step false prev next)
    (quiet : ∀ p, prev = some p → ¬ p.outstanding) :
    ∀ p, next = some p → ¬ p.outstanding := by
  rcases step with rfl | ⟨rfl, rfl⟩ | ⟨p, e, rfl, rfl, permitted⟩
  · exact quiet
  · intro _ same; cases same; simp [Phase.outstanding, Phase.live]
  · intro _ same; cases same; specialize quiet p rfl
    cases p <;> cases e <;> simp_all [Phase.outstanding, Phase.live, Phase.advance, Phase.start]

/-- At every cut through a successful conditional zero write, an execution
accounted for at close and traced through the gate is neither live nor
pending. There may be fresh unlaunched reservations. No response delivery
or bound on the write delay is required. -/
public theorem safe {gate : Gate} {version : Nat → String} {read close commit : Nat}
    {phase : Nat → Option Phase}
    (ordered : read ≤ close) (closed : (gate close).observation = false)
    (idle : ∀ p, phase close = some p → ¬ p.holds)
    (cas : version read = version commit) (unique : NoABA version)
    (opens : Openings gate version close commit)
    (account : ∀ i, close ≤ i → i < commit →
      Step (gate i).observation (phase i) (phase (i + 1))) :
    ∀ i, close ≤ i → i ≤ commit → ∀ p, phase i = some p → ¬ p.outstanding := by
  intro i le
  induction i, le using Nat.le_induction with
  | base => exact fun _ p occ live => idle p occ (Phase.outstanding_holds live)
  | succ i start ih =>
    intro last
    have step := account i start last
    rw [closed_until ordered closed cas unique opens i start (by omega)] at step
    exact closed_step step (ih (by omega))

/-- After the activation write and subsequent read, only desired, ready
and a version change lead to the gate call with that exact executor.
The equation preserves errors from that call because a possibly effective
reopen still needs fencing. -/
public theorem reopen_suffix {ledger : Ledger} {provider : Provider} {worker : Worker}
    {graceMs now : Nat} {clock : IO Nat} {since : Option Idle} {d : Demand}
    {view fresh : View} {s u c v p q : World}
    (observed : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now c)
    (read : provider.observe worker.claimant c = .ok view v)
    (needed : worker.baseline || d.charged)
    (activateWorker : ¬ (d.openForLaunch && view.desired &&
      (!view.ready || d.admitted == view.serving)))
    (patch : provider.set worker.claimant view.version true v = .ok () p)
    (next : provider.observe worker.claimant p = .ok fresh q) :
    reconcile ledger provider graceMs clock worker since s =
      match fresh.serving with
      | none => .ok (none, .warming) q
      | some i =>
        if fresh.desired && fresh.version != view.version then
          (ledger.reopen worker.claimant i >>= fun _ => pure (none, Action.activated) : IO _) q
        else .ok (none, .warming) q := by
  unfold reconcile
  refine (EIO.bind_of_ok _ observed).trans ?_
  refine (EIO.bind_of_ok _ tick).trans ?_
  refine (EIO.bind_of_ok _ read).trans ?_
  simp only [needed, activateWorker, ↓reduceIte]
  unfold activate
  refine (EIO.bind_of_ok _ patch).trans ?_
  refine (EIO.bind_of_ok _ next).trans ?_
  cases fresh.serving <;> first | exact EIO.pure_eq .. | split <;> first | rfl | exact EIO.pure_eq ..

/-- A different serving executor cannot take the steady-state shortcut,
even on an open, desired worker. A further replacement before the second
read binds only the executor reported by that second read. -/
public theorem rebind {ledger : Ledger} {provider : Provider} {worker : Worker}
    {graceMs now : Nat} {clock : IO Nat} {since : Option Idle} {d : Demand}
    {view fresh : View} {s u c v p q : World} {old current next : Agent.WorkerInstance}
    (observed : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now c)
    (read : provider.observe worker.claimant c = .ok view v)
    (needed : worker.baseline || d.charged)
    (gate : d.admitted = some old) (serving : view.serving = some current)
    (changed : old ≠ current)
    (patch : provider.set worker.claimant view.version true v = .ok () p)
    (reread : provider.observe worker.claimant p = .ok fresh q)
    (desired : fresh.desired = true) (progress : fresh.version ≠ view.version)
    (ready : fresh.serving = some next) :
    reconcile ledger provider graceMs clock worker since s =
      (ledger.reopen worker.claimant next >>= fun _ => pure (none, Action.activated) : IO _) q := by
  rw [reopen_suffix observed tick read needed _ patch reread]
  · simp [ready, desired, progress]
  · simp [View.ready, serving, gate, changed]

/-- The open and ready bits alone would permit a running result here.
With a replacement executor the conditional write is required, and a
failure reaches the caller even though one replica was already desired. -/
public theorem replaced (s : World) :
    let d : Demand := ⟨true, some ⟨"A", by decide⟩, 1⟩
    let view : View := ⟨"v1", true, some ⟨"B", by decide⟩⟩
    let ledger : Ledger := ⟨fun _ => pure d, fun _ _ => pure false, fun _ _ => pure ()⟩
    let provider : Provider :=
      ⟨fun _ => pure view, fun _ _ _ => throw (IO.userError "conflict")⟩
    (d.openForLaunch && view.desired && view.ready) = true ∧
      reconcile ledger provider 1 (pure 0) ⟨1, false⟩ none s =
        .error (IO.userError "conflict") s := by
  refine ⟨rfl, ?_⟩
  unfold reconcile activate
  rw [EIO.bind_of_ok _ (EIO.pure_eq ..), EIO.bind_of_ok _ (EIO.pure_eq ..),
    EIO.bind_of_ok _ (EIO.pure_eq ..)]
  exact EIO.bind_of_error _ (EIO.throw_eq ..)

/-- A missed permission remains exercisable through a closed gate.
The atomic idle test must account for pending starts as well as live work. -/
public theorem missed_permission :
    Step false (some .pending) (some .active) ∧ Phase.pending.holds ∧ Phase.active.live :=
  ⟨.inr (.inr ⟨.pending, .start, rfl, rfl, by intro h; cases h⟩), by unfold Phase.holds; decide, trivial⟩

/-- A grant arriving during closure can reach active once an opening
has taken effect, without any start reply. -/
public theorem later_launch :
    Step false none (some .held) ∧ Step true (some .held) (some .pending) ∧
    Step true (some .pending) (some .active) ∧ Phase.active.outstanding :=
  ⟨.inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨.held, .begin, rfl, rfl, fun _ => rfl⟩),
   .inr (.inr ⟨.pending, .start, rfl, rfl, fun _ => rfl⟩), .inl trivial⟩

/-- Epoch two has closed this gate at cut one. It opens at five. -/
@[expose] public def exampleGate (i : Nat) : Cell Bool := ⟨2, decide (5 ≤ i)⟩

/-- A delayed writer can create this opening even at an unchanged
contraction version if the update ignores the replacement epoch. -/
public theorem orphan :
    let version := fun i : Nat => if i = 0 then "prior" else "current"
    NoABA version ∧ version 1 = version 7 ∧ version 0 ≠ version 1 ∧
      {exampleGate 4 with observation := true} = exampleGate 5 ∧
      (exampleGate 4).publish 1 true = exampleGate 4 :=
  ⟨noABA_two "prior" "current" (by decide), rfl, by decide, rfl, rfl⟩

private theorem current_open {version : Nat → String} (changed : version 4 ≠ version 3) :
    Openings exampleGate version 1 7 := by
  intro i _ _ off on
  simp only [exampleGate, decide_eq_true_eq, decide_eq_false_iff_not] at off on
  obtain rfl : i = 4 := by omega
  exact ⟨3, 4, 2, by decide, le_rfl, changed, by decide, le_rfl, rfl⟩

/-- Reuse of the version observed at zero lets a delayed contraction
match at seven, after a legal opening and time for a launch. -/
public theorem reused_version :
    ∃ version, Openings exampleGate version 1 7 ∧ version 0 = version 7 ∧
      ¬ NoABA version := by
  let ver := fun i : Nat => if i = 4 then "fresh" else "old"
  refine ⟨ver, current_open (by decide), rfl, fun aba => ?_⟩
  exact (show ver 4 ≠ ver 0 by decide) (aba 0 4 7 (by decide) (by decide) rfl)

/-- A successful write at two cannot guarantee closure until a later
physical deletion at seven. Activation can change the version and reopen
in between without any version reuse. -/
public theorem late_deletion :
    ∃ version, NoABA version ∧ Openings exampleGate version 1 7 ∧
      version 0 = version 2 ∧ version 0 ≠ version 7 ∧
      (exampleGate 2).observation = false ∧ (exampleGate 7).observation = true := by
  let ver := fun i : Nat => if i ≤ 2 then "before" else if i ≤ 3 then "down" else "up"
  refine ⟨ver, fun i j k ij jk eq => ?_, current_open (by decide), rfl, by decide, rfl, rfl⟩
  dsimp only [ver] at eq ⊢; split_ifs at eq ⊢ <;> simp_all <;> omega

end Hydra.Controller.WarmPool.History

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
    have quietNow : ∀ q, phase k = some q → ¬ q.outstanding := fun q eq prevBusy => old ⟨q, eq, prevBusy⟩
    have step := steps k lo (Nat.lt_succ_self _)
    have enabled : (gate k).observation = true := by
      cases h : (gate k).observation with
      | true => rfl
      | false => rw [h] at step; exact (closed_step step quietNow p atEnd busy).elim
    refine ⟨enabled, ?_⟩
    rcases step with same | ⟨_, new⟩ | ⟨q, e, eq, event, _⟩
    · exact (quietNow p (same.symm.trans atEnd) busy).elim
    · cases atEnd.symm.trans new; simp [Phase.outstanding, Phase.live] at busy
    · specialize quietNow q eq; cases atEnd.symm.trans event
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
    · rw [same]; exact ih (by omega) before j old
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
    · rw [closed_until ordered closed cas unique opens _ span le_rfl] at enabled; contradiction
    · exact lt
  obtain ⟨live, bound⟩ := routed i late before issue
  obtain ⟨j, prior, stamp⟩ := old
  exact ⟨⟨i, late, before, enabled, issue⟩, by
    rw [bound, stamp]; exact fresh_after change zero i late before.le live j prior⟩

/-- Marker separation excludes a shared deletion address only under a
stable association while the delayed delete remains possible. -/
public theorem distinct_name (server target : Instance Name Tag)
    (separated : server.marker ≠ target.marker) (owner : Name → Option Tag)
    (a : owner server.name = some server.marker) (b : owner target.name = some target.marker) :
    server.name ≠ target.name := fun eq =>
  separated (Option.some.inj (a.symm.trans ((congrArg owner eq).trans b)))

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
  refine ⟨?_, rfl, rfl, rfl, later_launch.2.1, later_launch.2.2.1, by decide, rfl, rfl, rfl, ?_⟩
  · intro i bound live
    simp only [decide_eq_true_eq] at live
    by_cases atThree : i = 3
    · subst i; right; intro j hj; simp [show ¬ 4 ≤ j by omega]
    · left; have h : i ≤ 2 ∨ 4 ≤ i := by omega
      simp [h, show 4 ≤ i + 1 ↔ 4 ≤ i by omega]
  · intro j hj; simp [show ¬ 4 ≤ j by omega]

end Hydra.Controller.WarmPool.Incarnation

namespace Hydra.Controller.WarmPool.Lifecycle

open Hydra.Agent (WorkerInstance)
open Hydra.Semantics.FencedCell

/-- A replacement's acknowledged write retains its exact receipt. The old
owner's request is refused both before and after that acknowledgment. -/
public theorem stale_after_successor_write
    {before successor after : State} {expected : Version} {current prior : Request}
    {observed : Option WorkerInstance}
    (handoff : TwoPhaseCAS.replace before expected = some successor)
    (reserved : TwoPhaseCAS.beginWrite successor current.before current =
      some (.pending current.before current))
    (written : acknowledge current observed = some after)
    (old : prior.before.owner ≤ expected.owner) :
    TwoPhaseCAS.beginWrite (.pending current.before current) prior.before prior = none ∧
      TwoPhaseCAS.beginWrite after prior.before prior = none ∧
      TwoPhaseCAS.receipt after current =
        some { current.before with
          revision := current.before.revision + 1
          value := { current.before.value with actor := observed } } := by
  have acked : after = TwoPhaseCAS.commit current.before current
      { current.before.value with actor := observed } := by
    unfold acknowledge at written
    split at written <;> simp at written
    exact written.symm
  subst acked
  exact ⟨(TwoPhaseCAS.blocked current.before current prior prior.before expected).2.1,
    TwoPhaseCAS.stale_after_handoff handoff
      (.tail (.single (.reserve reserved)) (.commit _ _ _)) prior old,
    (TwoPhaseCAS.consumed current.before current
      { current.before.value with actor := observed } current).2⟩

end Hydra.Controller.WarmPool.Lifecycle
