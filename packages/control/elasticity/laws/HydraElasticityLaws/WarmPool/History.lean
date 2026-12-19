module

public import HydraElasticityLaws.WarmPool.Verified
import HydraFoundationProof.WP
public import HydraAuthority.Fencing
public import HydraAuthority.WorkerExecution
import all HydraAuthority.WorkerExecution
import all HydraAuthority.Fencing
import all HydraWorkerRecovery.WorkerInstance
import all HydraElasticity.WarmPool

/-! Safety at a conditional scale-down commit for a single protected
claimant. Natural numbers order cuts, they do not measure elapsed time.
A provider version can persist for many cuts but cannot be reused after
a change. The commit cut is immediately before the accepted conditional
write changes the provider state. Gate epochs distinguish successive writers. -/

namespace Hydra.Controller.WarmPool.History

open Hydra.WorkerExecution
open Hydra.WP Std.WP

/-- A gate history includes the epoch authorized at each cut. -/
public abbrev Gate := Nat → Fencing.State Bool

/-- A provider version identifies one interval of the ordered history. -/
@[expose] public def NoABA (version : Nat → String) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → version i = version k → version j = version i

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
      · rw [write, Fencing.State.publish_stale _ (Nat.lt_of_lt_of_le (prior old) mono), prev] at current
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
  · intro _ same
    cases same
    simp [Phase.outstanding, Phase.live]
  · intro _ same
    cases same
    specialize quiet p rfl
    cases p <;> cases e <;>
      simp_all [Phase.outstanding, Phase.live, Phase.advance, Phase.start]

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

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_run {α : Type} (a : α) (u : Token) :
    (pure a : IO α) u = .ok a u :=
  Triple.ok_of (Triple.pure a fun _ hu => ⟨rfl, hu⟩)

private theorem throw_run {α : Type} (e : IO.Error) (u : Token) :
    (throw e : IO α) u = .error e u := by
  apply Triple.error_of
  vcgen

end

/-- After the activation write and subsequent read, only desired, ready
and a version change lead to the gate call with that exact executor.
The equation preserves errors from that call because a possibly effective
reopen still needs fencing. -/
public theorem reopen_suffix {ledger : Ledger} {provider : Provider} {worker : Worker}
    {graceMs now : Nat} {clock : IO Nat} {since : Option Idle} {d : Demand}
    {view fresh : View} {s u c v p q : Token}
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
  cases fresh.serving <;> first | exact pure_run .. | split <;> first | rfl | exact pure_run ..

/-- A different serving executor cannot take the steady-state shortcut,
even on an open, desired worker. A further replacement before the second
read binds only the executor reported by that second read. -/
public theorem rebind {ledger : Ledger} {provider : Provider} {worker : Worker}
    {graceMs now : Nat} {clock : IO Nat} {since : Option Idle} {d : Demand}
    {view fresh : View} {s u c v p q : Token} {old current next : Agent.WorkerInstance}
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
public theorem replaced (s : Token) :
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
  rw [EIO.bind_of_ok _ (pure_run ..), EIO.bind_of_ok _ (pure_run ..),
    EIO.bind_of_ok _ (pure_run ..)]
  exact EIO.bind_of_error _ (throw_run ..)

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
@[expose] public def exampleGate (i : Nat) : Fencing.State Bool := ⟨2, decide (5 ≤ i)⟩

/-- A delayed writer can create this opening even at an unchanged
contraction version if the update ignores the replacement epoch. -/
public theorem orphan :
    let version := fun i : Nat => if i = 0 then "prior" else "current"
    NoABA version ∧ version 1 = version 7 ∧ version 0 ≠ version 1 ∧
      {exampleGate 4 with observation := true} = exampleGate 5 ∧
      (exampleGate 4).publish 1 true = exampleGate 4 := by
  refine ⟨?_, rfl, by decide, rfl, rfl⟩
  intro i j k h l same
  dsimp only at same ⊢
  split_ifs at * <;> first | rfl | omega | contradiction

private theorem current_open {version : Nat → String} (changed : version 4 ≠ version 3) :
    Openings exampleGate version 1 7 := by
  intro i _ _ off on
  simp only [exampleGate, decide_eq_true_eq, decide_eq_false_iff_not] at off on
  have eq : i = 4 := by omega
  subst i
  exact ⟨3, 4, 2, by decide, le_rfl, changed, by decide, le_rfl, rfl⟩

/-- Reuse of the version observed at zero lets a delayed contraction
match at seven, after a legal opening and time for a launch. -/
public theorem reused_version :
    ∃ version, Openings exampleGate version 1 7 ∧ version 0 = version 7 ∧
      ¬ NoABA version := by
  let ver := fun i : Nat => if i = 4 then "fresh" else "old"
  refine ⟨ver, current_open (by decide), rfl, ?_⟩
  intro aba
  exact (show ver 4 ≠ ver 0 by decide) (aba 0 4 7 (by decide) (by decide) rfl)

/-- A successful write at two cannot guarantee closure until a later
physical deletion at seven. Activation can change the version and reopen
in between without any version reuse. -/
public theorem late_deletion :
    ∃ version, NoABA version ∧ Openings exampleGate version 1 7 ∧
      version 0 = version 2 ∧ version 0 ≠ version 7 ∧
      (exampleGate 2).observation = false ∧ (exampleGate 7).observation = true := by
  let ver := fun i : Nat => if i ≤ 2 then "before" else if i ≤ 3 then "down" else "up"
  refine ⟨ver, ?_, current_open (by decide), rfl, by decide, rfl, rfl⟩
  intro i j k h l same
  unfold ver at *
  split_ifs at * <;> first | rfl | omega | contradiction

end Hydra.Controller.WarmPool.History
