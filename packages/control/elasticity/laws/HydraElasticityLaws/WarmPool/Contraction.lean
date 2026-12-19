module

public import HydraElasticityLaws.WarmPool.History
public import HydraElasticitySession.Protocol.WarmPool
import all HydraElasticitySession.Protocol.WarmPool
import all HydraAuthority.WorkerExecution
import all HydraAuthority.Fencing
import all HydraElasticity.WarmPool
import all HydraElasticityLaws.WarmPool.Verified
import HydraFoundationProof.WP
public import HydraElasticityLaws.Protocol.WarmPool

/-! One claimant, one ordered history. Gate publications, enrollment and
worker events have their own commit points even when callers lose replies.
The provider check concerns desired replicas, before physical deletion. -/

namespace Hydra.Controller.WarmPool.Contraction

open Hydra.WorkerExecution Hydra.Agent History Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem pure_run {α : Type} (a : α) (u : Token) :
    (pure a : IO α) u = .ok a u :=
  Triple.ok_of (Triple.pure a fun _ hu => ⟨rfl, hu⟩)

/-- Even expired idle advice cannot select a close after the demand read
finds a charge and a different serving instance. Keep the set call's
error branch, including a provider write whose reply is lost. -/
public theorem charged_retry {ledger : Ledger} {worker : Worker} {clock : IO Nat}
    {since : Option Idle} {grace now : Nat} {d : Demand} {first : View}
    {i : WorkerInstance} {s u v w : Token} {p : Provider}
    (demand : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now v) (read : p.observe worker.claimant v = .ok first w)
    (charged : d.charged = true) (serving : first.serving = some i)
    (different : d.admitted ≠ some i) :
    reconcile ledger p grace clock worker since s =
      (do
        p.set worker.claimant first.version true
        let fresh ← p.observe worker.claimant
        let some instanceId := fresh.serving | return (none, .warming)
        if fresh.desired && fresh.version != first.version then
          ledger.reopen worker.claimant instanceId
          return (none, .activated)
        return (none, .warming) : IO (Option Idle × Action)) w := by
  unfold reconcile
  have mismatch : (d.admitted == some i) = false := beq_eq_false_iff_ne.mpr different
  refine (EIO.bind_of_ok _ demand).trans ?_
  refine (EIO.bind_of_ok _ tick).trans ?_
  refine (EIO.bind_of_ok _ read).trans ?_
  simp only [charged, Bool.or_true,
    ↓reduceIte, View.ready, serving, Option.isSome_some, Bool.not_true, Bool.false_or,
    mismatch, Bool.and_false, Bool.false_eq_true]
  rfl

/-- The gate command selected after an activation write and its second read. -/
@[expose] public def request (view fresh : View) : Option WorkerInstance :=
  if fresh.desired && fresh.version != view.version then fresh.serving else none

/-- Even an error from reopening occurs after the version and instance
checks. The response does not decide what was sent. -/
public theorem activation {ledger : Ledger} {provider : Provider} {worker : Worker}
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
      match request view fresh with
      | none => .ok (none, .warming) q
      | some i => (ledger.reopen worker.claimant i >>= fun _ => pure (none, Action.activated) : IO _) q := by
  rw [reopen_suffix observed tick read needed activateWorker patch next]
  unfold request
  cases fresh.serving <;> split_ifs <;> rfl

/-- A delayed reopening carries the epoch from the original activation
through the gate commit. The closing writer serializes its own turns. -/
public inductive GateMove (gate : Gate) (version : Nat → String) (close i : Nat) : Prop where
  /-- An unrelated step leaves this claimant’s gate alone. -/
  | unchanged (same : gate (i+1) = gate i)
  /-- A successor can advance the epoch while retaining the binding. -/
  | enroll (owner : Nat) (installed : gate (i+1) = (gate i).install owner)
  /-- A close writes only in the current epoch. -/
  | shut (owner : Nat) (closed : gate (i+1) = (gate i).publish owner false)
  /-- A current writer has no activation crossing its own close. Commands from older writers still test their epoch. -/
  | reopen (owner before ready : Nat) (view fresh : View) (instanceId : WorkerInstance)
      (ordered : before ≤ ready) (seen : ready ≤ i)
      (issued : owner ≤ (gate before).epoch)
      (serial : close ≤ i → owner = (gate close).epoch → close ≤ before)
      (first : view.version = version before) (second : fresh.version = version ready)
      (command : request view fresh = some instanceId)
      (published : gate (i+1) = (gate i).publish owner true)

variable {gate : Gate} {version : Nat → String} {close commit read : Nat}

/-- From the actual enrollment and guarded publication order, derive the
opening condition used by the conditional version argument. -/
public theorem openings (moves : ∀ i < commit, GateMove gate version close i) :
    Openings gate version close commit := by
  have order (a b : Nat) (le : a ≤ b) (last : b ≤ commit) : (gate a).epoch ≤ (gate b).epoch := by
    induction b, le using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      apply (ih (by omega)).trans
      cases moves n last with
      | unchanged same => rw [same]
      | enroll owner installed => rw [installed]; exact Nat.le_max_left ..
      | shut owner closed => rw [closed]; unfold Fencing.State.publish; split <;> exact le_rfl
      | reopen _ _ _ _ _ _ _ _ _ _ _ _ _ pub => rw [pub]; unfold Fencing.State.publish; split <;> exact le_rfl
  intro i lo hi off on
  cases moves i hi with
  | unchanged same => simp [same, off] at on
  | enroll owner installed => simp [installed, Fencing.State.install, off] at on
  | shut owner closed =>
    rw [closed] at on
    unfold Fencing.State.publish at on
    split at on <;> simp [off] at on
  | reopen owner before ready view fresh inst pair seen issued serial first second command pub =>
    unfold request at command
    split at command
    · rename_i sent
      have changed := bne_iff_ne.mp (Bool.and_eq_true_iff.mp sent).2
      refine ⟨before, ready, owner, pair, seen, by rwa [← first, ← second], ?_, order close i lo hi.le, pub⟩
      intro earlier
      exact lt_of_le_of_ne (issued.trans (order _ _ earlier.le (lo.trans hi.le)))
        (fun same => earlier.not_ge (serial lo same))
    · contradiction

/-- Projection of a single assignment. A grant takes the slot even when
the gate is closed. Only settlement from quiescence clears the slot.
Every other event leaves it alone, including logical completion. -/
public inductive SlotMove (enabled : Bool) :
    Option Phase → Bool → Option Phase → Bool → Prop where
  /-- An unrelated event or a replay preserves both observations. -/
  | unchanged (p : Option Phase) (b : Bool) : SlotMove enabled p b p b
  /-- The fresh assignment consumes its reservation. -/
  | grant : SlotMove enabled none false (some .held) true
  /-- Permission issue needs the open gate. All worker actions here preserve the charge. -/
  | worker (p : Phase) (b : Bool) (e : Event Unit)
      (allowed : e = .begin → enabled = true) (other : e ≠ .settle) :
      SlotMove enabled (some p) b (some (p.advance e)) b
  /-- Only a quiescent attempt can release its charge. -/
  | release : SlotMove enabled (some .quiescent) true (some .settled) false

/-- Project away the charge and follow the worker's permission history. -/
public theorem SlotMove.step {enabled b c : Bool} {p q : Option Phase}
    (move : SlotMove enabled p b q c) : Step enabled p q := by
  cases move with
  | unchanged => exact .inl rfl
  | grant => exact .inr (.inl ⟨rfl, rfl⟩)
  | worker p _ e allowed _ => exact .inr (.inr ⟨p, e, rfl, rfl, allowed⟩)
  | release => exact .inr (.inr ⟨.quiescent, .settle, rfl, rfl, by simp⟩)

variable {I : Type} {phase : I → Nat → Option Phase} {held : I → Nat → Bool}

/-- From the initial empty inventory through a finite prefix, the separate
slot bit agrees with permission and execution accounting. In particular,
an unexercised permission still appears in the idle check. -/
public theorem charges (empty : ∀ a, phase a 0 = none ∧ held a 0 = false)
    (moves : ∀ a i, i < commit →
      SlotMove (gate i).observation (phase a i) (held a i) (phase a (i+1)) (held a (i+1))) :
    ∀ a i, i ≤ commit → (held a i = true ↔ ∃ p, phase a i = some p ∧ p.holds) := by
  intro a i
  induction i with
  | zero => simp [(empty a).1, (empty a).2]
  | succ n ih =>
    intro bound
    specialize ih (by omega)
    generalize h : phase a n = p, j : held a n = b at ih
    have move := moves a n bound
    rw [h, j] at move
    generalize phase a (n+1) = q, held a (n+1) = c at move ⊢
    cases move with
    | unchanged => exact ih
    | grant => simp [Phase.holds]
    | release => simp [Phase.holds]
    | worker p b e _ other =>
      cases e <;> cases p <;>
        simp_all [Phase.advance, Phase.start, Phase.holds]

/-- Before the conditional zero commits, every recorded assignment is
quiet. New held grants can exist. The conclusion is uniform over every
intermediate cut, including the effect of a command whose reply was lost. -/
public theorem quiet (ordered : read ≤ close) (last : close ≤ commit)
    (closed : (gate close).observation = false) (idle : ∀ a, held a close = false)
    (matched : version read = version commit) (unique : NoABA version)
    (writers : ∀ i < commit, GateMove gate version close i)
    (empty : ∀ a, phase a 0 = none ∧ held a 0 = false)
    (moves : ∀ a i, i < commit →
      SlotMove (gate i).observation (phase a i) (held a i) (phase a (i+1)) (held a (i+1))) :
    ∀ i, close ≤ i → i ≤ commit → (gate i).observation = false ∧
      ∀ a p, phase a i = some p → ¬ p.outstanding := by
  have opens := openings writers
  intro i lo hi
  refine ⟨closed_until ordered closed matched unique opens i lo hi, fun a =>
    safe (phase := phase a) ordered closed ?_ matched unique opens
      (fun j _ bound => (moves a j bound).step) i lo hi⟩
  intro p found live
  have charged := (charges empty moves a close last).mpr ⟨p, found, live⟩
  rw [idle] at charged
  contradiction

open Hydra.Protocol.WarmPool

/-- Project exactly through receipt of the zero request. The reply is
still outstanding at this endpoint, whether the provider has already
committed, will reject the write or has yet to process it. -/
public theorem before_ack (worker : Worker) (d : Demand) (view : View) (store : Store) :
    let messages := contraction worker d view true
    ∃ final, network.MTr ⟨endpoint messages, store⟩
      ((messages.take 7).map Message.label) final ∧ final.net = endpoint [.acknowledged] := by
  have head : ∀ {m : Message} {tail : List Message} {st : Store},
      network.Tr ⟨endpoint (m :: tail), st⟩ m.label
        ⟨endpoint tail, st[⟨m.roles.2, cell⟩ := m]⟩ := by
    intro m tail st
    exact Hydra.Sessions.Transcript.step_head Message.roles (fun x => by cases x <;> simp [Message.roles])
  exact ⟨_, .stepL head (.stepL head (.stepL head (.stepL head
    (.stepL head (.stepL head (.stepL head .refl)))))), rfl⟩

variable {ledger : Ledger} {provider : Provider} {worker : Worker} {grace : Nat}
    {clock : IO Nat} {since idle : Option Idle} {s t w : Token} {d : Demand} {view : View}

/-- A concrete turn through the successful close, including both idle
tests. Retain the world at which the conditional write starts. -/
public def Closing (ledger : Ledger) (provider : Provider) (grace : Nat) (clock : IO Nat)
    (worker : Worker) (since : Option Idle) (s w : Token) (d : Demand) (view : View) : Prop :=
  ∃ u now c v, ledger.observe worker.claimant s = .ok d u ∧ clock u = .ok now c ∧
    provider.observe worker.claimant c = .ok view v ∧
    ¬ (worker.baseline || d.charged) ∧ ¬ (!view.desired && !d.openForLaunch) ∧
    (sample worker d now since).start + grace ≤ now ∧
    ledger.closeIdle worker.claimant d.generation v = .ok true w

/-- A positive turn has that exact prefix and the matching conditional write. -/
public theorem submitted (ok : reconcile ledger provider grace clock worker since s =
    .ok (idle, .scaledDown) t) :
    ∃ d view w, Closing ledger provider grace clock worker since s w d view ∧
      provider.set worker.claimant view.version false w = .ok () t := by
  obtain ⟨d, now, view, u, c, v, w, observe, tick, inspect, closed, written, _⟩ :=
    scaledDown_trace ok
  refine ⟨d, view, w, ⟨u, now, c, v, observe, tick, inspect, ?_⟩, written⟩
  unfold reconcile at ok
  erw [EIO.bind_of_ok _ observe, EIO.bind_of_ok _ tick, EIO.bind_of_ok _ inspect] at ok
  split at ok
  · split at ok
    · rw [pure_run] at ok
      split at ok <;> cases ok
    · have := activate_result ok
      simp at this
  · rename_i free
    split at ok
    · rw [pure_run] at ok
      cases ok
    · rename_i warm
      dsimp only at ok
      split at ok
      · exact ⟨free, warm, by assumption, closed⟩
      · rw [pure_run] at ok
        cases ok

/-- Stop exactly at the provider effect. A lost response uses the same
guarded request and the provider's error reaches the caller. -/
public theorem Closing.result (turn : Closing ledger provider grace clock worker since s w d view) :
    reconcile ledger provider grace clock worker since s =
      (provider.set worker.claimant view.version false >>= fun _ =>
        pure (none, Action.scaledDown) : IO _) w := by
  obtain ⟨u, now, c, v, observe, tick, inspect, free, warm, expired, closed⟩ := turn
  unfold reconcile
  erw [EIO.bind_of_ok _ observe, EIO.bind_of_ok _ tick, EIO.bind_of_ok _ inspect]
  simp only [free, warm, expired, Bool.false_eq_true, ↓reduceIte]
  unfold contract
  erw [EIO.bind_of_ok _ closed]
  rfl

/-- On a single provider object, every conditional write using a version
from the earlier interval has a mismatched precondition throughout the
later interval. The gap can include calls from several writers. -/
@[expose] public def Separated (version : Nat → String) (first later : Nat) : Prop :=
  ∀ read ≤ first, ∀ commit ≥ later, version read ≠ version commit

/-- Excluding reuse after a change is exactly what makes every observed
version change fence all earlier writes. No ordering of the tokens
themselves, acknowledgment delivery or common ledger is needed. -/
public theorem separated_iff (versions : Nat → String) :
    (∀ first later, first ≤ later → versions first ≠ versions later →
      Separated versions first later) ↔ NoABA versions := by
  constructor
  · intro allChanges i j k ij jk equal
    by_contra changed
    exact allChanges i j ij (Ne.symm changed) i le_rfl k jk equal
  · intro unique first later ordered changed earlier lo commit hi same
    exact changed ((unique earlier first commit lo (ordered.trans hi) same).trans
      (unique earlier later commit (lo.trans ordered) hi same).symm)

/-- Use the old turn's actual version even if its response never arrives.
A later version fence makes that request stale at every subsequent
comparison, regardless of further changes in gate ownership. -/
public theorem Closing.fenced {first later : Nat}
    (turn : Closing ledger provider grace clock worker since s w d view)
    (inspected : version read = view.version) (old : read ≤ first)
    (apart : Separated version first later) :
    reconcile ledger provider grace clock worker since s =
      (provider.set worker.claimant view.version false >>= fun _ =>
        pure (none, Action.scaledDown) : IO _) w ∧
    ∀ commit ≥ later, view.version ≠ version commit :=
  ⟨turn.result, inspected ▸ apart read old⟩

/-- Attribute this request to the provider read, successful close and
version comparison in one history. No delivery of the final answer is
needed for the exclusion interval. -/
public theorem Closing.at_commit (turn : Closing ledger provider grace clock worker since s w d view)
    (ordered : read ≤ close) (last : close ≤ commit)
    (inspected : version read = view.version)
    (closed : (gate close).observation = false) (free : ∀ a, held a close = false)
    (matched : view.version = version commit) (unique : NoABA version)
    (writers : ∀ i < commit, GateMove gate version close i)
    (empty : ∀ a, phase a 0 = none ∧ held a 0 = false)
    (moves : ∀ a i, i < commit →
      SlotMove (gate i).observation (phase a i) (held a i) (phase a (i+1)) (held a (i+1))) :
    reconcile ledger provider grace clock worker since s =
      (provider.set worker.claimant (version commit) false >>= fun _ =>
        pure (none, Action.scaledDown) : IO _) w ∧
    (∀ store : Store, ∃ final, network.MTr ⟨endpoint (contraction worker d view true), store⟩
      (((contraction worker d view true).take 7).map Message.label) final ∧
      final.net = endpoint [.acknowledged]) ∧
    ∀ i, close ≤ i → i ≤ commit → (gate i).observation = false ∧
      ∀ a p, phase a i = some p → ¬ p.outstanding :=
  ⟨by rw [turn.result, matched], before_ack worker d view,
   quiet ordered last closed free (inspected.trans matched) unique writers empty moves⟩

/-- The same epoch can publish an earlier readiness observation after
the close if its turns overlap. The old and current reads differ, yet
the provider version still matches the pending zero request. -/
public theorem unsynchronized :
    let executor : WorkerInstance := ⟨"old", by decide⟩
    let closed : Fencing.State Bool := ⟨2, false⟩
    let versions := fun i : Nat => if i = 0 then "a" else "b"
    let view : View := ⟨versions 0, true, some executor⟩
    let fresh : View := ⟨versions 1, true, some executor⟩
    NoABA versions ∧ versions 2 = versions 7 ∧
    request view fresh = some executor ∧
    (closed.publish 2 true).observation = true ∧
    SlotMove false none false (some .held) true ∧
    SlotMove (closed.publish 2 true).observation (some .held) true (some .pending) true ∧
    SlotMove true (some .pending) true (some .active) true ∧
    (Phase.pending.observeStart false).2.live := by
  refine ⟨?_, rfl, rfl, rfl, .grant, .worker .held true .begin (fun _ => rfl) (by simp),
    .worker .pending true .start (by simp) (by simp), trivial⟩
  intro i j k lo hi eq
  dsimp only at eq ⊢
  split_ifs at * <;> first | rfl | contradiction | omega

end Hydra.Controller.WarmPool.Contraction
