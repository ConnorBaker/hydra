module

public import HydraFoundationAlgebras.FencedCell
public import Mathlib.Logic.Relation

/-!
# Promotion of a journal authority

One coordination scope has an active writer and a prefix protected by the
observation contract. Protect the relevant command prefix before authorizing
an external acknowledgement or exposing the state represented by a read. A reply
that is already in flight keeps that protection through promotion. A protected
read can expose a write whose own reply was lost.

A promotion installs a newer writer only after its applied journal extends the
protected prefix. A read must come from the active epoch and include that
prefix. An authorized append can extend a writer's journal before the
additional history is protected. Promotion can discard such a suffix.

The scope and the epoch guard are logical. A storage adapter must enforce the
guard at the committing resource, retain covered prefixes, and establish
which snapshots have applied those prefixes. Durable receipt of journal bytes
alone supplies no read observation. External publication has its own fence.
-/

namespace Hydra.AuthorityPromotion

open Hydra.Semantics.FencedCell (Cell)

/-- One active journal and the prefix the service promises to preserve. -/
public structure State (Entry : Type*) where
  /-- The active epoch and the journal it interprets. -/
  writer : Cell (List Entry)
  /-- The journal prefix that covers the protected observations. -/
  protectedLog : List Entry
  /-- The active journal includes every protected position. -/
  covers : protectedLog <+: writer.observation

namespace State

variable {Entry : Type*}

/-- An authoritative read uses the active epoch and an applied snapshot
between the observation watermark and the active journal. -/
@[expose] public def CanServe (state : State Entry) (epoch : Nat) (snapshot : List Entry) : Prop :=
  epoch = state.writer.epoch ∧ state.protectedLog <+: snapshot ∧ snapshot <+: state.writer.observation

/-- Activation requires a newer epoch and an applied journal that includes
the existing observation watermark. -/
@[expose] public def CanPromote (state : State Entry) (candidate : Cell (List Entry)) : Prop :=
  state.writer.epoch < candidate.epoch ∧ state.protectedLog <+: candidate.observation

/-- Add the batch using the same atomic epoch check as guarded publication.
Acknowledgement, if promised, also requires protection of the relevant prefix. -/
public def append (state : State Entry) (epoch : Nat) (batch : List Entry) : State Entry :=
  { writer := state.writer.publish epoch (state.writer.observation ++ batch)
    protectedLog := state.protectedLog
    covers := by
      by_cases authorized : epoch = state.writer.epoch
      · simpa [Cell.publish, authorized] using
          state.covers.trans (List.prefix_append state.writer.observation batch)
      · simpa [Cell.publish, authorized] using state.covers }

/-- Protect an applied observation from the active epoch before exposing it.
The watermark covers every earlier exposed prefix as well. -/
@[expose] public def protect (state : State Entry) (epoch : Nat) (snapshot : List Entry)
    (allowed : state.CanServe epoch snapshot) : State Entry :=
  ⟨state.writer, snapshot, allowed.2.2⟩

/-- Switch the active writer, preserving the already protected observations.
The candidate may take a different continuation beyond the protected prefix. -/
@[expose] public def promote (state : State Entry) (candidate : Cell (List Entry))
    (allowed : state.CanPromote candidate) : State Entry :=
  ⟨candidate, state.protectedLog, allowed.2⟩

/-- A write from a revoked epoch leaves the logical authority unchanged. -/
public theorem append_stale (state : State Entry) {epoch : Nat} (older : epoch < state.writer.epoch)
    (batch : List Entry) : state.append epoch batch = state := by
  cases state
  simp [append, Cell.publish, Nat.ne_of_lt older]

/-- State transitions of the observable journal authority. An adapter must
interpret admission of a writer, a commit, and its observation in this order. -/
public inductive Step : State Entry → State Entry → Prop where
  /-- Attempt to append under the given writer epoch. -/
  | append (state : State Entry) (epoch : Nat) (batch : List Entry) :
      Step state (state.append epoch batch)
  /-- Protect an applied snapshot that an authoritative action can expose. -/
  | protect (state : State Entry) (epoch : Nat) (snapshot : List Entry)
      (allowed : state.CanServe epoch snapshot) : Step state (state.protect epoch snapshot allowed)
  /-- Make an eligible candidate the active writer. -/
  | promote (state : State Entry) (candidate : Cell (List Entry))
      (allowed : state.CanPromote candidate) : Step state (state.promote candidate allowed)

private theorem Step.preserves {before after : State Entry} (step : Step before after) :
    before.writer.epoch ≤ after.writer.epoch ∧ before.protectedLog <+: after.protectedLog := by
  cases step with
  | append epoch _ =>
      refine ⟨?_, List.prefix_rfl⟩
      unfold State.append Cell.publish
      split <;> exact Nat.le_refl _
  | protect _ _ allowed => exact ⟨Nat.le_refl _, allowed.2.1⟩
  | promote _ allowed => exact ⟨Nat.le_of_lt allowed.1, List.prefix_rfl⟩

/-- Every finite history preserves the protected observation order and advances
the writer epoch monotonically, including across repeated promotions. -/
public theorem preserves_of_steps {before after : State Entry}
    (history : Relation.ReflTransGen Step before after) :
    before.writer.epoch ≤ after.writer.epoch ∧ before.protectedLog <+: after.protectedLog := by
  induction history with
  | refl => exact ⟨Nat.le_refl _, List.prefix_rfl⟩
  | tail _ step ih =>
      exact ⟨Nat.le_trans ih.1 step.preserves.1, ih.2.trans step.preserves.2⟩

/-- An authoritative view in any later state covers the earlier watermark. -/
public theorem served_prefix_of_steps {before after : State Entry}
    (history : Relation.ReflTransGen Step before after)
    {epoch : Nat} {snapshot : List Entry} (served : after.CanServe epoch snapshot) :
    before.protectedLog <+: snapshot :=
  (preserves_of_steps history).2.trans served.2.1

/-- After promotion, a delayed append from the replaced writer is inert at any
later authority state. Its old epoch cannot serve an authoritative read either. -/
public theorem old_epoch_fenced {before after : State Entry}
    {candidate : Cell (List Entry)} (admitted : before.CanPromote candidate)
    (history : Relation.ReflTransGen Step (before.promote candidate admitted) after)
    (batch delayedSnapshot : List Entry) :
    after.append before.writer.epoch batch = after ∧
      ¬ after.CanServe before.writer.epoch delayedSnapshot := by
  have older : before.writer.epoch < after.writer.epoch :=
    Nat.lt_of_lt_of_le admitted.1 (preserves_of_steps history).1
  exact ⟨after.append_stale older batch, fun served => (Nat.ne_of_lt older) served.1⟩

end State

/-- A concrete transition system whose projection refines `State.Step`
monotonically, enabling reusable failover-replay proofs without repeating
induction over `Relation.ReflTransGen`. -/
public structure MonotoneProjection (Concrete : Type*) (Entry : Type*) where
  /-- Project concrete state to its observable journal authority. -/
  project : Concrete → State Entry
  /-- Transition relation on concrete states. -/
  step : Concrete → Concrete → Prop
  /-- Every concrete step advances the projected authority by zero or more valid steps. -/
  refines : ∀ {before after}, step before after →
    Relation.ReflTransGen State.Step (project before) (project after)

namespace MonotoneProjection

variable {Concrete Entry : Type*} (m : MonotoneProjection Concrete Entry)

/-- Transport any finite concrete history through the projection. -/
public theorem project_steps {before after : Concrete}
    (history : Relation.ReflTransGen m.step before after) :
    Relation.ReflTransGen State.Step (m.project before) (m.project after) := by
  induction history with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (m.refines h)

/-- Concrete histories preserve writer-epoch monotonicity and the protected prefix. -/
public theorem preserves_of_steps {before after : Concrete}
    (history : Relation.ReflTransGen m.step before after) :
    (m.project before).writer.epoch ≤ (m.project after).writer.epoch ∧
      (m.project before).protectedLog <+: (m.project after).protectedLog :=
  State.preserves_of_steps (m.project_steps history)

/-- An authoritative view in any projected later state covers the earlier watermark. -/
public theorem served_prefix_of_steps {before after : Concrete}
    (history : Relation.ReflTransGen m.step before after)
    {epoch : Nat} {snapshot : List Entry} (served : (m.project after).CanServe epoch snapshot) :
    (m.project before).protectedLog <+: snapshot :=
  State.served_prefix_of_steps (m.project_steps history) served

end MonotoneProjection

/-- A transition of `State Entry` additionally constrained by a step guard `allowed`. -/
public structure ConstrainedStep {Entry : Type*}
    (allowed : State Entry → State Entry → Prop) (before after : State Entry) : Prop where
  /-- The underlying transition of `State Entry`. -/
  step : State.Step before after
  /-- The additional protocol guard satisfied by this transition. -/
  ok : allowed before after

namespace ConstrainedStep

variable {Entry : Type*} {allowed : State Entry → State Entry → Prop}

/-- Forgetting the guard gives a `MonotoneProjection` onto `State.Step`. -/
@[expose] public def projection (allowed : State Entry → State Entry → Prop) :
    MonotoneProjection (State Entry) Entry :=
  ⟨id, ConstrainedStep allowed, fun h => .single h.step⟩

/-- Forget the guard along a sequence of constrained steps. -/
public theorem toSteps {before after : State Entry}
    (history : Relation.ReflTransGen (ConstrainedStep allowed) before after) :
    Relation.ReflTransGen State.Step before after :=
  (projection allowed).project_steps history

/-- Constrained steps preserve epoch monotonicity and protected-log prefixes. -/
public theorem preserves_of_steps {before after : State Entry}
    (history : Relation.ReflTransGen (ConstrainedStep allowed) before after) :
    before.writer.epoch ≤ after.writer.epoch ∧ before.protectedLog <+: after.protectedLog :=
  (projection allowed).preserves_of_steps history

/-- Any snapshot servable after constrained steps extends the earlier protected log. -/
public theorem served_prefix_of_steps {before after : State Entry}
    (history : Relation.ReflTransGen (ConstrainedStep allowed) before after)
    {epoch : Nat} {snapshot : List Entry} (served : after.CanServe epoch snapshot) :
    before.protectedLog <+: snapshot :=
  (projection allowed).served_prefix_of_steps history served

end ConstrainedStep

end Hydra.AuthorityPromotion
