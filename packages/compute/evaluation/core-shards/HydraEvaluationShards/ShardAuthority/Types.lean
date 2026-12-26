module

/-!
Mathlib-free, JSON-free polymorphic carriers for evaluation shard authority.

Both the sequential reference authority (`Hydra.Evaluation.ShardAuthority`)
and the persistent controller ledger (`Hydra.Controller.ShardAuthority.Ledger`)
instantiate these carriers.
-/

namespace Hydra.Evaluation.ShardAuthority

universe u₁ u₂ u₃ u₄ u₅

/-- One child may act for one epoch of an obligation. -/
public structure Assignment (Worker : Type u₁) where
  /-- The fence that the child must present. -/
  epoch : Nat
  /-- The child named by the authority. -/
  worker : Worker
  deriving Repr

/-- Exposed decidable equality so cross-module `decide` and `if` reduce. -/
public instance {Worker : Type u₁} [DecidableEq Worker] :
    DecidableEq (Assignment Worker) := fun a b =>
  match a, b with
  | ⟨e₁, w₁⟩, ⟨e₂, w₂⟩ =>
    if he : e₁ = e₂ then
      if hw : w₁ = w₂ then isTrue (by cases he; cases hw; rfl)
      else isFalse (by intro h; cases h; exact hw rfl)
    else isFalse (by intro h; cases h; exact he rfl)

/-- An unresolved scope, including before any child is assigned. -/
public structure Obligation (Scope : Type u₁) (Worker : Type u₂) where
  /-- The scope this obligation still accounts for. -/
  scope : Scope
  /-- The latest assignment fence, initially zero. -/
  epoch : Nat
  /-- The child holding authority, if assigned. -/
  worker : Option Worker

/-- The initial unresolved obligation has no assigned child. -/
@[expose] public def Obligation.waiting {Scope : Type u₁} {Worker : Type u₂} (scope : Scope) :
    Obligation Scope Worker :=
  ⟨scope, 0, none⟩

/-- The obligation currently grants this exact authority. -/
@[expose] public def Obligation.holds {Scope : Type u₁} {Worker : Type u₂}
    (obligation : Obligation Scope Worker) (assignment : Assignment Worker) : Prop :=
  obligation.epoch = assignment.epoch ∧ obligation.worker = some assignment.worker

/-- The exact request bound to an operation identity, parameterized by the
successor container (`Id → Option Scope` in the reference model, `Array _` in
durable ledgers). -/
public inductive CommandOf (Id : Type u₁) (Worker : Type u₂) (Scope : Type u₃)
    (Evidence : Type u₄) (Successors : Type u₅) where
  | claim (id : Id) (expectedEpoch : Nat) (worker : Worker)
  | settle (id : Id) (assignment : Assignment Worker) (covered : Scope) (evidence : Evidence)
      (successors : Successors)
  | abandon (id : Id) (assignment : Assignment Worker)
  deriving DecidableEq, Repr

/-- The result retained for the first exact request, including refusal. -/
public inductive Receipt (Worker : Type u₁) where
  | assigned (assignment : Assignment Worker)
  | settled
  | abandoned
  | refused
  deriving Repr

/-- Exposed decidable equality so cross-module `decide` and `if` reduce. -/
public instance {Worker : Type u₁} [DecidableEq Worker] :
    DecidableEq (Receipt Worker) := fun a b =>
  match a, b with
  | .assigned x, .assigned y =>
    if h : x = y then isTrue (congrArg Receipt.assigned h)
    else isFalse (by intro heq; cases heq; exact h rfl)
  | .settled, .settled => isTrue rfl
  | .abandoned, .abandoned => isTrue rfl
  | .refused, .refused => isTrue rfl
  | .assigned _, .settled | .assigned _, .abandoned | .assigned _, .refused
  | .settled, .assigned _ | .settled, .abandoned | .settled, .refused
  | .abandoned, .assigned _ | .abandoned, .settled | .abandoned, .refused
  | .refused, .assigned _ | .refused, .settled | .refused, .abandoned =>
    isFalse (by intro h; cases h)

/-- A response either gives the historical receipt or reports conflicting reuse. -/
public inductive Reply (Worker : Type u₁) where
  | recorded (receipt : Receipt Worker)
  | conflict
  deriving DecidableEq, Repr

end Hydra.Evaluation.ShardAuthority
