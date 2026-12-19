module

/-! Two-phase ticketed delivery and repair over an arbitrary effect monad.
Both workflows stage durable preconditions, resolve or confirm the child key
against the active ticket status, and only finish or mark completion after the
destination confirmation succeeds. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Delivery

/-- Operations for two-phase ticketed first-report delivery. -/
public structure Ops (m : Type → Type)
    (Work Page Item Offer Ticket Key Out : Type) where
  /-- Recover and validate the evaluator grant before reading reports. -/
  prepare : m Work
  /-- Poll for the next selected page, or `none` when still open/unselected. -/
  poll : Work → m (Option Page)
  /-- Classify the observed page into a registration intent. -/
  classify : Page → m Item
  /-- Validate the destination offer(s) against the configured rule. -/
  validate : Item → m Offer
  /-- Reconstruct an open page if an interrupted ticket already exists. -/
  originalPage : Page → Item → m Page
  /-- Compute or verify the checkpoint predecessor ticket. -/
  ticket : Item → Page → m Ticket
  /-- Persist the pending selection ticket before registration. -/
  accept : Ticket → Page → Item → m Unit
  /-- Confirm or allocate the destination realization key. -/
  confirm : Item → m Key
  /-- Consume the pending selection ticket after child registration. -/
  finish : Ticket → Page → Item → m Unit
  /-- Verify exact checkpoint readback before retaining destination state. -/
  verify : Page → m Unit
  /-- Retain the destination enrollment/observation and return the result. -/
  retain : Item → Offer → Key → m Out

/-- Translate every callback of `Delivery.Ops` along a natural transformation. -/
@[expose] public def Ops.map {m n : Type → Type} (f : ∀ {α}, m α → n α)
    (ops : Ops m Work Page Item Offer Ticket Key Out) :
    Ops n Work Page Item Offer Ticket Key Out where
  prepare := f ops.prepare
  poll := fun work => f (ops.poll work)
  classify := fun page => f (ops.classify page)
  validate := fun item => f (ops.validate item)
  originalPage := fun page item => f (ops.originalPage page item)
  ticket := fun item page => f (ops.ticket item page)
  accept := fun ticket page item => f (ops.accept ticket page item)
  confirm := fun item => f (ops.confirm item)
  finish := fun ticket page item => f (ops.finish ticket page item)
  verify := fun page => f (ops.verify page)
  retain := fun item offer key => f (ops.retain item offer key)

/-- Execute two-phase ticketed delivery: stage and accept a selection ticket,
confirm the destination child key, finish the ticket, verify readback, and
retain destination state. -/
@[expose] public def deliverM {m : Type → Type} [Monad m]
    (ops : Ops m Work Page Item Offer Ticket Key Out) : m (Option Out) := do
  let work ← ops.prepare
  let some page ← ops.poll work | return none
  let item ← ops.classify page
  let offer ← ops.validate item
  let page ← ops.originalPage page item
  let ticket ← ops.ticket item page
  ops.accept ticket page item
  let key ← ops.confirm item
  ops.finish ticket page item
  ops.verify page
  let out ← ops.retain item offer key
  return some out

namespace Repair

/-- Whether durable repair still has an uncompleted ticket or already has a
completed delivery receipt. -/
public inductive Status (Pending Completed : Type) where
  | pending (ticket : Pending)
  | completed (receipt : Completed)
  deriving DecidableEq, Repr

/-- Operations for two-phase ticketed repair. -/
public structure Ops (m : Type → Type)
    (Staged Pending Completed Key Out : Type) where
  /-- Recover and validate durable state and determine pending vs completed stage. -/
  stage : m (Staged × Status Pending Completed)
  /-- Confirm or allocate the destination key for a pending ticket. -/
  confirm : Staged → Pending → m Key
  /-- Verify the existing destination key against a completed receipt. -/
  reuse : Staged → Completed → m Key
  /-- Verify or retain destination state; `pending = true` iff not yet completed. -/
  deliver : Staged → Key → Bool → m Out
  /-- Record completion after a pending delivery finishes. -/
  complete : Staged → Key → m Unit

/-- Translate every callback of `Repair.Ops` along a natural transformation. -/
@[expose] public def Ops.map {m n : Type → Type} (f : ∀ {α}, m α → n α)
    (ops : Ops m Staged Pending Completed Key Out) :
    Ops n Staged Pending Completed Key Out where
  stage := f ops.stage
  confirm := fun staged ticket => f (ops.confirm staged ticket)
  reuse := fun staged receipt => f (ops.reuse staged receipt)
  deliver := fun staged key pending => f (ops.deliver staged key pending)
  complete := fun staged key => f (ops.complete staged key)

/-- Execute two-phase ticketed repair: stage durable state, confirm a pending
ticket or reuse a completed receipt, run destination delivery, and mark
completion only on the pending path. -/
@[expose] public def repairM {m : Type → Type} [Monad m]
    (ops : Ops m Staged Pending Completed Key Out) : m Out := do
  let (staged, status) ← ops.stage
  let (key, pending) ← match status with
    | .pending ticket =>
      let key ← ops.confirm staged ticket
      pure (key, true)
    | .completed receipt =>
      let key ← ops.reuse staged receipt
      pure (key, false)
  let out ← ops.deliver staged key pending
  if pending then ops.complete staged key
  return out

end Repair

end Hydra.Controller.NamedEvaluationMaterialization.Delivery
