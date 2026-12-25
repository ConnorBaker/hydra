module

public import HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation

/-! Polymorphic successor visit and poll orchestration over an arbitrary
effect monad. Dispatch verification, prefix comparison, ticket checking, and
repair stay decoupled in callbacks so adapters preserve their exact SQL/IO
contracts while pure monadic laws verify short-circuiting and ordering. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor

/-- Outcome of a single successor visit across any effect monad. -/
public inductive VisitResult (Matched Error : Type) where
  /-- The held row or dispatch check did not qualify. -/
  | skipped
  /-- A poll returned no further reports before covering the retained prefix. -/
  | deferred
  /-- Prefix comparison failed on a read, mismatch, or early seal. -/
  | rejected (why : Error)
  /-- Successor reproduced the retained prefix and passed the final dispatch check. -/
  | matched (result : Matched)
  deriving DecidableEq, Repr

/-- Effect callbacks for visiting one candidate successor assignment. -/
public structure VisitOps (m : Type → Type)
    (Recovered Store Admission Error Matched : Type)
    (Confirmed : Recovered → Type) where
  /-- Recover and verify the candidate successor receipt and work descriptor. -/
  recover : m (Option Recovered)
  /-- Reopen the reservation store for this candidate. -/
  reopen : Recovered → m Store
  /-- Attempt or replay Start, returning `none` if no longer dispatched. -/
  begin : Store → Recovered → m (Option Admission)
  /-- Compare the successor's initial prefix against the retained open prefix. -/
  compare : (rec : Recovered) → m (Except Error (Option (Confirmed rec)))
  /-- Confirm that the exact charged successor dispatch remains active. -/
  dispatched : Store → Recovered → m Bool
  /-- Construct the matched comparison result from the verified observations. -/
  finish : (rec : Recovered) → Admission → Confirmed rec → Matched

/-- Translate every callback of `VisitOps` along a natural transformation. -/
@[expose] public def VisitOps.map {m n : Type → Type} (f : ∀ {α}, m α → n α)
    {Confirmed : Recovered → Type}
    (ops : VisitOps m Recovered Store Admission Error Matched Confirmed) :
    VisitOps n Recovered Store Admission Error Matched Confirmed where
  recover := f ops.recover
  reopen := fun r => f (ops.reopen r)
  begin := fun s r => f (ops.begin s r)
  compare := fun r => f (ops.compare r)
  dispatched := fun s r => f (ops.dispatched s r)
  finish := ops.finish

/-- Visit one successor candidate: recover, reopen store, check/begin Start,
compare the retained prefix, and recheck dispatch before returning `matched`. -/
@[expose] public def visitM {m : Type → Type} [Monad m]
    {Confirmed : Recovered → Type}
    (ops : VisitOps m Recovered Store Admission Error Matched Confirmed) :
    m (VisitResult Matched Error) := do
  let some rec ← ops.recover | return .skipped
  let store ← ops.reopen rec
  let some admission ← ops.begin store rec | return .skipped
  match ← ops.compare rec with
  | .error reason => return .rejected reason
  | .ok none => return .deferred
  | .ok (some confirmed) =>
    unless ← ops.dispatched store rec do return .skipped
    return .matched (ops.finish rec admission confirmed)

/-- Outcome of a single successor poll turn across any effect monad. -/
public inductive PollResult (Visit : Type) where
  /-- No successor transfer at discovery; run ordinary reconciliation. -/
  | ordinary
  /-- Historical transfer with no live visit or accepted ticket to repair. -/
  | inactive
  /-- Live visit of the pending successor winner. -/
  | visited (result : Visit)
  /-- Confirmed repair of an already accepted selection ticket. -/
  | repaired
  deriving DecidableEq, Repr

/-- Effect callbacks for polling one registered token for successor work. -/
public structure PollOps (m : Type → Type) (Discovery Visit : Type) where
  /-- Discover an existing successor transfer, or `none` if still ordinary. -/
  discover : m (Option Discovery)
  /-- Check whether an accepted selection ticket already exists. -/
  ticket : Discovery → m Bool
  /-- Repair an already accepted ticket without touching live dispatch. -/
  repair : Discovery → m Unit
  /-- Check whether the discovered transfer is still active for a live visit. -/
  active : Discovery → Bool
  /-- Visit the live successor transfer. -/
  visit : Discovery → m Visit

/-- Translate every callback of `PollOps` along a natural transformation. -/
@[expose] public def PollOps.map {m n : Type → Type} (f : ∀ {α}, m α → n α)
    (ops : PollOps m Discovery Visit) : PollOps n Discovery Visit where
  discover := f ops.discover
  ticket := fun d => f (ops.ticket d)
  repair := fun d => f (ops.repair d)
  active := ops.active
  visit := fun d => f (ops.visit d)

/-- Route one discovered successor token: absent discovery returns `.ordinary`,
an accepted ticket repairs without visiting, inactive returns `.inactive`, and
an active transfer visits. -/
@[expose] public def pollM {m : Type → Type} [Monad m]
    (ops : PollOps m Discovery Visit) : m (PollResult Visit) := do
  let some d ← ops.discover | return .ordinary
  if ← ops.ticket d then
    ops.repair d
    return .repaired
  if !ops.active d then return .inactive
  return .visited (← ops.visit d)

/-- Bridge a `PollOps` adapter onto `Successor.Reconciliation.Ops` when `visit`
returns a `Bool` indicating whether a continuation was accepted. -/
@[expose] public def PollOps.toReconciliationOps {m : Type → Type} [Monad m]
    (ops : PollOps m Discovery Bool) (ordinary : m Bool) :
    Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation.Ops m Discovery where
  discover := ops.discover
  ordinary := ordinary
  selected := ops.ticket
  active := ops.active
  accept := ops.visit
  repair := ops.repair

end Hydra.Controller.NamedEvaluationMaterialization.Successor
