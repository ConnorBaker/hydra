module

public import HydraQueue.NamedEvaluationMaterialization.Delivery
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all HydraQueue.NamedEvaluationMaterialization.Delivery

namespace Hydra.Controller.NamedEvaluationMaterialization.Delivery

/-- Translating every delivery callback through a monad homomorphism commutes
with `deliverM`. -/
public theorem map_deliverM {m n : Type → Type} [Monad m] [Monad n]
    {Work Page Item Offer Ticket Key Out : Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : Ops m Work Page Item Offer Ticket Key Out) :
    f (deliverM ops) = deliverM (ops.map f) := by
  simp only [deliverM, Ops.map, h.map_bind]
  congr 1; funext work
  congr 1; funext opt
  cases opt with
  | none => exact h.map_pure none
  | some page =>
    simp only [h.map_bind]
    congr 1; funext item
    congr 1; funext offer
    congr 1; funext origPage
    congr 1; funext ticket
    congr 1; funext _
    congr 1; funext key
    congr 1; funext _
    congr 1; funext _
    congr 1; funext out
    exact h.map_pure (some out)

/-- Running `ReaderT` on `deliverM` applies the environment uniformly across all
callbacks. -/
public theorem deliverM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Work Page Item Offer Ticket Key Out : Type}
    (ops : Ops (ReaderT ρ m) Work Page Item Offer Ticket Key Out) (r : ρ) :
    (deliverM ops).run r = deliverM (ops.map fun {_} x => x.run r) :=
  map_deliverM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Lifting an underlying monadic delivery into `StateT` leaves state untouched. -/
public theorem deliverM_stateT_lift {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Work Page Item Offer Ticket Key Out : Type}
    (ops : Ops m Work Page Item Offer Ticket Key Out) (s : σ) :
    (deliverM (ops.map (MonadLift.monadLift : ∀ {α}, m α → StateT σ m α))).run s =
      (·, s) <$> deliverM ops := by
  rw [← map_deliverM MonadLift.monadLift Cslib.IsMonadHom.monadLift ops]
  change (deliverM ops >>= fun x => pure (x, s)) = (·, s) <$> deliverM ops
  rw [bind_pure_comp]

/-- Pure trace events for `deliverM`. -/
public inductive DeliveryEvent where
  | prepare
  | poll
  | classify
  | validate
  | originalPage
  | ticket
  | accept
  | confirm
  | finish
  | verify
  | retain
  deriving DecidableEq, Repr

/-- Pure execution trace for `deliverM`. -/
public abbrev DeliveryTrace := List DeliveryEvent

/-- Pure `StateT DeliveryTrace Id` instance recording each delivery step. -/
@[expose] public def traceOps {Work Page Item Offer Ticket Key Out : Type}
    (work : Work) (poll : Work → Option Page) (classify : Page → Item)
    (validate : Item → Offer) (originalPage : Page → Item → Page)
    (ticket : Item → Page → Ticket) (confirm : Item → Key)
    (retain : Item → Offer → Key → Out) :
    Ops (StateT DeliveryTrace Id) Work Page Item Offer Ticket Key Out where
  prepare := fun tr => (work, tr ++ [.prepare])
  poll := fun w tr => (poll w, tr ++ [.poll])
  classify := fun p tr => (classify p, tr ++ [.classify])
  validate := fun i tr => (validate i, tr ++ [.validate])
  originalPage := fun p i tr => (originalPage p i, tr ++ [.originalPage])
  ticket := fun i p tr => (ticket i p, tr ++ [.ticket])
  accept := fun _ _ _ tr => ((), tr ++ [.accept])
  confirm := fun i tr => (confirm i, tr ++ [.confirm])
  finish := fun _ _ _ tr => ((), tr ++ [.finish])
  verify := fun _ tr => ((), tr ++ [.verify])
  retain := fun i o k tr => (retain i o k, tr ++ [.retain])

private theorem stateT_id_bind {σ α β : Type} (x : StateT σ Id α) (f : α → StateT σ Id β)
    (s : σ) : (x >>= f) s = f (x s).1 (x s).2 := rfl

private theorem stateT_id_map {σ α β : Type} (g : α → β) (x : StateT σ Id α) (s : σ) :
    (g <$> x) s = (g (x s).1, (x s).2) := rfl

private theorem exceptT_stateT_bind {ε σ α β : Type}
    (x : ExceptT ε (StateT σ Id) α) (f : α → ExceptT ε (StateT σ Id) β) (s : σ) :
    (x >>= f).run s = match x.run s with
      | (.ok a, u) => (f a).run u
      | (.error e, u) => (.error e, u) := by
  change (x.run >>= fun | .ok a => (f a).run | .error e => pure (.error e)) s = _
  rw [stateT_id_bind]
  cases hx : x.run s with
  | mk res u => cases res <;> rfl

private theorem exceptT_run_map_stateT {ε σ α : Type} (x : StateT σ Id α) (s : σ) :
    (ExceptT.lift x : ExceptT ε (StateT σ Id) α).run s = (.ok (x s).1, (x s).2) := rfl

/-- When `poll` returns `none`, `deliverM` returns `none` without invoking
any downstream classification, ticket, confirmation, or retention callback. -/
public theorem trace_idle {Work Page Item Offer Ticket Key Out : Type}
    (work : Work) (classify : Page → Item) (validate : Item → Offer)
    (originalPage : Page → Item → Page) (ticket : Item → Page → Ticket)
    (confirm : Item → Key) (retain : Item → Offer → Key → Out)
    (tr : DeliveryTrace) :
    (deliverM (traceOps work (fun _ => none) classify validate originalPage ticket confirm retain)).run tr =
      (none, tr ++ [.prepare, .poll]) := by
  simp [deliverM, traceOps, StateT.run, stateT_id_bind, List.append_assoc]
  rfl

/-- On a ready page, `deliverM` executes `accept` before `confirm`, `confirm`
before `finish`, `finish` before `verify`, and `verify` before `retain`. -/
public theorem trace_ordered {Work Page Item Offer Ticket Key Out : Type}
    (work : Work) (page : Page) (classify : Page → Item) (validate : Item → Offer)
    (originalPage : Page → Item → Page) (ticket : Item → Page → Ticket)
    (confirm : Item → Key) (retain : Item → Offer → Key → Out)
    (tr : DeliveryTrace) :
    let item := classify page
    let offer := validate item
    let key := confirm item
    (deliverM (traceOps work (fun _ => some page) classify validate originalPage ticket confirm retain)).run tr =
      (some (retain item offer key),
        tr ++ [.prepare, .poll, .classify, .validate, .originalPage, .ticket,
          .accept, .confirm, .finish, .verify, .retain]) := by
  simp [deliverM, traceOps, StateT.run, stateT_id_bind, stateT_id_map, List.append_assoc]

/-- If `confirm` fails in `ExceptT`, `accept` has already been recorded while
`finish`, `verify`, and `retain` never run. -/
public theorem trace_confirm_error {Work Page Item Offer Ticket Key Out : Type}
    (work : Work) (page : Page) (classify : Page → Item) (validate : Item → Offer)
    (originalPage : Page → Item → Page) (ticket : Item → Page → Ticket)
    (confirm : Item → Key) (retain : Item → Offer → Key → Out)
    (err : String) (tr : DeliveryTrace) :
    let base := traceOps work (fun _ => some page) classify validate originalPage ticket
      confirm retain
    let ops : Ops (ExceptT String (StateT DeliveryTrace Id)) Work Page Item Offer Ticket Key Out :=
      { (base.map MonadLift.monadLift) with confirm := fun _ => ExceptT.mk (fun s => (.error err, s)) }
    (deliverM ops).run.run tr =
      (.error err, tr ++ [.prepare, .poll, .classify, .validate, .originalPage, .ticket, .accept]) := by
  unfold deliverM
  simp only [Ops.map, traceOps, MonadLift.monadLift, StateT.run, ExceptT.mk,
    exceptT_stateT_bind, exceptT_run_map_stateT]
  simp [ExceptT.run, List.append_assoc]

namespace Repair

/-- Translating every repair callback through a monad homomorphism commutes
with `repairM`. -/
public theorem map_repairM {m n : Type → Type} [Monad m] [Monad n]
    {Staged Pending Completed Key Out : Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : Ops m Staged Pending Completed Key Out) :
    f (repairM ops) = repairM (ops.map f) := by
  simp only [repairM, Ops.map, h.map_bind]
  congr 1; funext ⟨staged, status⟩
  dsimp only
  cases status with
  | pending ticket =>
    simp only [h.map_bind, h.map_pure]
    congr 1; funext key
    congr 1; funext ⟨key', pending'⟩
    congr 1; funext out
    cases pending' <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_bind, h.map_pure]
  | completed receipt =>
    simp only [h.map_bind, h.map_pure]
    congr 1; funext key
    congr 1; funext ⟨key', pending'⟩
    congr 1; funext out
    cases pending' <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_bind, h.map_pure]

/-- Running `ReaderT` on `repairM` threads the environment uniformly across all
callbacks. -/
public theorem repairM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Staged Pending Completed Key Out : Type}
    (ops : Ops (ReaderT ρ m) Staged Pending Completed Key Out) (r : ρ) :
    (repairM ops).run r = repairM (ops.map fun {_} x => x.run r) :=
  map_repairM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Lifting an underlying monadic repair into `ExceptT` preserves outcomes. -/
public theorem repairM_exceptT_lift {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Staged Pending Completed Key Out : Type}
    (ops : Ops m Staged Pending Completed Key Out) :
    (repairM (ops.map (MonadLift.monadLift : ∀ {α}, m α → ExceptT ε m α))).run =
      Except.ok <$> repairM ops := by
  rw [← map_repairM MonadLift.monadLift Cslib.IsMonadHom.monadLift ops]
  rfl

/-- Pure trace events for `repairM`. -/
public inductive RepairEvent where
  | stage
  | confirm
  | reuse
  | deliver (pending : Bool)
  | complete
  deriving DecidableEq, Repr

/-- Pure execution trace for `repairM`. -/
public abbrev RepairTrace := List RepairEvent

/-- Pure `StateT RepairTrace Id` instance recording each repair step. -/
@[expose] public def traceRepairOps {Staged Pending Completed Key Out : Type}
    (staged : Staged) (status : Status Pending Completed)
    (confirm : Staged → Pending → Key) (reuse : Staged → Completed → Key)
    (deliver : Staged → Key → Bool → Out) :
    Ops (StateT RepairTrace Id) Staged Pending Completed Key Out where
  stage := fun tr => ((staged, status), tr ++ [.stage])
  confirm := fun s p tr => (confirm s p, tr ++ [.confirm])
  reuse := fun s c tr => (reuse s c, tr ++ [.reuse])
  deliver := fun s k p tr => (deliver s k p, tr ++ [.deliver p])
  complete := fun _ _ tr => ((), tr ++ [.complete])

/-- A pending repair confirms the child key, delivers with `pending = true`,
and marks completion last without invoking `reuse`. -/
public theorem trace_pending {Staged Pending Completed Key Out : Type}
    (staged : Staged) (ticket : Pending)
    (confirm : Staged → Pending → Key) (reuse : Staged → Completed → Key)
    (deliver : Staged → Key → Bool → Out) (tr : RepairTrace) :
    (repairM (traceRepairOps staged (.pending ticket) confirm reuse deliver)).run tr =
      (deliver staged (confirm staged ticket) true,
        tr ++ [.stage, .confirm, .deliver true, .complete]) := by
  simp [repairM, traceRepairOps, StateT.run, stateT_id_bind, stateT_id_map, List.append_assoc]

/-- A completed repair reuses the existing child key and delivers with
`pending = false`, never invoking `confirm` or `complete`. -/
public theorem trace_completed {Staged Pending Completed Key Out : Type}
    (staged : Staged) (receipt : Completed)
    (confirm : Staged → Pending → Key) (reuse : Staged → Completed → Key)
    (deliver : Staged → Key → Bool → Out) (tr : RepairTrace) :
    (repairM (traceRepairOps staged (.completed receipt) confirm reuse deliver)).run tr =
      (deliver staged (reuse staged receipt) false,
        tr ++ [.stage, .reuse, .deliver false]) := by
  simp [repairM, traceRepairOps, StateT.run, stateT_id_bind, List.append_assoc]

/-- A failing `confirm` in `ExceptT` prevents `deliver` and `complete` from running. -/
public theorem trace_confirm_error {Staged Pending Completed Key Out : Type}
    (staged : Staged) (ticket : Pending)
    (confirm : Staged → Pending → Key) (reuse : Staged → Completed → Key)
    (deliver : Staged → Key → Bool → Out) (err : String) (tr : RepairTrace) :
    let ops : Ops (ExceptT String (StateT RepairTrace Id)) Staged Pending Completed Key Out :=
      { ((traceRepairOps staged (.pending ticket) confirm reuse deliver).map
          MonadLift.monadLift) with
        confirm := fun _ _ => ExceptT.mk (fun s => (.error err, s)) }
    (repairM ops).run.run tr = (.error err, tr ++ [.stage]) := by
  simp [repairM, Ops.map, traceRepairOps, ExceptT.run_bind, ExceptT.lift, ExceptT.mk,
    MonadLift.monadLift, StateT.run, stateT_id_bind]
  rfl

end Repair

end Hydra.Controller.NamedEvaluationMaterialization.Delivery
