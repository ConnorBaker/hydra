module

public import HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraFoundationProof.WP
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

end

/-- A confirmed transfer either reused a ticket or accepted one while
active. Both paths completed repair for that same discovered transfer. -/
public theorem confirmed {a : Actions α} {s t : World} (ok : run a s = .ok true t) :
    (∃ u, a.discover s = .ok none u ∧ a.ordinary u = .ok true t) ∨
    ∃ d u v, a.discover s = .ok (some d) u ∧
      (a.selected d u = .ok true v ∨
        ∃ w, a.selected d u = .ok false w ∧ a.active d = true ∧ a.accept d w = .ok true v) ∧
      a.repair d v = .ok () t := by
  unfold run runM at ok
  obtain ⟨_ | d, u, found, ok⟩ := bind_ok.mp ok
  · exact .inl ⟨u, found, ok⟩
  dsimp only at ok
  obtain ⟨ticket, w, seen, ok⟩ := bind_ok.mp ok
  cases ticket
  · cases active : a.active d with
    | false =>
      rw [active] at ok
      have ok : (pure false : IO Bool) w = .ok true t := by
        simp only [Bool.false_eq_true, ↓reduceIte] at ok
        exact ok
      rw [pure_apply] at ok
      cases ok
    | true =>
      simp only [active, Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨_ | _, v, accepted, ok⟩ := bind_ok.mp ok
      · have ok : (pure false : IO Bool) v = .ok true t := ok
        rw [pure_apply] at ok; cases ok
      obtain ⟨_, _, repaired, ok⟩ := bind_ok.mp ok
      rw [pure_apply] at ok
      cases ok
      exact .inr ⟨d, u, v, found, .inr ⟨w, seen, active, accepted⟩, repaired⟩
  · obtain ⟨_, _, repaired, ok⟩ := bind_ok.mp ok
    rw [pure_apply] at ok
    cases ok
    exact .inr ⟨d, u, w, found, .inl seen, repaired⟩

/-- Without a ticket the inactive path returns at the read cut. -/
public theorem inactive {a : Actions α} {s u t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (empty : a.selected d u = .ok false t)
    (stale : a.active d = false) : run a s = .ok false t := by
  unfold run runM
  apply bind_ok.mpr
  refine ⟨_, _, found, ?_⟩
  apply bind_ok.mpr
  refine ⟨_, _, empty, ?_⟩
  simp only [stale, Bool.false_eq_true, ↓reduceIte]
  exact pure_apply false t

/-- With a ticket even a terminal transfer uses only repair after the read. -/
public theorem retained {a : Actions α} {s u v t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (seen : a.selected d u = .ok true v)
    (repaired : a.repair d v = .ok () t) : run a s = .ok true t := by
  unfold run runM
  apply bind_ok.mpr
  refine ⟨_, _, found, ?_⟩
  apply bind_ok.mpr
  refine ⟨_, _, seen, ?_⟩
  apply bind_ok.mpr
  exact ⟨_, _, repaired, pure_apply true t⟩

/-- Translating every callback through a monad homomorphism commutes with
reconciliation. -/
public theorem map_runM {m n : Type → Type} [Monad m] [Monad n]
    (f : ∀ {β}, m β → n β) (h : Cslib.IsMonadHom m n f) (a : Ops m α) :
    f (runM a) = runM (a.map f) := by
  simp only [runM, Ops.map, h.map_bind]
  congr 1
  funext opt
  cases opt with
  | none => rfl
  | some d =>
    simp only [h.map_bind]
    congr 1
    funext seen
    cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases act : a.active d <;> simp only [act, Bool.false_eq_true, ↓reduceIte, h.map_pure, h.map_bind]
      congr 1
      funext accepted
      cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_pure]
      rw [h.map_bind]
      simp only [h.map_pure]
    · rw [h.map_bind]
      simp only [h.map_pure]

/-- Running `ReaderT` on reconciliation applies the environment uniformly to
every callback. -/
public theorem runM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (a : Ops (ReaderT ρ m) α) (r : ρ) :
    (runM a).run r = runM (a.map fun {_} x => x.run r) :=
  map_runM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) a

/-- Characterization of `ExceptT` reconciliation: any failing step aborts
without invoking subsequent callbacks. -/
public theorem runM_exceptT {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (a : Ops (ExceptT ε m) α) :
    (runM a).run = (a.discover.run >>= fun
      | .error e => pure (.error e)
      | .ok none => a.ordinary.run
      | .ok (some d) => (a.selected d).run >>= fun
        | .error e => pure (.error e)
        | .ok true => (a.repair d).run >>= fun
          | .error e => pure (.error e)
          | .ok () => pure (.ok true)
        | .ok false =>
          if a.active d then (a.accept d).run >>= fun
            | .error e => pure (.error e)
            | .ok false => pure (.ok false)
            | .ok true => (a.repair d).run >>= fun
              | .error e => pure (.error e)
              | .ok () => pure (.ok true)
          else pure (.ok false)) := by
  simp only [runM, ExceptT.run_bind]
  congr 1
  funext opt
  cases opt with
  | error e => rfl
  | ok opt =>
    cases opt with
    | none => rfl
    | some d =>
      simp only [ExceptT.run_bind]
      congr 1
      funext seen
      cases seen with
      | error e => rfl
      | ok seen =>
        cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · by_cases act : a.active d <;> simp only [act, Bool.false_eq_true, ↓reduceIte, ExceptT.run_pure, ExceptT.run_bind]
          congr 1
          funext accepted
          cases accepted with
          | error e => rfl
          | ok accepted =>
            cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, ExceptT.run_pure, ExceptT.run_bind]
            congr 1
            funext rep
            cases rep <;> rfl
        · simp only [ExceptT.run_bind, ExceptT.run_pure]
          congr 1
          funext rep
          cases rep <;> rfl

/-- Lifting an underlying effect into `ExceptT` preserves reconciliation. -/
public theorem runM_exceptT_lift {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (a : Ops m α) :
    (runM (a.map (MonadLift.monadLift : ∀ {β}, m β → ExceptT ε m β))).run =
      Except.ok <$> runM a := by
  rw [← map_runM MonadLift.monadLift Cslib.IsMonadHom.monadLift a]
  rfl

/-- Characterization of `StateT` reconciliation threading state strictly in
callback order. -/
public theorem runM_stateT {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (a : Ops (StateT σ m) α) (s : σ) :
    (runM a).run s = (a.discover.run s >>= fun
      | (none, u) => a.ordinary.run u
      | (some d, u) => (a.selected d).run u >>= fun
        | (true, w) => (a.repair d).run w >>= fun ((), t) => pure (true, t)
        | (false, w) =>
          if a.active d then (a.accept d).run w >>= fun
            | (false, v) => pure (false, v)
            | (true, v) => (a.repair d).run v >>= fun ((), t) => pure (true, t)
          else pure (false, w)) := by
  simp only [runM, StateT.run_bind]
  congr 1
  funext ⟨opt, u⟩
  cases opt with
  | none => rfl
  | some d =>
    simp only [StateT.run_bind]
    congr 1
    funext ⟨seen, w⟩
    cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases act : a.active d <;> simp only [act, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, StateT.run_bind]
      congr 1
      funext ⟨accepted, v⟩
      cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, StateT.run_bind]
    · simp only [StateT.run_bind, StateT.run_pure]

/-- Lifting an underlying effect into `StateT` leaves the initial state intact. -/
public theorem runM_stateT_lift {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (a : Ops m α) (s : σ) :
    (runM (a.map (MonadLift.monadLift : ∀ {β}, m β → StateT σ m β))).run s =
      (·, s) <$> runM a := by
  rw [← map_runM MonadLift.monadLift Cslib.IsMonadHom.monadLift a]
  change (runM a >>= fun x => pure (x, s)) = (·, s) <$> runM a
  rw [bind_pure_comp]

/-- Pure trace events for `Reconciliation.runM`. -/
public inductive TraceEvent (α : Type) where
  | discover
  | ordinary
  | selected (transfer : α)
  | accept (transfer : α)
  | repair (transfer : α)
  deriving DecidableEq, Repr

/-- Pure execution trace for `Reconciliation.runM`. -/
public abbrev Trace (α : Type) := List (TraceEvent α)

/-- Pure `StateT Trace Id` instance recording each reconciliation callback. -/
@[expose] public def traceOps {α : Type}
    (discover : Option α) (ordinary : Bool) (selected active accept : α → Bool) :
    Ops (StateT (Trace α) Id) α where
  discover := fun tr => (discover, tr ++ [.discover])
  ordinary := fun tr => (ordinary, tr ++ [.ordinary])
  selected := fun d tr => (selected d, tr ++ [.selected d])
  active := active
  accept := fun d tr => (accept d, tr ++ [.accept d])
  repair := fun d tr => ((), tr ++ [.repair d])

private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

public theorem trace_ordinary {α : Type} (ordinary : Bool) (selected active accept : α → Bool)
    (tr : Trace α) :
    (runM (traceOps none ordinary selected active accept)).run tr =
      (ordinary, tr ++ [.discover, .ordinary]) := by
  rw [runM_stateT]
  simp [traceOps, StateT.run, id_bind, List.append_assoc]

public theorem trace_retained {α : Type} (d : α) (ordinary : Bool)
    (selected active accept : α → Bool) (h : selected d = true) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr =
      (true, tr ++ [.discover, .selected d, .repair d]) := by
  rw [runM_stateT]
  simp [traceOps, StateT.run, id_bind, id_pure, h, List.append_assoc]

public theorem trace_inactive {α : Type} (d : α) (ordinary : Bool)
    (selected active accept : α → Bool) (hs : selected d = false) (ha : active d = false)
    (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr =
      (false, tr ++ [.discover, .selected d]) := by
  rw [runM_stateT]
  simp [traceOps, StateT.run, id_bind, id_pure, hs, ha]

public theorem trace_accept_refused {α : Type} (d : α) (ordinary : Bool)
    (selected active accept : α → Bool) (hs : selected d = false) (ha : active d = true)
    (hc : accept d = false) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr =
      (false, tr ++ [.discover, .selected d, .accept d]) := by
  rw [runM_stateT]
  simp [traceOps, StateT.run, id_bind, id_pure, hs, ha, hc, List.append_assoc]

public theorem trace_accepted {α : Type} (d : α) (ordinary : Bool)
    (selected active accept : α → Bool) (hs : selected d = false) (ha : active d = true)
    (hc : accept d = true) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr =
      (true, tr ++ [.discover, .selected d, .accept d, .repair d]) := by
  rw [runM_stateT]
  simp [traceOps, StateT.run, id_bind, id_pure, hs, ha, hc, List.append_assoc]

end Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation
