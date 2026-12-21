module

public import HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
public import HydraFoundationProof.WP
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
import all HydraQueue.NamedEvaluationMaterialization.Successor.VisitM

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

open Hydra.WP Std.WP

/-- A confirmed transfer either reused a ticket or accepted one while
active. Both paths completed repair for that same discovered transfer. -/
public theorem confirmed {a : Actions α} {s t : World} (ok : run a s = .ok true t) :
    (∃ u, a.discover s = .ok none u ∧ a.ordinary u = .ok true t) ∨
    ∃ d u v, a.discover s = .ok (some d) u ∧
      (a.selected d u = .ok true v ∨
        ∃ w, a.selected d u = .ok false w ∧ a.active d = true ∧ a.accept d w = .ok true v) ∧
      a.repair d v = .ok () t := by
  apply Triple.of_ok ok
  unfold run runM
  set_option experimental.vcgen true in vcgen
  all_goals try (exfalso; grind)
  · subst_vars
    exact .inr ⟨_, _, _, by assumption, .inl (by assumption), by assumption⟩
  · simp only [Bool.not_eq_true] at *
    subst_vars
    exact .inr ⟨_, _, _, by assumption, .inr ⟨_, by assumption, by assumption, by assumption⟩, by assumption⟩
  · subst_vars
    cases Option.eq_none_iff_forall_ne_some.mpr ‹_›
    exact .inl ⟨_, by assumption, by assumption⟩

/-- Without a ticket the inactive path returns at the read cut. -/
public theorem inactive {a : Actions α} {s u t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (empty : a.selected d u = .ok false t)
    (stale : a.active d = false) : run a s = .ok false t := by
  apply Triple.ok_of
  unfold run runM
  set_option experimental.vcgen true in vcgen <;> simp_all

/-- With a ticket even a terminal transfer uses only repair after the read. -/
public theorem retained {a : Actions α} {s u v t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (seen : a.selected d u = .ok true v)
    (repaired : a.repair d v = .ok () t) : run a s = .ok true t := by
  apply Triple.ok_of
  unfold run runM
  set_option experimental.vcgen true in vcgen <;> simp_all

/-- Translating every callback through a monad homomorphism commutes with
reconciliation. -/
public theorem map_runM {m n : Type → Type} [Monad m] [Monad n]
    (f : ∀ {β}, m β → n β) (h : Cslib.IsMonadHom m n f) (a : Ops m α) :
    f (runM a) = runM (a.map f) := by
  simp only [runM, Ops.map, h.map_bind]
  congr 1; funext opt; rcases opt with _ | d; · rfl
  simp only [h.map_bind]; congr 1; funext seen
  cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_bind, h.map_pure]
  by_cases act : a.active d <;> simp only [act, Bool.false_eq_true, ↓reduceIte, h.map_bind, h.map_pure]
  congr 1; funext accepted; cases accepted <;> simp [h.map_bind, h.map_pure]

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
  congr 1; funext opt; rcases opt with _ | _ | d <;> try rfl
  simp only [ExceptT.run_bind]; congr 1; funext seen; rcases seen with _ | seen <;> try rfl
  cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte, ExceptT.run_bind, ExceptT.run_pure]
  · by_cases act : a.active d <;> simp only [act, Bool.false_eq_true, ↓reduceIte, ExceptT.run_pure, ExceptT.run_bind]
    congr 1; funext accepted; rcases accepted with _ | accepted <;> try rfl
    cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, ExceptT.run_pure, ExceptT.run_bind]
    congr 1; funext rep; cases rep <;> rfl
  · congr 1; funext rep; cases rep <;> rfl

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
  congr 1; funext ⟨opt, u⟩; rcases opt with _ | d
  · rfl
  · simp only [StateT.run_bind]; congr 1; funext ⟨seen, w⟩
    cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure]
    by_cases act : a.active d <;> simp only [act, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, StateT.run_bind]
    congr 1; funext ⟨accepted, v⟩
    cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, StateT.run_bind]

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

public theorem trace_ordinary {α : Type} (ordinary : Bool) (selected active accept : α → Bool)
    (tr : Trace α) :
    (runM (traceOps none ordinary selected active accept)).run tr =
      (ordinary, tr ++ [.discover, .ordinary]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, List.append_assoc]

public theorem trace_retained {α : Type} (d : α) (ordinary : Bool)
    (selected active accept : α → Bool) (h : selected d = true) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr =
      (true, tr ++ [.discover, .selected d, .repair d]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, pure, h, List.append_assoc]

public theorem trace_inactive {α : Type} (d : α) (ordinary : Bool)
    (selected active accept : α → Bool) (hs : selected d = false) (ha : active d = false)
    (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr =
      (false, tr ++ [.discover, .selected d]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, pure, hs, ha]

public theorem trace_accept_refused {α : Type} (d : α) (ordinary : Bool)
    (selected active accept : α → Bool) (hs : selected d = false) (ha : active d = true)
    (hc : accept d = false) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr =
      (false, tr ++ [.discover, .selected d, .accept d]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, pure, hs, ha, hc, List.append_assoc]

public theorem trace_accepted {α : Type} (d : α) (ordinary : Bool)
    (selected active accept : α → Bool) (hs : selected d = false) (ha : active d = true)
    (hc : accept d = true) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr =
      (true, tr ++ [.discover, .selected d, .accept d, .repair d]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, pure, hs, ha, hc, List.append_assoc]

end Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

/-! ### Visit and poll laws -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor

open Hydra.WP Std.WP

/-- Translating every callback of `visitM` through a monad homomorphism
commutes with `visitM`. -/
public theorem map_visitM {m n : Type → Type} [Monad m] [Monad n]
    {Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : VisitOps m Recovered Store Admission Error Matched Confirmed) :
    f (visitM ops) = visitM (ops.map f) := by
  simp only [visitM, VisitOps.map, h.map_bind]
  congr 1; funext optRec
  cases optRec with
  | none => exact h.map_pure VisitResult.skipped
  | some _ =>
    simp only [h.map_bind]; congr 1; funext _; congr 1; funext optAdm
    cases optAdm with
    | none => exact h.map_pure VisitResult.skipped
    | some _ =>
      simp only [h.map_bind]; congr 1; funext cmp
      rcases cmp with reason | _ | _
      · exact h.map_pure (VisitResult.rejected reason)
      · exact h.map_pure VisitResult.deferred
      · simp only [h.map_bind]; congr 1; funext disp
        cases disp <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_pure]

/-- Running `ReaderT` on `visitM` threads the environment uniformly across all
callbacks. -/
public theorem visitM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    (ops : VisitOps (ReaderT ρ m) Recovered Store Admission Error Matched Confirmed) (r : ρ) :
    (visitM ops).run r = visitM (ops.map fun {_} x => x.run r) :=
  map_visitM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Translating every callback of `pollM` through a monad homomorphism commutes
with `pollM`. -/
public theorem map_pollM {m n : Type → Type} [Monad m] [Monad n]
    {Discovery Visit : Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : PollOps m Discovery Visit) :
    f (pollM ops) = pollM (ops.map f) := by
  simp only [pollM, PollOps.map, h.map_bind]
  congr 1; funext optD
  cases optD with
  | none => exact h.map_pure (PollResult.ordinary)
  | some d =>
    simp only [h.map_bind]
    congr 1; funext hasTicket
    cases hasTicket with
    | true =>
      simp only [↓reduceIte, h.map_bind]
      congr 1; funext _
      exact h.map_pure (PollResult.repaired)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases act : ops.active d
      · simp only [act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.map_bind]
        congr 1; funext v
        exact h.map_pure (PollResult.visited v)
      · have act' : ops.active d = false := Bool.eq_false_iff.mpr act
        simp only [act', Bool.not_false, ↓reduceIte, h.map_pure]

/-- Running `ReaderT` on `pollM` threads the environment uniformly across all
callbacks. -/
public theorem pollM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Discovery Visit : Type} (ops : PollOps (ReaderT ρ m) Discovery Visit) (r : ρ) :
    (pollM ops).run r = pollM (ops.map fun {_} x => x.run r) :=
  map_pollM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

section
set_option experimental.vcgen true

/-- If `ops.recover` returns `none`, `visitM` returns `.skipped` immediately. -/
public theorem visitM_ok_skipped_of_recover_none
    {ε Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    {ops : VisitOps (EIO ε) Recovered Store Admission Error Matched Confirmed}
    {s t : World} (h : ops.recover s = .ok none t) :
    visitM ops s = .ok .skipped t := by
  unfold visitM
  rw [EIO.bind_of_ok _ h]
  exact EIO.pure_eq VisitResult.skipped t

/-- Invert a successful `visitM` returning `.matched result` in `EIO`. -/
public theorem visitM_ok_matched
    {ε Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    {ops : VisitOps (EIO ε) Recovered Store Admission Error Matched Confirmed}
    {result : Matched} {s t : World}
    (ok : visitM ops s = .ok (.matched result) t) :
    ∃ rec store admission confirmed a b d f,
      ops.recover s = .ok (some rec) a ∧ ops.reopen rec a = .ok store b ∧
      ops.begin store rec b = .ok (some admission) d ∧
      ops.compare rec d = .ok (.ok (some confirmed)) f ∧
      ops.dispatched store rec f = .ok true t ∧
      result = ops.finish rec admission confirmed := by
  unfold visitM at ok
  obtain ⟨_ | rec, a, hrec, rest⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok rest).1
  obtain ⟨store, b, hreopen, rest⟩ := EIO.bind_ok rest
  obtain ⟨_ | adm, d, hbegin, rest⟩ := EIO.bind_ok rest; · cases (EIO.pure_ok rest).1
  obtain ⟨_ | _ | conf, f, hcmp, rest⟩ := EIO.bind_ok rest
  · cases (EIO.pure_ok rest).1
  · cases (EIO.pure_ok rest).1
  obtain ⟨_ | _, g, hdisp, done⟩ := EIO.bind_ok rest; · cases (EIO.pure_ok done).1
  obtain ⟨hm, rfl⟩ := EIO.pure_ok done
  exact ⟨rec, store, adm, conf, a, b, d, f, hrec, hreopen, hbegin, hcmp, hdisp,
    (VisitResult.matched.inj hm).symm⟩

/-- Invert any successful `pollM` in `EIO` into its four outcome branches. -/
public theorem pollM_ok {ε Discovery Visit : Type}
    {ops : PollOps (EIO ε) Discovery Visit} {result : PollResult Visit}
    {s t : World} (ok : pollM ops s = .ok result t) :
    match result with
    | .ordinary => ops.discover s = .ok none t
    | .repaired => ∃ d a b, ops.discover s = .ok (some d) a ∧
        ops.ticket d a = .ok true b ∧ ops.repair d b = .ok () t
    | .inactive => ∃ d a, ops.discover s = .ok (some d) a ∧
        ops.ticket d a = .ok false t ∧ ops.active d = false
    | .visited v => ∃ d a b, ops.discover s = .ok (some d) a ∧
        ops.ticket d a = .ok false b ∧ ops.active d = true ∧ ops.visit d b = .ok v t := by
  apply Triple.of_ok ok; unfold pollM; vcgen <;> subst_vars <;> dsimp only
  · exact ⟨_, _, _, by assumption, by assumption, by assumption⟩
  · exact ⟨_, _, by assumption, by simp_all, by grind⟩
  · refine ⟨_, _, _, by assumption, ?_, by grind, by assumption⟩
    simp_all
  · cases Option.eq_none_iff_forall_ne_some.mpr (by assumption); exact by assumption

end

end Hydra.Controller.NamedEvaluationMaterialization.Successor
