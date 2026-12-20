module

public import HydraWebLocal.Jobsets
public import HydraDirect.JobsetDispatch
import HydraFoundationProof.WP
import all HydraWebLocal.Jobsets
import all HydraDirect.JobsetDispatch
public import HydraWebLocalLaws.Jobsets

/-! Terminal refusals in the direct worker pool and their typed web observations. -/

namespace Hydra.Controller.JobsetDispatch

open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem exceptT_base_lift_bind {ε α β : Type} (x : BaseIO α)
    (k : α → ExceptT ε BaseIO β) (s : Token) :
    ((liftM x : ExceptT ε BaseIO α) >>= k).run s = (k (x s).val).run (x s).state := by
  change ((ExceptT.lift x : ExceptT ε BaseIO α) >>= k).run s = _
  rw [ExceptT.run_bind, BaseIO.bind_eq, ExceptT.run_lift, BaseIO.map_eq]

private theorem exceptT_base_throw_bind {ε α β : Type} (e : ε)
    (k : α → ExceptT ε BaseIO β) (s : Token) :
    ((throw e : ExceptT ε BaseIO α) >>= k).run s = ⟨.error e, s⟩ := by
  rw [ExceptT.run_bind, ExceptT.run_throw, BaseIO.bind_eq, BaseIO.pure_eq]
  exact BaseIO.pure_eq _ s

private theorem exceptT_base_pure_bind {ε α β : Type} (a : α)
    (k : α → ExceptT ε BaseIO β) (s : Token) :
    ((pure a : ExceptT ε BaseIO α) >>= k).run s = (k a).run s := by
  rw [ExceptT.run_bind, ExceptT.run_pure, BaseIO.bind_eq, BaseIO.pure_eq]

private theorem Pool.run_refusal {α} (pool : Pool) (system : String) (work : Worker → IO α)
    (request : String) (s t : Token) (m : String) :
    (∃ e, pool.run system work request s = ⟨.error e, t⟩ ∧ e.failure = .failed m) ↔
      pool.supports system = false ∧ s = t ∧ m = s!"no configured realization worker supports {system}" := by
  by_cases hsup : pool.supports system
  · simp only [hsup, Bool.true_eq_false, false_and, iff_false]
    rintro ⟨e, h, he⟩
    unfold Pool.run at h
    simp only [hsup, ↓reduceIte, exceptT_base_lift_bind] at h
    split at h
    · rw [exceptT_base_throw_bind] at h; cases h; cases he
    · rw [exceptT_base_throw_bind] at h; cases h; cases he
    · rw [exceptT_base_throw_bind] at h; cases h; cases he
    · rw [exceptT_base_pure_bind, exceptT_base_lift_bind] at h
      split at h
      · rw [ExceptT.run_throw, BaseIO.pure_eq] at h; cases h; cases he
      · rw [ExceptT.run_pure, BaseIO.pure_eq] at h; cases h
  · have hfalse : pool.supports system = false := Bool.eq_false_iff.mpr hsup
    simp only [hfalse, true_and]
    · constructor
      · rintro ⟨_, h, he⟩
        unfold Pool.run at h
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, exceptT_base_throw_bind] at h
        cases h; cases he; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨.noEligibleWorker system, ?_, rfl⟩
        unfold Pool.run
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, exceptT_base_throw_bind]

private theorem Pool.realize_eq (pool : Pool) (nix : System.FilePath) (origin : Store.Nix.Client)
    (storeDir : System.FilePath) (job : Evaluator.Iets.Job) (output : String)
    (observer : Option Store.Realization.Observer) (s : Token) :
    pool.realize nix origin storeDir job output observer s =
      match Agent.requiredSystem nix origin storeDir job output s with
      | .error cause u => ⟨.error (.requirementFailed cause), u⟩
      | .ok system u =>
        pool.run system (request := s!"{job.drvPath}^{output}") (fun worker =>
          Agent.realizeFrom nix origin { origin with store := worker.store } storeDir job output observer) u := by
  unfold Pool.realize
  rw [exceptT_base_lift_bind, EIO.toBaseIO_eq]
  cases Agent.requiredSystem nix origin storeDir job output s with
  | error _ _ => rw [exceptT_base_throw_bind]
  | ok _ _ => rw [exceptT_base_pure_bind]; rfl

/-- The only terminal refusal is a returned requirement outside this pool's
fixed inventory. It leaves the world token returned by the requirement check. -/
public theorem Pool.dispatch_failed_iff {Id Key Provenance : Type*} (pool : Pool)
    (nix : System.FilePath) (origin : Store.Nix.Client) (storeDir : System.FilePath)
    (observer : Option Store.Realization.Observer) (a : Scheduler.Admission Id Key Provenance) (s t : Token) (m : String) :
    pool.dispatch nix origin storeDir observer a s = .ok (.error (.failed m)) t ↔
      ∃ system, Agent.requiredSystem nix origin storeDir a.job a.selection.output s = .ok system t ∧
        pool.supports system = false ∧ m = s!"no configured realization worker supports {system}" := by
  have observation :
      pool.dispatch nix origin storeDir observer a s = .ok (.error (.failed m)) t ↔
      ∃ e, pool.realize nix origin storeDir a.job a.selection.output observer s = ⟨.error e, t⟩ ∧
        e.failure = .failed m := by
    unfold Pool.dispatch
    rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.pure_ok_iff]
    cases h : pool.realize nix origin storeDir a.job a.selection.output observer s with
    | mk obs u =>
      cases obs with
      | ok _ => simp [Except.map, Except.mapError]
      | error e =>
        simp only [Except.map, Except.mapError, Except.error.injEq, ST.Out.mk.injEq]
        exact ⟨fun ⟨he, rfl⟩ => ⟨e, ⟨rfl, rfl⟩, he⟩, fun ⟨e', ⟨he', hu⟩, hm⟩ => ⟨he'.symm ▸ hm, hu⟩⟩
  rw [observation, Pool.realize_eq]
  cases hreq : Agent.requiredSystem nix origin storeDir a.job a.selection.output s with
  | error cause u =>
    constructor
    · rintro ⟨_, h, he⟩; cases h; cases he
    · rintro ⟨_, h, _⟩; cases h
  | ok system u =>
    simp only [Pool.run_refusal]
    exact ⟨fun ⟨hsup, rfl, hm⟩ => ⟨system, rfl, hsup, hm⟩,
      fun ⟨_, h, hsup, hm⟩ => by obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj h; exact ⟨hsup, rfl, hm⟩⟩

end

end Hydra.Controller.JobsetDispatch

namespace Hydra.Web.Jobsets

open Hydra.Controller.JobsetDispatch
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem Runtime.check_ne_failed (r : Runtime) (a : Admission)
    (b : Store.Realization.Bundle) (m : String) :
    r.checkRealization a b ≠ .error (.failed m) := by
  unfold Runtime.checkRealization
  intro h
  split at h
  · dsimp only at h; repeat' (split at h <;> try cases h)
  · cases h

private theorem Runtime.call_error_of {r : Runtime} {a : Admission}
    {call : IO (Except Failure Store.Realization.Bundle)} {f : Failure} {s t : Token}
    (h : call s = .ok (.error f) t) :
    ((do
      let observed ← call.toBaseIO
      return match observed with
        | .error cause => .error (.unconfirmed cause.toString)
        | .ok outcome => outcome >>= r.checkRealization a) :
      BaseIO (Except Failure (ObservedRealization a))) s = ⟨.error f, t⟩ := by
  rw [BaseIO.bind_of_mk _ (EIO.toBaseIO_eq_ok.mpr h), BaseIO.pure_eq]; rfl

private theorem Runtime.call_failed (r : Runtime) (a : Admission)
    (call : IO (Except Failure Store.Realization.Bundle)) (s t : Token) (m : String) :
    ((do
      let observed ← call.toBaseIO
      return match observed with
        | .error cause => .error (.unconfirmed cause.toString)
        | .ok outcome => outcome >>= r.checkRealization a) :
      BaseIO (Except Failure (ObservedRealization a))) s = ⟨.error (.failed m), t⟩ ↔
      call s = .ok (.error (.failed m)) t := by
  rw [BaseIO.bind_eq, EIO.toBaseIO_eq, BaseIO.pure_eq]
  cases call s with
  | error cause u => simp
  | ok outcome u =>
    cases outcome with
    | error f => simp [Bind.bind, Except.bind, eq_comm]
    | ok b => simp [Bind.bind, Except.bind, Runtime.check_ne_failed]

/-- A typed refusal comes exactly from the selected callback. Unavailable
staging, IO exceptions and inconsistent success bundles cannot create one. -/
public theorem Runtime.observeBundleFrom_failed_iff (r : Runtime) (a : Admission)
    (store : Option String) (observer : Option Store.Realization.Observer) (s t : Token) (m : String) :
    r.observeBundleFrom store a observer s = ⟨.error (.failed m), t⟩ ↔
      match store with
      | none => r.dispatch observer a s = .ok (.error (.failed m)) t
      | some origin => ∃ f, r.dispatchFrom = some f ∧ f origin observer a s = .ok (.error (.failed m)) t := by
  unfold Runtime.observeBundleFrom
  cases store with
  | none => simp only [pure_bind]; exact r.call_failed a (r.dispatch observer a) s t m
  | some origin =>
    cases h : r.dispatchFrom with
    | none => simp [BaseIO.pure_eq]
    | some f => simp only [Option.some.injEq, exists_eq_left', pure_bind]; exact r.call_failed a (f origin observer a) s t m

private theorem inventory (workers : Array Worker) (planner : Planner)
    (pool : Pool) (s t : Token) (opened : Pool.openWith workers planner s = .ok pool t) :
    pool.workers = workers := by
  unfold Pool.openWith at opened; dsimp only at opened
  split at opened
  · exact (EIO.throw_bind_ok_absurd opened).elim
  · obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
    obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
    obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
    apply Triple.of_ok opened; vcgen; subst_vars; rfl

private theorem runtime_pools (c : Config) (processes : Option Evaluator.Iets.Processes)
    (planner : Option Planner) (workers : Array Worker) (configured : c.workers = some workers)
    (r : Runtime) (u v : Token) (started : c.runtime processes planner u = .ok r v) :
    ∃ pool, planner.elim (Pool.open workers) (Pool.openWith workers) u = .ok pool v ∧
      r.dispatch = pool.dispatch c.tools.nix ⟨c.tools.nixStore, c.tools.store⟩ c.tools.storeDir ∧
      r.dispatchFrom = some (fun origin => pool.dispatch c.tools.nix ⟨c.tools.nixStore, origin⟩ c.tools.storeDir) := by
  unfold Config.runtime at started; simp only [configured] at started
  split at started
  case isFalse => exfalso; apply Triple.of_ok started; vcgen
  split at started
  case isTrue => exfalso; apply Triple.of_ok started; vcgen
  apply Triple.of_ok started; vcgen; subst_vars; exact ⟨_, ‹_›, rfl, rfl⟩

/-- Any configured direct inventory uses that inventory's support declarations
for the requirement read at the selected origin, including an explicit store. -/
public theorem Config.runtime_failed_iff (c : Config) (processes : Option Evaluator.Iets.Processes)
    (planner : Option Planner) (workers : Array Worker) (configured : c.workers = some workers)
    (r : Runtime) (u v : Token) (started : c.runtime processes planner u = .ok r v)
    (a : Admission) (store : Option String) (observer : Option Store.Realization.Observer) (s t : Token) (m : String) :
    r.observeBundleFrom store a observer s = ⟨.error (.failed m), t⟩ ↔
      ∃ system, Agent.requiredSystem c.tools.nix ⟨c.tools.nixStore, store.getD c.tools.store⟩
          c.tools.storeDir a.job a.selection.output s = .ok system t ∧
        workers.any (·.systems.contains system) = false ∧
        m = s!"no configured realization worker supports {system}" := by
  obtain ⟨pool, opened, hdisp, hdispFrom⟩ := runtime_pools c processes planner workers configured r u v started
  have hw : pool.workers = workers := by cases planner <;> exact inventory workers _ pool _ _ opened
  rw [Runtime.observeBundleFrom_failed_iff]
  cases store with
  | none => rw [hdisp]; simp only [Option.getD, Pool.dispatch_failed_iff, Pool.supports, hw]
  | some _ => rw [hdispFrom]; simp only [Option.getD, Option.some.injEq, exists_eq_left', Pool.dispatch_failed_iff, Pool.supports, hw]

/-- An unavailable requirement at the selected origin reaches the caller
as an unconfirmed observation with the original diagnostic and world. -/
public theorem Config.requirement_error (c : Config) (processes : Option Evaluator.Iets.Processes)
    (planner : Option Planner) (workers : Array Worker) (configured : c.workers = some workers)
    (r : Runtime) (u v : Token) (started : c.runtime processes planner u = .ok r v)
    (a : Admission) (store : Option String) (observer : Option Store.Realization.Observer)
    (s t : Token) (cause : IO.Error)
    (missing : Agent.requiredSystem c.tools.nix ⟨c.tools.nixStore, store.getD c.tools.store⟩
      c.tools.storeDir a.job a.selection.output s = .error cause t) :
    r.observeBundleFrom store a observer s = ⟨.error (.unconfirmed cause.toString), t⟩ := by
  obtain ⟨pool, _, hdisp, hdispFrom⟩ := runtime_pools c processes planner workers configured r u v started
  have dispatch : pool.dispatch c.tools.nix ⟨c.tools.nixStore, store.getD c.tools.store⟩
      c.tools.storeDir observer a s = .ok (.error (.unconfirmed cause.toString)) t := by
    unfold Pool.dispatch
    rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), Pool.realize_eq, missing, EIO.pure_eq]
    rfl
  unfold Runtime.observeBundleFrom
  cases store <;> simp only [Option.getD] at dispatch
  · rw [hdisp]; simp only [pure_bind]; exact Runtime.call_error_of dispatch
  · rw [hdispFrom]; simp only [pure_bind]; exact Runtime.call_error_of dispatch

/-- Two callbacks with identical diagnostics can disagree on whether to
keep recovering. The throwing convenience API erases that distinction. -/
public theorem Runtime.realize_forgets_failure (r : Runtime) (a : Admission) (m : String) (s : Token) :
    let refused := { r with dispatch := fun _ _ => pure (.error (.failed m)) }
    let uncertain := { r with dispatch := fun _ _ => pure (.error (.unconfirmed m)) }
    refused.observeRealization a s = ⟨.error (.failed m), s⟩ ∧
    uncertain.observeRealization a s = ⟨.error (.unconfirmed m), s⟩ ∧
    refused.realize a s = uncertain.realize a s := by
  have obs (f : Failure) : ({ r with dispatch := fun _ _ => pure (.error f) } : Runtime).observeRealization a s =
      ⟨.error f, s⟩ := by
    apply Triple.BaseIO_of
    unfold Runtime.observeRealization Runtime.observeBundle Runtime.observeBundleFrom
    vcgen; rfl
  have rlz (f : Failure) (hf : f.message = m) :
      ({ r with dispatch := fun _ _ => pure (.error f) } : Runtime).realize a s =
        .error (IO.userError m) s := by
    unfold Runtime.realize
    rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), obs f]
    dsimp only
    rw [hf, EIO.throw_eq]
  exact ⟨obs (.failed m), obs (.unconfirmed m), (rlz (.failed m) rfl).trans (rlz (.unconfirmed m) rfl).symm⟩

end

end Hydra.Web.Jobsets
