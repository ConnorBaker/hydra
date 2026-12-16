module

public import HydraWebLocal.Jobsets
public import HydraDirect.JobsetDispatch
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO
import all HydraWebLocal.Jobsets
import all HydraDirect.JobsetDispatch

/-! Terminal refusals in the direct worker pool and their typed web observations. -/

namespace Hydra.Controller.JobsetDispatch

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem baseStep {α β} (x : BaseIO α) (k : α → BaseIO β) (s : Token) :
    (x >>= k) s = k (x s).val (x s).state := rfl

private theorem Pool.run_refusal {α} (pool : Pool) (system : String) (work : Worker → IO α)
    (request : String) (s t : Token) (m : String) :
    (∃ e, pool.run system work request s = ⟨.error e, t⟩ ∧ e.failure = .failed m) ↔
      pool.supports system = false ∧ s = t ∧ m = s!"no configured realization worker supports {system}" := by
  unfold Pool.run
  split
  · rename_i yes
    simp only [yes, Bool.true_eq_false, false_and, iff_false, baseStep]
    rintro ⟨e, h, he⟩
    cases hq : ((pool.acquire system request).toBaseIO s).val with
    | error => rw [hq] at h; cases h; cases he
    | ok a =>
      rw [hq] at h
      cases a with
      | cancelled | deferred => cases h; cases he
      | assigned i worker =>
        let u := ((pool.acquire system request).toBaseIO s).state
        let call := tryFinally (work worker).toBaseIO (pool.release i)
        simp only [baseStep] at h
        cases hr : (call u).val <;> rw [hr] at h <;> cases h; cases he
  · rename_i no
    have hp {α} (x : α) : (pure x : BaseIO α) s = ⟨x, s⟩ := rfl
    simp [no, hp, and_assoc]
    intro _
    exact Failure.failed.injEq _ _ |>.to_iff.trans eq_comm

/-- The only terminal refusal is a returned requirement outside this pool's
fixed inventory. It leaves the world token returned by the requirement check. -/
public theorem Pool.dispatch_failed_iff {Id Key Provenance : Type*} (pool : Pool)
    (nix : System.FilePath) (origin : Store.Nix.Client) (storeDir : System.FilePath)
    (observer : Option Store.Realization.Observer) (a : Scheduler.Admission Id Key Provenance) (s t : Token) (m : String) :
    pool.dispatch nix origin storeDir observer a s = .ok (.error (.failed m)) t ↔
      ∃ system, Agent.requiredSystem nix origin storeDir a.job a.selection.output s = .ok system t ∧
        pool.supports system = false ∧ m = s!"no configured realization worker supports {system}" := by
  let x := pool.realize nix origin storeDir a.job a.selection.output observer
  have observation :
      pool.dispatch nix origin storeDir observer a s = .ok (.error (.failed m)) t ↔
      ∃ e, x s = ⟨.error e, t⟩ ∧ e.failure = .failed m := by
    change EST.Out.ok (Except.mapError Error.failure (Except.map Observed.value (x s).val))
      (x s).state = _ ↔ _
    cases x s with
    | mk r u =>
      cases r <;> simp [Except.mapError, Except.map]
      grind
  rw [observation]
  unfold x Pool.realize
  rw [baseStep]
  unfold EIO.toBaseIO
  cases Agent.requiredSystem nix origin storeDir a.job a.selection.output s with
  | error =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨e, h, he⟩
    cases h; cases he
  | ok =>
    simp only [Pool.run_refusal]
    simp [and_assoc, and_comm, and_left_comm]

end Hydra.Controller.JobsetDispatch

namespace Hydra.Web.Jobsets

open Hydra.Controller.JobsetDispatch

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem Runtime.check_ne_failed (r : Runtime) (a : Admission)
    (b : Store.Realization.Bundle) (m : String) :
    r.checkRealization a b ≠ .error (.failed m) := by
  unfold Runtime.checkRealization
  split
  · dsimp only
    split
    · intro h; cases h
    · split <;> intro h <;> cases h
  · intro h; cases h

private theorem Runtime.call_failed (r : Runtime) (a : Admission)
    (call : IO (Except Failure Store.Realization.Bundle)) (s t : Token) (m : String) :
    ((do
      let observed ← call.toBaseIO
      return match observed with
        | .error cause => .error (.unconfirmed cause.toString)
        | .ok outcome => outcome >>= r.checkRealization a) :
      BaseIO (Except Failure (ObservedRealization a))) s = ⟨.error (.failed m), t⟩ ↔
      call s = .ok (.error (.failed m)) t := by
  rw [Hydra.Controller.JobsetDispatch.baseStep]
  unfold EIO.toBaseIO
  cases call s with
  | error => constructor <;> intro h <;> cases h
  | ok v u =>
    cases v with
    | error => constructor <;> intro h <;> cases h <;> rfl
    | ok b =>
      change ST.Out.mk (r.checkRealization a b) u = _ ↔ _
      simp [Runtime.check_ne_failed]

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
  | none => exact r.call_failed a _ s t m
  | some origin =>
    cases h : r.dispatchFrom with
    | none =>
      simp only [reduceCtorEq, false_and, exists_false, iff_false]
      intro bad; cases bad
    | some f =>
      simp only [Option.some.injEq, exists_eq_left']
      exact r.call_failed a (f origin observer a) s t m

private theorem ioBind {α β} {x : IO α} {f : α → IO β} {s t : Token} {b : β} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t :=
  Hydra.EST.bind_ok (x := x) (f := f)

private theorem inventory (workers : Array Worker) (planner : Planner)
    (pool : Pool) (s t : Token) (opened : Pool.openWith workers planner s = .ok pool t) :
    pool.workers = workers := by
  unfold Pool.openWith at opened
  split at opened
  · cases opened
  · simp only [ioBind] at opened
    obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := opened
    cases h
    rfl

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
  unfold Config.runtime at started
  simp only [configured] at started
  split at started
  case isFalse => cases started
  split at started
  case isTrue => cases started
  rw [ioBind] at started
  obtain ⟨pool, _, opened, h⟩ := started
  have hw : pool.workers = workers := by
    cases planner with
    | none => exact inventory workers (pure ∘ Scheduler.Snapshot.planFast) pool _ _ opened
    | some p => exact inventory workers p pool _ _ opened
  cases h
  rw [Runtime.observeBundleFrom_failed_iff]
  cases store <;>
    simp only [Option.getD, Option.some.injEq, exists_eq_left', Pool.dispatch_failed_iff,
      Pool.supports, hw]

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
  unfold Config.runtime at started
  simp only [configured] at started
  split at started
  case isFalse => cases started
  split at started
  case isTrue => cases started
  obtain ⟨pool, _, _, done⟩ := Hydra.EST.bind_ok.mp started
  cases done
  have read := show pool.realize c.tools.nix ⟨c.tools.nixStore, store.getD c.tools.store⟩
      c.tools.storeDir a.job a.selection.output observer s = ⟨.error (.requirementFailed cause), t⟩ from by
    unfold Pool.realize
    rw [Hydra.Controller.JobsetDispatch.baseStep]
    unfold EIO.toBaseIO
    rw [missing]
    rfl
  have dispatch : pool.dispatch c.tools.nix ⟨c.tools.nixStore, store.getD c.tools.store⟩
      c.tools.storeDir observer a s = .ok (.error (.unconfirmed cause.toString)) t := by
    let action := pool.realize c.tools.nix ⟨c.tools.nixStore, store.getD c.tools.store⟩
      c.tools.storeDir a.job a.selection.output observer
    change EST.Out.ok (Except.mapError Error.failure (Except.map Observed.value (action s).val))
      (action s).state = _
    unfold action
    rw [read]
    rfl
  have pureBase {α} (x : α) (u : Token) : (pure x : BaseIO α) u = ⟨x, u⟩ := rfl
  cases store <;> simp only [Option.getD] at dispatch <;>
    simp only [Runtime.observeBundleFrom, Hydra.Controller.JobsetDispatch.baseStep, pureBase,
      EIO.toBaseIO, dispatch] <;> rfl

/-- Two callbacks with identical diagnostics can disagree on whether to
keep recovering. The throwing convenience API erases that distinction. -/
public theorem Runtime.realize_forgets_failure (r : Runtime) (a : Admission) (m : String) (s : Token) :
    let refused := { r with dispatch := fun _ _ => pure (.error (.failed m)) }
    let uncertain := { r with dispatch := fun _ _ => pure (.error (.unconfirmed m)) }
    refused.observeRealization a s = ⟨.error (.failed m), s⟩ ∧
    uncertain.observeRealization a s = ⟨.error (.unconfirmed m), s⟩ ∧
    refused.realize a s = uncertain.realize a s := by
  exact ⟨rfl, rfl, rfl⟩

end Hydra.Web.Jobsets
