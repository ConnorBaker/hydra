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

private theorem Pool.run_refusal {α} (pool : Pool) (system : String) (work : Worker → IO α)
    (request : String) (s t : Token) (m : String) :
    (∃ e, pool.run system work request s = ⟨.error e, t⟩ ∧ e.failure = .failed m) ↔
      pool.supports system = false ∧ s = t ∧ m = s!"no configured realization worker supports {system}" := by
  unfold Pool.run
  split
  · rename_i yes
    simp only [yes, Bool.true_eq_false, false_and, iff_false]
    rintro ⟨e, h, he⟩
    apply Triple.of_BaseIO h
    vcgen <;> grind [Error.failure]
  · rename_i no
    simp only [no, true_and]
    constructor
    · rintro ⟨e, h, he⟩
      apply Triple.of_BaseIO h
      vcgen <;> grind [Error.failure]
    · rintro ⟨rfl, rfl⟩
      refine ⟨.noEligibleWorker system, ?_, rfl⟩
      apply Triple.BaseIO_of
      vcgen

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
    constructor
    · intro h
      apply Triple.of_ok h
      vcgen
      subst_vars
      cases ‹Except Error (Observed Store.Realization.Bundle)› with
      | ok _ => simp [Except.mapError, Except.map] at *
      | error e =>
        simp only [Except.map, Except.mapError, Except.error.injEq] at *
        exact ⟨e, ‹_›, ‹_›⟩
    · rintro ⟨e, h, he⟩
      apply Triple.ok_of
      vcgen
      · rename_i obs _ hobs
        rw [h] at hobs
        obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj hobs
        simp [Except.mapError, Except.map, he]
      · rename_i obs _ hobs
        rw [h] at hobs
        obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj hobs
        rfl
  rw [observation]
  constructor
  · rintro ⟨e, h, he⟩
    apply Triple.of_BaseIO h
    unfold Pool.realize
    vcgen
    · subst_vars
      obtain ⟨hsup, rfl, hm⟩ := (Pool.run_refusal pool _ _ _ _ _ m).mp
        ⟨_, ‹pool.run _ _ _ _ = _›, he⟩
      exact ⟨_, ‹Agent.requiredSystem _ _ _ _ _ s = _›, hsup, hm⟩
    · grind [Error.failure]
  · rintro ⟨system, hreq, hsup, rfl⟩
    refine ⟨.noEligibleWorker system, ?_, rfl⟩
    apply Triple.BaseIO_of
    unfold Pool.realize
    vcgen
    · rename_i sys u hreq' _ _ hrun
      rw [hreq] at hreq'
      obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hreq'
      have hrun' : pool.run system
          (fun worker => Agent.realizeFrom nix origin ⟨origin.executable, worker.store⟩ storeDir a.job
            a.selection.output observer)
          s!"{a.job.drvPath}^{a.selection.output}" t =
          .mk (.error (.noEligibleWorker system)) t := by
        unfold Pool.run
        simp only [hsup, Bool.false_eq_true, ↓reduceIte]
        apply Triple.BaseIO_of
        vcgen
      rw [hrun'] at hrun
      exact (ST.Out.mk.inj hrun).1.symm
    · rename_i sys u hreq' _ _ hrun
      rw [hreq] at hreq'
      obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hreq'
      have hrun' : pool.run system
          (fun worker => Agent.realizeFrom nix origin ⟨origin.executable, worker.store⟩ storeDir a.job
            a.selection.output observer)
          s!"{a.job.drvPath}^{a.selection.output}" t =
          .mk (.error (.noEligibleWorker system)) t := by
        unfold Pool.run
        simp only [hsup, Bool.false_eq_true, ↓reduceIte]
        apply Triple.BaseIO_of
        vcgen
      rw [hrun'] at hrun
      exact (ST.Out.mk.inj hrun).2.symm
    · rename_i err u hreq'
      rw [hreq] at hreq'
      cases hreq'
    · rename_i err u hreq'
      rw [hreq] at hreq'
      cases hreq'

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
  constructor
  · intro h
    apply Triple.of_BaseIO h
    vcgen
    · subst_vars
      rename_i outcome u hcall heq
      cases outcome with
      | error f =>
        change Except.error f = .error (.failed m) at heq
        cases heq
        exact hcall
      | ok b =>
        exfalso
        exact Runtime.check_ne_failed r a b m heq
    · subst_vars; rename_i heq; cases heq
  · intro h
    apply Triple.BaseIO_of
    vcgen
    · rename_i v u hcall; rw [h] at hcall; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hcall; rfl
    · rename_i v u hcall; rw [h] at hcall; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hcall; rfl
    · rename_i err u hcall; rw [h] at hcall; cases hcall
    · rename_i err u hcall; rw [h] at hcall; cases hcall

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
  | none =>
    simp only [pure_bind]
    exact r.call_failed a (r.dispatch observer a) s t m
  | some origin =>
    cases h : r.dispatchFrom with
    | none =>
      simp only [reduceCtorEq, false_and, exists_false, iff_false]
      intro bad
      apply Triple.of_BaseIO bad
      vcgen
      grind
    | some f =>
      simp only [Option.some.injEq, exists_eq_left', pure_bind]
      exact r.call_failed a (f origin observer a) s t m

private theorem inventory (workers : Array Worker) (planner : Planner)
    (pool : Pool) (s t : Token) (opened : Pool.openWith workers planner s = .ok pool t) :
    pool.workers = workers := by
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
      (h : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  unfold Pool.openWith at opened
  dsimp only at opened
  split at opened
  · exfalso; apply Triple.of_ok opened; vcgen
  · obtain ⟨_, _, _, opened⟩ := step opened
    obtain ⟨_, _, _, opened⟩ := step opened
    obtain ⟨_, _, _, opened⟩ := step opened
    apply Triple.of_ok opened
    vcgen
    subst_vars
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
  case isFalse => exfalso; apply Triple.of_ok started; vcgen
  split at started
  case isTrue => exfalso; apply Triple.of_ok started; vcgen
  have hpool : ∃ pool, planner.elim (Pool.open workers) (Pool.openWith workers) u = .ok pool v ∧
      r.dispatch = pool.dispatch c.tools.nix ⟨c.tools.nixStore, c.tools.store⟩ c.tools.storeDir ∧
      r.dispatchFrom = some (fun origin => pool.dispatch c.tools.nix ⟨c.tools.nixStore, origin⟩ c.tools.storeDir) := by
    apply Triple.of_ok started
    vcgen
    subst_vars
    exact ⟨_, ‹_›, rfl, rfl⟩
  obtain ⟨pool, opened, hdisp, hdispFrom⟩ := hpool
  have hw : pool.workers = workers := by
    cases planner with
    | none => exact inventory workers (pure ∘ Scheduler.Snapshot.planFast) pool _ _ opened
    | some p => exact inventory workers p pool _ _ opened
  rw [Runtime.observeBundleFrom_failed_iff]
  cases store with
  | none =>
    rw [hdisp]
    simp only [Option.getD, Pool.dispatch_failed_iff, Pool.supports, hw]
  | some origin =>
    rw [hdispFrom]
    simp only [Option.getD, Option.some.injEq, exists_eq_left', Pool.dispatch_failed_iff, Pool.supports, hw]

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
  case isFalse => exfalso; apply Triple.of_ok started; vcgen
  split at started
  case isTrue => exfalso; apply Triple.of_ok started; vcgen
  have hpool : ∃ pool : Pool,
      r.dispatch = pool.dispatch c.tools.nix ⟨c.tools.nixStore, c.tools.store⟩ c.tools.storeDir ∧
      r.dispatchFrom = some (fun origin => pool.dispatch c.tools.nix ⟨c.tools.nixStore, origin⟩ c.tools.storeDir) := by
    apply Triple.of_ok started
    vcgen
    subst_vars
    exact ⟨_, rfl, rfl⟩
  obtain ⟨pool, hdisp, hdispFrom⟩ := hpool
  have read : pool.realize c.tools.nix ⟨c.tools.nixStore, store.getD c.tools.store⟩
      c.tools.storeDir a.job a.selection.output observer s = ⟨.error (.requirementFailed cause), t⟩ := by
    apply Triple.BaseIO_of
    unfold Pool.realize
    vcgen <;> grind
  have dispatch : pool.dispatch c.tools.nix ⟨c.tools.nixStore, store.getD c.tools.store⟩
      c.tools.storeDir observer a s = .ok (.error (.unconfirmed cause.toString)) t := by
    apply Triple.ok_of
    unfold Pool.dispatch
    vcgen
    · rename_i obs _ hobs; rw [read] at hobs; cases hobs; rfl
    · rename_i obs _ hobs; rw [read] at hobs; cases hobs; rfl
  unfold Runtime.observeBundleFrom
  cases store with
  | none =>
    simp only [Option.getD] at dispatch
    rw [hdisp]
    apply Triple.BaseIO_of
    vcgen
    · rename_i obs _ hcall; rw [dispatch] at hcall; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hcall; rfl
    · rename_i obs _ hcall; rw [dispatch] at hcall; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hcall; rfl
    · rename_i err _ hcall; rw [dispatch] at hcall; cases hcall
    · rename_i err _ hcall; rw [dispatch] at hcall; cases hcall
  | some origin =>
    simp only [Option.getD] at dispatch
    rw [hdispFrom]
    apply Triple.BaseIO_of
    vcgen
    · rename_i obs _ hcall; rw [dispatch] at hcall; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hcall; rfl
    · rename_i obs _ hcall; rw [dispatch] at hcall; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hcall; rfl
    · rename_i err _ hcall; rw [dispatch] at hcall; cases hcall
    · rename_i err _ hcall; rw [dispatch] at hcall; cases hcall

/-- Two callbacks with identical diagnostics can disagree on whether to
keep recovering. The throwing convenience API erases that distinction. -/
public theorem Runtime.realize_forgets_failure (r : Runtime) (a : Admission) (m : String) (s : Token) :
    let refused := { r with dispatch := fun _ _ => pure (.error (.failed m)) }
    let uncertain := { r with dispatch := fun _ _ => pure (.error (.unconfirmed m)) }
    refused.observeRealization a s = ⟨.error (.failed m), s⟩ ∧
    uncertain.observeRealization a s = ⟨.error (.unconfirmed m), s⟩ ∧
    refused.realize a s = uncertain.realize a s := by
  have h1 : ({ r with dispatch := fun _ _ => pure (.error (.failed m)) } : Runtime).observeRealization a s =
      ⟨.error (.failed m), s⟩ := by
    apply Triple.BaseIO_of
    unfold Runtime.observeRealization Runtime.observeBundle Runtime.observeBundleFrom
    vcgen; rfl
  have h2 : ({ r with dispatch := fun _ _ => pure (.error (.unconfirmed m)) } : Runtime).observeRealization a s =
      ⟨.error (.unconfirmed m), s⟩ := by
    apply Triple.BaseIO_of
    unfold Runtime.observeRealization Runtime.observeBundle Runtime.observeBundleFrom
    vcgen; rfl
  refine ⟨h1, h2, ?_⟩
  have hr1 : ({ r with dispatch := fun _ _ => pure (.error (.failed m)) } : Runtime).realize a s =
      .error (IO.userError m) s := by
    apply Triple.error_of
    unfold Runtime.realize
    vcgen <;> grind [Failure.message]
  have hr2 : ({ r with dispatch := fun _ _ => pure (.error (.unconfirmed m)) } : Runtime).realize a s =
      .error (IO.userError m) s := by
    apply Triple.error_of
    unfold Runtime.realize
    vcgen <;> grind [Failure.message]
  exact hr1.trans hr2.symm

end

end Hydra.Web.Jobsets
