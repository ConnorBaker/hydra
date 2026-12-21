module

public import HydraPlacement.Snapshot
public import HydraWebLocal.Jobsets
public import HydraWeb.Jobsets.Gateway
public import HydraDirect.JobsetDispatch
public import HydraFoundationProof.WP
public import HydraWebLocalLaws.Jobsets
import all HydraWeb.Jobsets.Gateway
import all HydraWebLocal.Jobsets
import all HydraDirect.JobsetDispatch

/-! What a client can observe through the process-local jobset interpreter,
including terminal refusals in the direct worker pool and their typed web observations. -/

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
    split at h <;> try (rw [exceptT_base_throw_bind] at h; cases h; cases he)
    rw [exceptT_base_pure_bind, exceptT_base_lift_bind] at h
    split at h
    · rw [ExceptT.run_throw, BaseIO.pure_eq] at h; cases h; cases he
    · rw [ExceptT.run_pure, BaseIO.pure_eq] at h; cases h
  · have hfalse : pool.supports system = false := Bool.eq_false_iff.mpr hsup
    simp only [hfalse, true_and]
    constructor
    · rintro ⟨_, h, he⟩
      unfold Pool.run at h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, exceptT_base_throw_bind] at h
      cases h; cases he; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨.noEligibleWorker system, by
        unfold Pool.run; simp only [hfalse, Bool.false_eq_true, ↓reduceIte, exceptT_base_throw_bind], rfl⟩

private theorem Pool.realize_eq (pool : Pool) (nix : System.FilePath) (origin : Store.Nix.Client)
    (storeDir : System.FilePath) (job : Evaluator.Iets.Job) (output : String)
    (observer : Option Store.Realization.Observer) (s : Token) :
    pool.realize nix origin storeDir job output observer s =
      match Agent.requiredSystem nix origin storeDir job output s with
      | .error cause u => ⟨.error (.requirementFailed cause), u⟩
      | .ok system u =>
        pool.run system (request := s!"{job.drvPath}^{output}") (fun worker =>
          Agent.realizeFrom nix origin { origin with store := worker.store } storeDir job output observer) u := by
  unfold Pool.realize; rw [exceptT_base_lift_bind, EIO.toBaseIO_eq]
  cases Agent.requiredSystem nix origin storeDir job output s with
  | error => rw [exceptT_base_throw_bind]
  | ok => rw [exceptT_base_pure_bind]; rfl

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
    cases pool.realize nix origin storeDir a.job a.selection.output observer s with
    | mk obs u => cases obs with
      | ok => simp [Except.map, Except.mapError]
      | error e =>
        simp only [Except.map, Except.mapError, Except.error.injEq, ST.Out.mk.injEq]
        exact ⟨fun ⟨he, rfl⟩ => ⟨e, ⟨rfl, rfl⟩, he⟩, fun ⟨_, ⟨he', hu⟩, hm⟩ => ⟨he'.symm ▸ hm, hu⟩⟩
  rw [observation, Pool.realize_eq]
  cases Agent.requiredSystem nix origin storeDir a.job a.selection.output s with
  | error =>
    constructor
    · rintro ⟨_, h, he⟩; cases h; cases he
    · rintro ⟨_, h, _⟩; cases h
  | ok system =>
    simp only [Pool.run_refusal]
    exact ⟨fun ⟨hsup, rfl, hm⟩ => ⟨system, rfl, hsup, hm⟩,
      fun ⟨_, h, hsup, hm⟩ => by obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj h; exact ⟨hsup, rfl, hm⟩⟩

end

end Hydra.Controller.JobsetDispatch

namespace Hydra.Web.Jobsets

open Hydra.Controller.JobsetDispatch (Pool Planner Worker)
open Hydra.Controller.JobsetDispatch
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A service wrapper dropping durable trigger IDs at the service boundary.
It preserves the jobset, force bit, listings, history and exact run reads. -/
public def forgetTriggerId (service : Service) : Service :=
  {service with trigger := fun p n force _ => service.trigger p n force none}

section
set_option experimental.vcgen true

private theorem openWith_view {jobsets : Array Jobset} {runtime : Runtime}
    {reader : Option LogReader} {progress : Option ProgressDispatch} {service : Service} {s t : World}
    (opened : openWith jobsets runtime reader progress s = .ok service t) :
    forgetTriggerId service = service ∧
    service.operations = (do return {
      mode := .local, topology := runtime.topology
      machines := ← runtime.machines, jobsets := ← service.list }) := by
  apply Triple.of_ok opened; unfold openWith openLocal; vcgen <;> subst_vars <;> rfl

/-- For arbitrary evaluation and realization effects, opening the local
interpreter already makes trigger IDs unobservable by the service. -/
public theorem openWith_forgets {jobsets : Array Jobset} {runtime : Runtime}
    {reader : Option LogReader} {progress : Option ProgressDispatch} {service : Service} {s t : World}
    (opened : openWith jobsets runtime reader progress s = .ok service t) :
    forgetTriggerId service = service :=
  (openWith_view opened).1

/-- A local operations read preserves the supplied topology, including its
absence. Machine counters precede the listing, with no shared cut assumed. -/
public theorem openWith_operations {jobsets : Array Jobset} {runtime : Runtime}
    {reader : Option LogReader} {progress : Option ProgressDispatch} {service : Service} {s t a b : World} {status : Jobset.Operations}
    (opened : openWith jobsets runtime reader progress s = .ok service t)
    (read : service.operations a = .ok status b) :
    status.mode = .local ∧ status.topology = runtime.topology ∧
      ∃ u, runtime.machines a = ⟨status.machines, u⟩ ∧ service.list u = .ok status.jobsets b := by
  rw [(openWith_view opened).2] at read
  apply Triple.of_ok read; vcgen <;> subst_vars <;> first | rfl | exact ⟨_, ‹_›, ‹_›⟩

/-- For any client of this service, stripping trigger IDs at every
service invocation leaves the complete scoped IO program unchanged. -/
public theorem withLocalService_forgets (config : Config) (use : Service → IO α)
    (planner : Option Planner) :
    withLocalService config (use ∘ forgetTriggerId) planner =
      withLocalService config use planner := by
  have bind_congr_ok {α β} {x : IO α} {f g : α → IO β} {u}
      (h : ∀ a v, x u = .ok a v → f a v = g a v) : (x >>= f) u = (x >>= g) u := by
    rw [EIO.bind_eq, EIO.bind_eq]; cases hx : x u <;> simp_all
  unfold withLocalService; congr 1; funext processes s
  exact bind_congr_ok fun _ _ _ => bind_congr_ok fun _ _ _ =>
    bind_congr_ok fun _ _ next => by simp [Function.comp, openWith_forgets next]

/-- With no planner supplied, successful setup excludes any configured
planner endpoint. Without a roster the runtime reports tool evaluation
and direct store access without machine rows. Dispatch uses those tools or the
configured workers with the finite reference planner. -/
public theorem Config.runtime_direct {config : Config} {processes : Option Hydra.Evaluator.Iets.Processes}
    {runtime : Runtime} {s t : World} (opened : config.runtime processes none s = .ok runtime t) :
    config.realizationPlanner = none ∧
    runtime.evaluate = (config.tools.runtime processes).evaluate ∧
      match config.workers with
      | none => runtime = { config.tools.runtime processes with
          topology := some ⟨.tool, .store, .direct⟩, retainInputs := config.localBuildInputs } ∧ runtime.machines = pure #[] ∧ s = t
      | some workers => runtime.topology = some ⟨.tool, .pool, .reference⟩ ∧
          ∃ pool, Pool.openWith workers (pure ∘ Hydra.Scheduler.Snapshot.plan) s = .ok pool t ∧
          runtime.dispatch = pool.dispatch config.tools.nix ⟨config.tools.nixStore, config.tools.store⟩
            config.tools.storeDir := by
  unfold Config.runtime at opened; dsimp only at opened
  split at opened
  · cases workers : config.workers <;> cases planner : config.realizationPlanner <;>
      simp only [workers, planner, Option.isSome, Option.isNone, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at opened ⊢
    · have hrt : runtime = { config.tools.runtime processes with
          topology := some ⟨.tool, .store, .direct⟩, retainInputs := config.localBuildInputs } ∧ s = t := by
        apply Triple.of_ok opened; vcgen <;> subst_vars <;> rfl
      obtain ⟨rfl, rfl⟩ := hrt; exact ⟨trivial, rfl, rfl, rfl, rfl⟩
    · exfalso; apply Triple.of_ok opened; vcgen
    · have hrt : ∃ pool, Pool.open ‹Array Worker› s = .ok pool t ∧
          runtime.evaluate = (config.tools.runtime processes).evaluate ∧
          runtime.topology = some ⟨.tool, .pool, .reference⟩ ∧
          runtime.dispatch = pool.dispatch config.tools.nix ⟨config.tools.nixStore, config.tools.store⟩
            config.tools.storeDir := by
        apply Triple.of_ok opened; vcgen; subst_vars; exact ⟨_, ‹_›, rfl, rfl, rfl⟩
      obtain ⟨pool, used, heval, htop, hdisp⟩ := hrt
      unfold Pool.open at used; rw [Hydra.Scheduler.Snapshot.plan_eq_fast]
      exact ⟨trivial, heval, htop, pool, used, hdisp⟩
    · exfalso; apply Triple.of_ok opened; vcgen
  · exfalso; apply Triple.of_ok opened; vcgen

/-- With either planner each worker contributes exactly one realization row,
in order, preserving its name, systems and slot count. -/
public theorem Config.runtime_roster {config : Config} {processes : Option Hydra.Evaluator.Iets.Processes}
    {planner : Option Planner} {runtime : Runtime} {s t : World} {workers : Array Worker}
    (opened : config.runtime processes planner s = .ok runtime t)
    (roster : config.workers = some workers) (a : World) :
    ((runtime.machines a).val.map fun m => (m.role, m.name, m.systems, m.slots)) =
      workers.map fun w => (.realization, w.name, w.systems, some w.slots) := by
  apply Triple.of_ok opened; unfold Config.runtime; simp only [roster]
  vcgen; subst_vars; dsimp only
  cases hdm : directMachines workers ‹Pool› a with
  | mk rows u => apply Triple.of_BaseIO hdm; unfold directMachines; vcgen; subst_vars; ext i <;> simp

/-- The full gateway's local branch may prepare a planner transport.
At any configuration admitted by direct runtime setup, that preparation
has no effect. The caller can still provide arbitrary service actions. -/
public theorem direct_eq {config : Config} {processes : Option Hydra.Evaluator.Iets.Processes}
    {runtime : Runtime} {s t : World} (opened : config.runtime processes none s = .ok runtime t)
    (prepare : Hydra.Scheduler.RemotePlanner → IO Planner) (use : Service → IO α) :
    (do
      let planner ← config.realizationPlanner.mapM prepare
      withLocalService config (use ∘ forgetTriggerId) planner) = withLocalService config use := by
  simp only [(Config.runtime_direct opened).1, Option.mapM, pure_bind]
  exact withLocalService_forgets config use none

private theorem replan {workers : Array Worker} {planner : Planner} {pool : Pool}
    {s t : World} (opened : Pool.openWith workers planner s = .ok pool t)
    (other : Planner) :
    Pool.openWith workers other s = .ok {pool with planner := other} t := by
  unfold Pool.openWith at opened ⊢; dsimp only at opened ⊢; split at opened
  · exfalso; apply Triple.of_ok opened; vcgen
  · rename_i nonempty; rw [ite_eq_right nonempty]
    obtain ⟨_, u, valid, opened⟩ := EIO.bind_ok opened
    obtain ⟨state, v, fresh, opened⟩ := EIO.bind_ok opened
    obtain ⟨changed, w, ready, opened⟩ := EIO.bind_ok opened
    have hp : pool = { workers := workers, planner := planner, state := state, changed := changed } ∧ w = t := by
      apply Triple.of_ok opened; vcgen <;> subst_vars <;> rfl
    obtain ⟨rfl, rfl⟩ := hp
    rw [EIO.bind_of_ok _ valid, EIO.bind_of_ok _ fresh, EIO.bind_of_ok _ ready, EIO.pure_eq]

/-- Without a configured planner endpoint the library can still install
arbitrary advice. For a configured roster, injecting a planner preserves
startup and evaluation and reports supplied advice, regardless of its algorithm. -/
public theorem Config.runtime_injected {config : Config} {processes : Option Hydra.Evaluator.Iets.Processes}
    {runtime : Runtime} {s t : World} (opened : config.runtime processes none s = .ok runtime t)
    (other : Planner) :
    match config.workers with
    | none => ∃ err, config.runtime processes (some other) s = .error err t
    | some workers => ∃ replacement pool,
      config.runtime processes (some other) s = .ok replacement t ∧
      Pool.openWith workers other s = .ok pool t ∧ replacement.evaluate = runtime.evaluate ∧
      runtime.topology = some ⟨.tool, .pool, .reference⟩ ∧
      replacement.topology = some ⟨.tool, .pool, .advisory⟩ ∧
      replacement.dispatch = pool.dispatch config.tools.nix ⟨config.tools.nixStore, config.tools.store⟩
        config.tools.storeDir := by
  obtain ⟨absent, eval, pool⟩ := runtime_direct opened
  unfold Config.runtime at opened ⊢; dsimp only at opened ⊢; split at opened
  · rename_i valid; rw [ite_eq_left valid]
    cases roster : config.workers with
    | none =>
      rw [roster] at pool; rw [pool.2.2]
      simp only [absent, Option.isSome, Bool.false_or, ↓reduceIte]
      apply Triple.exists_error_of; vcgen
    | some workers =>
      rw [roster] at pool
      obtain ⟨topology, base, before, _⟩ := pool
      have used := replan before other
      simp only [absent, Option.isSome, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.elim]
      rw [EIO.bind_of_ok _ used]
      exact ⟨_, _, EIO.pure_eq _ _, used, eval.symm, topology, rfl, rfl⟩
  · exfalso; apply Triple.of_ok opened; vcgen

/-- The durable interpreter requires a nonblank trigger ID.
Only an absent or blank ID behaves like an omitted one. A usable ID can
return a refusal or an error, but never the missing-ID result. -/
public theorem DurableService.omission_iff (service : DurableService)
    (wake : DurableReceipt → BaseIO Bool) (project name : String) (force : Bool)
    (token : Option String) (s : World) :
    service.trigger wake project name force token s = service.trigger wake project name force none s ↔
      token.filter (fun id => !id.trimAscii.isEmpty) = none := by
  unfold trigger
  cases token.filter (fun id => !id.trimAscii.isEmpty) with
  | none => exact iff_of_true rfl rfl
  | some id =>
    refine iff_of_false (fun same => ?_) (by simp)
    simp only [Option.filter_none, EIO.pure_eq] at same
    apply Triple.of_ok same; vcgen <;> grind

private theorem Runtime.check_ne_failed (r : Runtime) (a : Admission)
    (b : Store.Realization.Bundle) (m : String) :
    r.checkRealization a b ≠ .error (.failed m) := by
  unfold Runtime.checkRealization; intro h; split at h
  · dsimp only at h; repeat' (split at h <;> try cases h)
  · cases h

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
  | error => simp
  | ok outcome => cases outcome with
    | error => simp [Bind.bind, Except.bind, eq_comm]
    | ok => simp [Bind.bind, Except.bind, Runtime.check_ne_failed]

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
  | some origin => cases h : r.dispatchFrom with
    | none => simp [BaseIO.pure_eq]
    | some f => simp only [Option.some.injEq, exists_eq_left', pure_bind]; exact r.call_failed a (f origin observer a) s t m

private theorem inventory (workers : Array Worker) (planner : Planner)
    (pool : Pool) (s t : Token) (opened : Pool.openWith workers planner s = .ok pool t) :
    pool.workers = workers := by
  unfold Pool.openWith at opened; dsimp only at opened; split at opened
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
  split at started; case isFalse => exfalso; apply Triple.of_ok started; vcgen
  split at started; case isTrue => exfalso; apply Triple.of_ok started; vcgen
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
  | some => rw [hdispFrom]; simp only [Option.getD, Option.some.injEq, exists_eq_left', Pool.dispatch_failed_iff, Pool.supports, hw]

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
    rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), Pool.realize_eq, missing, EIO.pure_eq]; rfl
  unfold Runtime.observeBundleFrom
  cases store <;> simp only [Option.getD] at dispatch
  · rw [hdisp]; simp only [pure_bind, BaseIO.bind_of_mk _ (EIO.toBaseIO_eq_ok.mpr dispatch), BaseIO.pure_eq]; rfl
  · rw [hdispFrom]; simp only [pure_bind, BaseIO.bind_of_mk _ (EIO.toBaseIO_eq_ok.mpr dispatch), BaseIO.pure_eq]; rfl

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
    apply Triple.BaseIO_of; unfold Runtime.observeRealization Runtime.observeBundle Runtime.observeBundleFrom
    vcgen; rfl
  have rlz (f : Failure) (hf : f.message = m) :
      ({ r with dispatch := fun _ _ => pure (.error f) } : Runtime).realize a s =
        .error (IO.userError m) s := by
    unfold Runtime.realize
    rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), obs f]; dsimp only; rw [hf, EIO.throw_eq]
  exact ⟨obs (.failed m), obs (.unconfirmed m), (rlz (.failed m) rfl).trans (rlz (.unconfirmed m) rfl).symm⟩

end

end Hydra.Web.Jobsets
