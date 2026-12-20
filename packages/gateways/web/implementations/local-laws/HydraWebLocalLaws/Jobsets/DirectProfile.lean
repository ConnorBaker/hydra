module

public import HydraPlacement.Snapshot
public import HydraWebLocal.Jobsets
public import HydraWeb.Jobsets.Gateway
import all HydraWeb.Jobsets.Gateway
public import HydraFoundationProof.WP
import all HydraWebLocal.Jobsets
import all HydraDirect.JobsetDispatch
public import HydraWebLocalLaws.Jobsets

/-! What a client can observe through the process-local jobset interpreter.
Nix selectors and tools retain their own effects. -/

namespace Hydra.Web.Jobsets

open Hydra.Controller.JobsetDispatch (Pool Planner Worker)
open Hydra.WP Std.WP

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
  apply Triple.of_ok opened
  unfold openWith openLocal
  vcgen <;> subst_vars <;> rfl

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
  apply Triple.of_ok read
  vcgen
  · subst_vars; rfl
  · subst_vars; rfl
  · subst_vars; exact ⟨_, ‹_›, ‹_›⟩

/-- For any client of this service, stripping trigger IDs at every
service invocation leaves the complete scoped IO program unchanged. -/
public theorem withLocalService_forgets (config : Config) (use : Service → IO α)
    (planner : Option Planner) :
    withLocalService config (use ∘ forgetTriggerId) planner =
      withLocalService config use planner := by
  have bind_congr_ok {α β} {x : IO α} {f g : α → IO β} {u}
      (h : ∀ a v, x u = .ok a v → f a v = g a v) : (x >>= f) u = (x >>= g) u := by
    rw [EIO.bind_eq, EIO.bind_eq]; cases hx : x u <;> simp_all
  unfold withLocalService
  congr 1
  funext processes s
  refine bind_congr_ok fun runtime u _ => bind_congr_ok fun reader v _ =>
    bind_congr_ok fun service w next => by simp [Function.comp, openWith_forgets next]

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
  unfold Config.runtime at opened
  dsimp only at opened
  split at opened
  · cases workers : config.workers <;> cases planner : config.realizationPlanner <;>
      simp only [workers, planner, Option.isSome, Option.isNone, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at opened ⊢
    · have hrt : runtime = { config.tools.runtime processes with
          topology := some ⟨.tool, .store, .direct⟩, retainInputs := config.localBuildInputs } ∧ s = t := by
        apply Triple.of_ok opened; vcgen <;> subst_vars <;> exact rfl
      obtain ⟨rfl, rfl⟩ := hrt
      exact ⟨trivial, rfl, rfl, rfl, rfl⟩
    · exfalso; apply Triple.of_ok opened; vcgen
    · have hrt : ∃ pool, Pool.open ‹Array Worker› s = .ok pool t ∧
          runtime.evaluate = (config.tools.runtime processes).evaluate ∧
          runtime.topology = some ⟨.tool, .pool, .reference⟩ ∧
          runtime.dispatch = pool.dispatch config.tools.nix ⟨config.tools.nixStore, config.tools.store⟩
            config.tools.storeDir := by
        apply Triple.of_ok opened
        vcgen
        subst_vars
        exact ⟨_, ‹_›, rfl, rfl, rfl⟩
      obtain ⟨pool, used, heval, htop, hdisp⟩ := hrt
      unfold Pool.open at used
      rw [Hydra.Scheduler.Snapshot.plan_eq_fast]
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
  apply Triple.of_ok opened
  unfold Config.runtime
  simp only [roster]
  vcgen
  subst_vars
  dsimp only
  cases hdm : directMachines workers ‹Pool› a with
  | mk rows u =>
    apply Triple.of_BaseIO hdm
    unfold directMachines
    vcgen
    subst_vars
    ext i <;> simp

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
  unfold Pool.openWith at opened ⊢
  dsimp only at opened ⊢
  split at opened
  · exfalso; apply Triple.of_ok opened; vcgen
  · rename_i nonempty
    rw [ite_eq_right nonempty]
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
  unfold Config.runtime at opened ⊢
  dsimp only at opened ⊢
  split at opened
  · rename_i valid
    rw [ite_eq_left valid]
    cases roster : config.workers with
    | none =>
      rw [roster] at pool
      rw [pool.2.2]
      simp only [absent, Option.isSome, Bool.false_or, ↓reduceIte]
      apply Triple.exists_error_of
      vcgen
    | some workers =>
      rw [roster] at pool
      obtain ⟨topology, base, before, _⟩ := pool
      have used := replan before other
      simp only [absent, Option.isSome, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.elim]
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
  cases filtered : token.filter (fun id => !id.trimAscii.isEmpty) with
  | none => exact iff_of_true rfl rfl
  | some id =>
    refine iff_of_false (fun same => ?_) (by simp)
    simp only [Option.filter_none, EIO.pure_eq] at same
    apply Triple.of_ok same
    vcgen <;> grind

end

end Hydra.Web.Jobsets
