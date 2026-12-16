module

public import HydraPlacement.Snapshot
public import HydraWebLocal.Jobsets
public import HydraWeb.Jobsets.Gateway
import all HydraWeb.Jobsets.Gateway
import HydraFoundation.EST
import all HydraWebLocal.Jobsets
import all HydraDirect.JobsetDispatch
import all Init.System.IO
import all Init.System.ST

/-! What a client can observe through the process-local jobset interpreter.
Nix selectors and tools retain their own effects. -/

namespace Hydra.Web.Jobsets

open Hydra.Controller.JobsetDispatch (Pool Planner Worker)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A service wrapper dropping durable trigger IDs at the service boundary.
It preserves the jobset, force bit, listings, history and exact run reads. -/
public def forgetTriggerId (service : Service) : Service :=
  {service with trigger := fun p n force _ => service.trigger p n force none}

private theorem openWith_view {jobsets : Array Jobset} {runtime : Runtime}
    {reader : Option LogReader} {progress : Option ProgressDispatch} {service : Service} {s t : Token}
    (opened : openWith jobsets runtime reader progress s = .ok service t) :
    forgetTriggerId service = service ∧
    service.operations = (do return {
      mode := .local, topology := runtime.topology
      machines := ← runtime.machines, jobsets := ← service.list }) := by
  unfold openWith at opened
  obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
  cases opened
  exact ⟨rfl, rfl⟩

/-- For arbitrary evaluation and realization effects, opening the local
interpreter already makes trigger IDs unobservable by the service. -/
public theorem openWith_forgets {jobsets : Array Jobset} {runtime : Runtime}
    {reader : Option LogReader} {progress : Option ProgressDispatch} {service : Service} {s t : Token}
    (opened : openWith jobsets runtime reader progress s = .ok service t) :
    forgetTriggerId service = service :=
  (openWith_view opened).1

/-- A local operations read preserves the supplied topology, including its
absence. Machine counters precede the listing, with no shared cut assumed. -/
public theorem openWith_operations {jobsets : Array Jobset} {runtime : Runtime}
    {reader : Option LogReader} {progress : Option ProgressDispatch} {service : Service} {s t a b : Token} {status : Jobset.Operations}
    (opened : openWith jobsets runtime reader progress s = .ok service t)
    (read : service.operations a = .ok status b) :
    status.mode = .local ∧ status.topology = runtime.topology ∧
      ∃ u, runtime.machines a = ⟨status.machines, u⟩ ∧ service.list u = .ok status.jobsets b := by
  rw [(openWith_view opened).2] at read
  obtain ⟨machines, u, sample, read⟩ := EST.bind_ok.mp read
  obtain ⟨rows, _, listing, read⟩ := EST.bind_ok.mp read
  cases read
  change EST.Out.ok (runtime.machines a).val (runtime.machines a).state = _ at sample
  cases sample
  exact ⟨rfl, rfl, _, rfl, listing⟩

/-- For any client of this service, stripping trigger IDs at every
service invocation leaves the complete scoped IO program unchanged. -/
public theorem withLocalService_forgets (config : Config) (use : Service → IO α)
    (planner : Option Planner) :
    withLocalService config (use ∘ forgetTriggerId) planner =
      withLocalService config use planner := by
  unfold withLocalService
  congr 1
  funext processes s
  change EST.bind _ _ s = EST.bind _ _ s
  unfold EST.bind
  cases h : config.runtime (some processes) planner s with
  | error => rfl
  | ok runtime u =>
    simp only
    change EST.bind _ _ u = EST.bind _ _ u
    unfold EST.bind
    cases log : config.logReader u with
    | error => rfl
    | ok reader v =>
      simp only
      change EST.bind _ _ v = EST.bind _ _ v
      unfold EST.bind
      cases next : openWith config.jobsets runtime reader config.progressDispatch v with
      | error => rfl
      | ok service w => simp [Function.comp, openWith_forgets next]

/-- With no planner supplied, successful setup excludes any configured
planner endpoint. Without a roster the runtime reports tool evaluation
and direct store access without machine rows. Dispatch uses those tools or the
configured workers with the finite reference planner. -/
public theorem Config.runtime_direct {config : Config} {processes : Option Hydra.Evaluator.Iets.Processes}
    {runtime : Runtime} {s t : Token} (opened : config.runtime processes none s = .ok runtime t) :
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
        Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at opened ⊢
    · cases opened; exact ⟨trivial, rfl, rfl, rfl, rfl⟩
    · cases opened
    · obtain ⟨pool, _, used, opened⟩ := EST.bind_ok.mp opened
      cases opened
      rw [Hydra.Scheduler.Snapshot.plan_eq_fast]
      exact ⟨trivial, rfl, rfl, pool, used, rfl⟩
    · cases opened
  · cases opened

/-- With either planner each worker contributes exactly one realization row,
in order, preserving its name, systems and slot count. -/
public theorem Config.runtime_roster {config : Config} {processes : Option Hydra.Evaluator.Iets.Processes}
    {planner : Option Planner} {runtime : Runtime} {s t : Token} {workers : Array Worker}
    (opened : config.runtime processes planner s = .ok runtime t)
    (roster : config.workers = some workers) (a : Token) :
    ((runtime.machines a).val.map fun m => (m.role, m.name, m.systems, m.slots)) =
      workers.map fun w => (.realization, w.name, w.systems, some w.slots) := by
  unfold Config.runtime at opened
  simp only [roster] at opened
  split at opened
  · split at opened
    · cases opened
    · obtain ⟨pool, _, _, opened⟩ := EST.bind_ok.mp opened
      cases opened
      have bind {α β} (x : BaseIO α) (f : α → BaseIO β) :
          (x >>= f) a = f (x a).val (x a).state := rfl
      have val {α} (x : α) (u) : ((pure x : BaseIO α) u).val = x := rfl
      simp only [directMachines, bind, val]
      ext i <;> simp
  · cases opened

/-- The full gateway's local branch may prepare a planner transport.
At any configuration admitted by direct runtime setup, that preparation
has no effect. The caller can still provide arbitrary service actions. -/
public theorem direct_eq {config : Config} {processes : Option Hydra.Evaluator.Iets.Processes}
    {runtime : Runtime} {s t : Token} (opened : config.runtime processes none s = .ok runtime t)
    (prepare : Hydra.Scheduler.RemotePlanner → IO Planner) (use : Service → IO α) :
    (do
      let planner ← config.realizationPlanner.mapM prepare
      withLocalService config (use ∘ forgetTriggerId) planner) = withLocalService config use := by
  simp only [(Config.runtime_direct opened).1, Option.mapM]
  exact withLocalService_forgets config use none

private theorem replan {workers : Array Worker} {planner : Planner} {pool : Pool}
    {s t : Token} (opened : Pool.openWith workers planner s = .ok pool t)
    (other : Planner) :
    Pool.openWith workers other s = .ok {pool with planner := other} t := by
  unfold Pool.openWith at opened ⊢
  dsimp only at opened ⊢
  split at opened
  · cases opened
  · rename_i nonempty
    rw [ite_eq_right nonempty]
    obtain ⟨x, u, valid, opened⟩ := EST.bind_ok.mp opened
    erw [EST.bind_of_ok _ valid]
    obtain ⟨state, v, fresh, opened⟩ := EST.bind_ok.mp opened
    erw [EST.bind_of_ok _ fresh]
    obtain ⟨changed, _, ready, opened⟩ := EST.bind_ok.mp opened
    erw [EST.bind_of_ok _ ready]
    cases opened
    rfl

/-- Without a configured planner endpoint the library can still install
arbitrary advice. For a configured roster, injecting a planner preserves
startup and evaluation and reports supplied advice, regardless of its algorithm. -/
public theorem Config.runtime_injected {config : Config} {processes : Option Hydra.Evaluator.Iets.Processes}
    {runtime : Runtime} {s t : Token} (opened : config.runtime processes none s = .ok runtime t)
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
      exact ⟨_, by simp only [absent, Option.isSome, Bool.false_or, ↓reduceIte]; rfl⟩
    | some workers =>
      rw [roster] at pool
      obtain ⟨topology, base, before, _⟩ := pool
      have used := replan before other
      simp only [absent, Option.isSome, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.elim]
      erw [EST.bind_of_ok _ used]
      exact ⟨_, _, rfl, used, eval.symm, topology, rfl, rfl⟩
  · cases opened

/-- The durable interpreter requires a nonblank trigger ID.
Only an absent or blank ID behaves like an omitted one. A usable ID can
return a refusal or an error, but never the missing-ID result. -/
public theorem DurableService.omission_iff (service : DurableService)
    (wake : DurableReceipt → BaseIO Bool) (project name : String) (force : Bool)
    (token : Option String) (s : Token) :
    service.trigger wake project name force token s = service.trigger wake project name force none s ↔
      token.filter (fun id => !id.trimAscii.isEmpty) = none := by
  unfold trigger
  cases filtered : token.filter (fun id => !id.trimAscii.isEmpty) with
  | none => exact iff_of_true rfl rfl
  | some id =>
    refine iff_of_false ?_ (by simp)
    intro same
    change (service.register (project, name) id force >>= _) s =
      .ok Jobset.TriggerResult.identityRequired s at same
    obtain ⟨result, _, _, done⟩ := EST.bind_ok.mp same
    cases result with
    | accepted receipt replayed =>
      cases h : DurableService.check (project, name) id force receipt <;>
        simp only [h] at done <;> cases done
    | _ => cases done

end Hydra.Web.Jobsets
