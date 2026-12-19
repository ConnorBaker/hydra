module

public import HydraWeb.Jobsets.Remote
import HydraFoundation.Hex
public import HydraWeb.Jobsets.ReadDetail
public import HydraWeb.Jobsets.Verdict
public import HydraWeb.Jobsets.Recovery
public import HydraWeb.Jobsets.Notifications
public import HydraWeb.Jobsets.PostgresNotifications
public import HydraWeb.Jobsets.Sharded
public import HydraWeb.Jobsets.SQLiteMode
public import HydraWeb.Jobsets.PostgresCatalog
public import HydraWeb.Jobsets.PostgresMode
public import HydraWeb.Jobsets.SelectedPublication
public import HydraWebLocal.Jobsets.OutputPath
public import HydraWeb.Jobsets.SharedResult
public import HydraWeb.Jobsets.EvaluationAdmission
public import HydraWeb.Jobsets.IndependentRegistry
public import HydraWeb.Jobsets.IetsDurableEvaluator
public import HydraWeb.Jobsets.NativeWorker
public import HydraWeb.Jobsets.NativeAdmission
public import HydraWeb.Jobsets.NativeFamily
public import HydraWeb.Jobsets.NamedQueue
public import HydraWeb.Jobsets.NamedPublication
public import HydraWeb.Jobsets.NamedCatalog
public import HydraWorkerRecoveryPostgres.RouteConfig
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
public import HydraAdmissionPostgres.GrantProposalJournal
public import HydraAdmissionSQLite.GrantProposalJournal
public import HydraAdmissionSQLite.SharedRealization
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryPostgres.RealizationRegistration
public import HydraRegistrySQLite.JobsetRunRegistry
public import HydraRegistrySQLite.RealizationRegistration
public import HydraSqlPostgres.Transaction
public import HydraCompletionPostgres.Store
public import HydraCompletionSQLite.Store
public import HydraEvaluationRpc.Grpc.Endpoint
public import HydraTransport.Grpc
public import HydraWebGatewayLaws.Jobsets.IetsDurableEvaluator
public import HydraWebGatewayLaws.Jobsets.NamedQueue
public import HydraWebGatewayLaws.Jobsets.NativeWorker
public import HydraWebGatewayLaws.Jobsets.Notifications
public import HydraWebLocalLaws.Jobsets
public import HydraCompletionPostgresLaws.Store
public import HydraCompletionSQLiteLaws.Store
import HydraFoundationProof.WP
import all HydraWeb.Jobsets.Remote.Stores
import all HydraWeb.Jobsets.Remote.Gateway
import all HydraWeb.Jobsets.SelectedPublication
import all HydraWeb.Jobsets.NamedQueue


namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset

open Hydra.Evaluator.Journal (Attempt Terminal)

open Hydra.Completion (GuardedStore Key)

open Hydra.Controller.RealizationHandoff (SelectedIntent)

open DurableEvaluator (Accounting reportConflictMessage)

/-- The two roles can have different local connection files and writer
rosters. Equality of the stored policy does not establish that either
roster reaches the right history. -/
public theorem NativeWorker.Policy.headless_postgres_binding (worker : ByteArray)
    (authority : Hydra.Completion.PromotionRoute.Postgres.Identity) (dataSystemId : Nat)
    (scope : String) (left right : Hydra.Sql.Postgres.Service)
    (xs ys : Array Hydra.Agent.RecoveryPostgres.Routing.Writer) :
    postgresBinding .headless worker (some ⟨.postgres left authority dataSystemId, scope, xs⟩) =
      postgresBinding .headless worker (some ⟨.postgres right authority dataSystemId, scope, ys⟩) := by rfl

/-- In the separated role neither a trigger nor startup uses the supplied
reconciliation callback. Registration and both observations are unchanged. -/
public theorem RemoteConfig.headless_gateway {remote : RemoteConfig}
    (separate : remote.headlessReconciliation = true) (durable : DurableService)
    (list : IO (Array Summary)) (read : String → String → IO (Option Detail))
    (wake : DurableReceipt → BaseIO Bool) (poll : IO α → IO α)
    (use : Hydra.Jobset.Service → IO α) :
    remote.withGateway durable list read wake poll use =
      use (durable.gateway list read (fun _ => pure false)) := by
  simp [withGateway, separate]

/-- In planned mode a completed step requires the consumer of an existing
grant to confirm a terminal decision and no remaining hold for that grant. -/
public theorem RemoteConfig.planned_step {remote : RemoteConfig} (planned : remote.plannedRealization = true)
    (worker : NativeWorker.Pool) (key : Key) (job : Iets.Job) (output : String)
    (s t : ST.Internal.Void IO.RealWorld) :
    remote.advanceWorker worker key job output s = .ok () t ↔
      worker.advanceGranted key job output s = .ok true t := by
  simp only [advanceWorker, planned, ite_true]
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : ST.Internal.Void IO.RealWorld}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  constructor
  · intro done
    obtain ⟨b, w, called, finish⟩ := step done
    cases b with
    | false => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok finish; vcgen
    | true =>
      have hfin : w = t := by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in
        apply Triple.of_ok finish; vcgen; simp_all
      subst hfin
      exact called
  · intro called
    rw [Hydra.WP.EIO.bind_of_ok _ called]
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

/-- A detached native reader cannot fall through to local execution,
even if a caller attempts to dispatch registered work through it. -/
public theorem RemoteService.detached_build (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) (native : (Hydra.Web.Jobsets.Stores.worker service.stores).isSome)
    (detached : Hydra.Web.Jobsets.Stores.driver service.stores = none) :
    service.build run intent key =
      throw (IO.userError "native realization requires the reconciliation controller") := by
  simp [build, native, detached]
  funext s
  have hthrow {α : Type} : (throw (IO.userError "native realization requires the reconciliation controller") : IO α) s =
      .error (IO.userError "native realization requires the reconciliation controller") s := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.error_of (by vcgen)
  exact (Hydra.WP.EIO.bind_of_error _ hthrow).trans hthrow.symm

/-- Exact conditions under which a direct result remains visible in history. -/
public theorem Realized.confirm_iff (outputs name status candidate) (r : Realized) :
    Realized.confirm outputs name status candidate = some r ↔
      candidate = some r ∧ status = .succeeded ∧ OutputPath.agrees outputs name r.path = true := by
  simp [Realized.confirm, Option.filter_eq_some_iff]

/-- The path and label come from one successful result. Shared history
requires the winner even if this process has another matching result.
Ordinary history uses only the local observation for this work. -/
public theorem directBuild_result_iff (selection job history active cached winner) (r : Realized) :
    let shows := fun source =>
      let b := directBuild selection job history active cached source
      b.outputPath = some r.path ∧ b.worker = r.worker
    let paired := fun source =>
      let b := directBuild selection job history active cached source
      b.outputPath = none → b.worker = none
    let valid := history = .terminal .succeeded ∧ OutputPath.agrees job.outputs selection.output r.path = true
    (shows (.shared winner) ↔ winner = some r ∧ valid) ∧
      (shows .ordinary ↔ cached = some (.ok r) ∧ valid) ∧
      paired (.shared winner) ∧ paired .ordinary := by
  have status : directStatus history active = .succeeded ↔ history = .terminal .succeeded := by
    rcases history with _ | _ | (_ | _ | _) <;> cases active <;> simp [directStatus]
  have pair (v : Option Realized) :
      (v.map (·.path) = some r.path ∧ v.bind (·.worker) = r.worker) ↔ v = some r := by
    rcases v with _ | ⟨p,w⟩ <;> cases r <;> simp
  have absent (v : Option Realized) :
      v.map (·.path) = none → v.bind (·.worker) = none := by
    cases v <;> simp
  refine ⟨?_, ?_, absent _, absent _⟩
  · simp only [directBuild, pair, Realized.confirm_iff, status]
  simp only [directBuild, pair, Realized.confirm_iff, status]
  rcases cached with _ | (_ | _) <;> simp [Except.toOption]

/-- In the shared branch the gateway passes exactly the winner returned by
the authoritative read to the display function, even if no result survived. -/
private theorem RemoteService.readUnreserved_shared
    {service : RemoteService} {intent : SelectedIntent} {key : Key}
    {s u v t : ST.Internal.Void IO.RealWorld} {pool runtime store evidence history winner}
    (direct : Hydra.Web.Jobsets.Stores.worker service.stores = none) (shared : Hydra.Web.Jobsets.Stores.shared service.stores = some pool)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (origin : service.dispatcher u = .ok (runtime, store) v)
    (read : SharedResult.observe pool key (sharedWork store intent evidence) v = .ok (history, winner) t)
    (observed : Option RunObservation) :
    let work := observed.bind (fun run => run.builds[buildKey key]?)
    service.readUnreserved observed intent key s =
      .ok (directBuild ⟨intent.origin.name, intent.origin.selection⟩
        ⟨evidence.derivationPath, evidence.outputs⟩ history (work.any Hydra.Web.Jobsets.BuildObservation.active)
        (work.bind Hydra.Web.Jobsets.BuildObservation.result) (.shared winner)) t := by
  dsimp only [readUnreserved]
  rw [Hydra.WP.EIO.bind_of_ok _ decoded]
  simp only [direct, shared]
  rw [Hydra.WP.EIO.bind_of_ok _ origin, Hydra.WP.EIO.bind_of_ok _ read]
  open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

/-- Without an external result source the completion read contributes
only status. The local observation is selected by the same work key. -/
private theorem RemoteService.readUnreserved_ordinary
    {service : RemoteService} {intent : SelectedIntent} {key : Key}
    {s u t : ST.Internal.Void IO.RealWorld} {evidence history}
    (direct : Hydra.Web.Jobsets.Stores.worker service.stores = none) (ordinary : Hydra.Web.Jobsets.Stores.shared service.stores = none)
    (noPublication : Hydra.Web.Jobsets.Stores.publication service.stores = none)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (read : (Hydra.Web.Jobsets.Stores.completion service.stores).read key u = .ok history t)
    (observed : Option RunObservation) :
    let work := observed.bind (fun run => run.builds[buildKey key]?)
    service.readUnreserved observed intent key s =
      .ok (directBuild ⟨intent.origin.name, intent.origin.selection⟩
        ⟨evidence.derivationPath, evidence.outputs⟩ history (work.any Hydra.Web.Jobsets.BuildObservation.active)
        (work.bind Hydra.Web.Jobsets.BuildObservation.result) .ordinary) t := by
  dsimp only [readUnreserved]
  rw [Hydra.WP.EIO.bind_of_ok _ decoded]
  simp only [direct, ordinary, noPublication]
  rw [Hydra.WP.EIO.bind_of_ok _ read]
  open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

/-- The roster is a configuration projection. The optional pool reading
comes from the installed queue callback after the jobset listing. -/
public theorem RemoteService.operations_queue {service : RemoteService} {evaluators : Array Machine}
    {s t : ST.Internal.Void IO.RealWorld} {status : Operations}
    (read : service.operations evaluators s = .ok status t) :
    status.realizationRoutes = service.remote.namedQueue.bind (·.realizationRoutes) ∧
      ∃ a b c d e, service.list a = .ok status.jobsets b ∧
        (service.scheduled.elim (pure none) (·.routeChecks)) b = .ok status.realizationChecks c ∧
        (service.scheduled.elim (pure none) (·.routeHolds)) c = .ok status.realizationHolds d ∧
        (service.scheduled.elim (pure none) (·.resources)) d = .ok status.resources e ∧
        (service.scheduled.elim (pure none) (·.routeLoads)) e = .ok status.realizationLoads t := by
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : ST.Internal.Void IO.RealWorld}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  unfold operations at read
  cases hw : service.remote.realizationWorker
  case' none =>
    cases hd : service.direct
    case' some pair => obtain ⟨_, _⟩ := pair
    all_goals simp only [hw, hd] at read
    case' some => obtain ⟨_, _, _, read⟩ := step read
  case' some => simp only [hw] at read
  all_goals
    obtain ⟨⟨_, _⟩, a, _, read⟩ := step read
    obtain ⟨js, b, listed, read⟩ := step read
    obtain ⟨rc, c, checked, read⟩ := step read
    obtain ⟨rh, d, holds, read⟩ := step read
    obtain ⟨res, e, resources, read⟩ := step read
    obtain ⟨rl, f, loads, read⟩ := step read
    have hok : status.realizationRoutes = service.remote.namedQueue.bind (·.realizationRoutes) ∧
        js = status.jobsets ∧ rc = status.realizationChecks ∧
        rh = status.realizationHolds ∧ res = status.resources ∧
        rl = status.realizationLoads ∧ f = t := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in
      apply Triple.of_ok read
      vcgen <;> (rename_i h1 h2; first | exact h1 ▸ rfl | exact h2)
    obtain ⟨hroutes, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hok
    exact ⟨hroutes, a, b, c, d, e, listed, checked, holds, resources, loads⟩

/-- For a consumer using the disclosed configuration, the displayed IDs
are in route order, without duplicates, and exactly index its client map. -/
public theorem RemoteService.operations_roster {service : RemoteService} {evaluators : Array Machine}
    {s t : ST.Internal.Void IO.RealWorld} {status : Operations}
    {queue : NamedQueue.Config} {roster : NamedQueue.SchedulerRoster}
    {connect : NamedRealizationConsumer.Route → α} {clients : Std.HashMap UInt64 α}
    (read : service.operations evaluators s = .ok status t)
    (scheduled : service.remote.namedQueue = some queue)
    (disclosed : queue.schedulerRoster = some roster)
    (built : roster.consumer.clients connect = .ok clients) :
    ∃ ids, status.realizationRoutes = some ids ∧
      ids = roster.consumer.realizationWorkers.map (·.claimant) ∧
      ids.toList.Nodup ∧ ∀ k, k ∈ ids ↔ k ∈ clients := by
  obtain ⟨unique, keys⟩ := NamedRealizationConsumer.Config.client_keys built
  refine ⟨_, ?_, rfl, by simpa using unique, fun k => (keys k).symm⟩
  simp [(operations_queue read).1, scheduled, NamedQueue.Config.realizationRoutes, disclosed]

/-- With the opened gateway installed for the same configuration, any
reported holds preserve the provider's ordered response, including zeros.
The list, worker checks and resource reading retain their own IO steps. -/
public theorem RemoteService.operations_routeHolds {service : RemoteService} {evaluators : Array Machine}
    {sqlite database : System.FilePath} {queue : NamedQueue.Config} {gateway : NamedQueue.Gateway}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {lineage : Hydra.Completion.LedgerLineage} {identity : String}
    {u v s t : ST.Internal.Void IO.RealWorld} {status : Operations} {rows : Array RouteHold}
    (opened : NamedQueue.openSQLiteWithIdentity sqlite database queue registry encode u =
      .ok (gateway, lineage, identity) v)
    (configured : service.remote.namedQueue = some queue)
    (installed : service.scheduled = some gateway)
    (read : service.operations evaluators s = .ok status t)
    (reported : status.realizationHolds = some rows) :
    queue.checkRoster database = .ok () ∧ queue.readRouteHolds = true ∧
    status.realizationRoutes = some (rows.map (·.claimant)) ∧
    queue.realizationRoutes = some (rows.map (·.claimant)) ∧
    ∃ a b c d e, service.list a = .ok status.jobsets b ∧
      gateway.routeChecks b = .ok status.realizationChecks c ∧
      Hydra.Completion.ResourceReservedSQLite.scopedHeldCounts sqlite queue.ledger lineage identity queue.pool
        DurableQueue.firstRealization DurableQueue.lastRealization (rows.map (·.claimant)) c =
          .ok (rows.map (fun row => (row.claimant, row.held))) d ∧
      gateway.resources d = .ok status.resources e ∧
      gateway.routeLoads e = .ok status.realizationLoads t := by
  obtain ⟨checked, bound⟩ := NamedQueue.openSQLiteWithIdentity_holds opened
  obtain ⟨routes, a, b, c, d, e, listed, checks, holds, resources, loads⟩ := operations_queue read
  rw [configured] at routes
  rw [installed] at checks holds resources loads
  change gateway.routeHolds c = _ at holds
  rw [bound, reported] at holds
  obtain ⟨enabled, ids, counts⟩ := NamedQueue.readRouteHolds_exact holds
  exact ⟨checked, enabled, routes.trans ids, ids, a, b, c, d, e, listed, checks, counts, resources, loads⟩

/-- The installed load rows follow the configured scheduler order. The
sample read and its guard follow the independent capacity observation. -/
public theorem RemoteService.operations_routeLoads {service : RemoteService} {evaluators : Array Machine}
    {sqlite database : System.FilePath} {queue : NamedQueue.Config} {gateway : NamedQueue.Gateway}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {lineage : Hydra.Completion.LedgerLineage} {identity : String}
    {u v s t : ST.Internal.Void IO.RealWorld} {status : Operations} {rows : Array RouteLoad}
    (opened : NamedQueue.openSQLiteWithIdentity sqlite database queue registry encode u =
      .ok (gateway, lineage, identity) v)
    (configured : service.remote.namedQueue = some queue)
    (installed : service.scheduled = some gateway)
    (read : service.operations evaluators s = .ok status t)
    (reported : status.realizationLoads = some rows) :
    status.realizationRoutes = some (rows.map (·.claimant)) ∧
    ∃ manifest e, queue.routeLoads = some manifest ∧ manifest.history = lineage.identity ∧
      manifest.scope = identity ∧
      RouteLoad.observe manifest.sources NamedQueue.readMeter
        (NamedQueue.loadGuard sqlite queue lineage identity) RouteLoad.utcMs e = .ok rows t := by
  obtain ⟨_, _, _, bound⟩ := NamedQueue.openSQLiteWithIdentity_observations opened
  obtain ⟨routes, _, _, _, _, e, _, _, _, _, loads⟩ := operations_queue read
  rw [configured] at routes
  rw [installed] at loads
  change gateway.routeLoads e = _ at loads
  rw [bound, reported] at loads
  obtain ⟨ids, manifest, disclosed, history, scope, measured⟩ := NamedQueue.readRouteLoads_exact loads
  exact ⟨routes.trans ids, manifest, e, disclosed, history, scope, measured⟩

/-- Both registry adapters use this constructor after checking their
persistent worker policy. A separate listener receives neither a native
advance operation nor an admission controller, even on the first open. -/
public theorem RemoteConfig.headless_driver (remote : RemoteConfig)
    (separate : remote.headlessReconciliation = true) (worker journal) :
    openDriver remote.listenerRole remote.reservations worker journal = pure none := by
  simp [listenerRole, separate, openDriver]

end Hydra.Web.Jobsets
