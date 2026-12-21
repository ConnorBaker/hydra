module
public import HydraWeb.Jobsets.NamedQueue
public import HydraWeb.Jobsets.NamedResult
public import HydraWeb.Jobsets.RouteLoad
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
public import HydraWorkerServerLaws.Grpc
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.IOBridge
import HydraNixExecutionLaws.NativeResult
import all HydraJobsetApi.Service.Types
import all HydraQueue.NamedRealizationConsumer.Route
import all HydraQueueSQLite.NamedRealizationConsumer
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.NamedQueue
import all HydraWeb.Jobsets.NamedResult
import all HydraWeb.Jobsets.RouteLoad
import all HydraWeb.Jobsets.SQLiteMode

namespace Hydra.Web.Jobsets.NamedResult
open Hydra.Jobset Hydra.Agent Hydra.Agent.Control Hydra.Completion Hydra.Controller.WorkerDispatch Hydra.WP

/-- A successful build exposes a realized path exactly from the optional
worker result. The evaluator's literal remains separate. -/
public theorem Query.displayed (q : Query) (result : Option (Result q)) (path : String) :
    let build := q.build result
    (build.outputPath = some path ↔ ∃ r, result = some r ∧ r.evidence.outputPath = path) ∧
    build.status = .succeeded ∧ build.publication = none ∧
    build.reportedPath = (Build.scheduled q.selection .succeeded q.derivationPath q.outputs none).reportedPath := by
  cases result <;> simp [build, Build.scheduled]
/-- Positive jobset results preserve the winning assignment and every
known literal. A resolved floating path still has exactly one selected
report entry and a matching worker output. -/
public theorem Result.supported {q : Query} (r : Result q) :
    r.handle.key = q.key ∧ r.handle.dispatch.assignment = q.assignment ∧
    r.evidence.derivationPath = q.derivationPath ∧ r.evidence.outputName = q.selection.output ∧
    ∃ work expected, LaunchDescriptor.NamedCapacity.interpret r.handle.dispatch.descriptor =
        .ok (work, expected) ∧
      q.outputs.filter (·.1 == q.selection.output) = #[(q.selection.output, expected.outputPath)] ∧
      (∀ p, expected.outputPath = some p → p = r.evidence.outputPath) := by
  have ok := r.accepted; unfold agrees at ok
  cases hdec : LaunchDescriptor.NamedCapacity.interpret r.handle.dispatch.descriptor with
  | error => simp [hdec] at ok
  | ok pair =>
    rcases pair with ⟨work, expected⟩
    cases hdir : expected.storeDir with
    | none => simp [hdec, hdir] at ok
    | some _ =>
      simp only [hdec, hdir, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, beq_iff_eq, and_assoc] at ok
      obtain ⟨k, a, d, n, u, d', n', p, _⟩ := ok
      exact ⟨k.symm, a.symm, d'.trans d.symm, n'.trans n.symm, work, expected, rfl, by rw [n]; exact u, p⟩
/-- A retained result keeps its original claimant, output and trace. In particular
an absent trace cannot be filled by a later worker on the same route. -/
public theorem recorded_display {q : Query} {h : DispatchHandle} {ev : Evidence}
    {rows : Option Agent.Grpc.Activities.Rows} {r : Result q} (got : recorded q h ev rows = some r) :
    let build := q.build (some r)
    r.handle = h ∧ r.evidence = ev ∧
      build.worker = some s!"claimant {h.dispatch.claimant}" ∧
      build.outputPath = some ev.outputPath ∧ build.activities = rows ∧
      ∀ scope route deadline, r.withActivities scope route deadline = pure r := by
  unfold recorded at got; split at got <;> try contradiction
  cases got; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => by simp [Result.withActivities]⟩
/-- A retained observation supplies its own output path exactly when the
original grant, decision assignment and selected report all agree. -/
public theorem recorded_output_iff (q : Query) (h : DispatchHandle) (ev : Evidence)
    (rows : Option Agent.Grpc.Activities.Rows) (path : String) :
    (q.build (recorded q h ev rows)).outputPath = some path ↔
      agrees q h ev = true ∧ ev.outputPath = path := by
  unfold recorded; split <;> simp_all [Query.build, Build.scheduled]
/-- Optional worker diagnostics cannot alter any other displayed field. -/
public theorem Result.withActivities_preserves {q : Query} {r displayed : Result q}
    {scope route deadline} {s t : World} (read : r.withActivities scope route deadline s = ⟨displayed, t⟩) :
    q.build (some displayed) = { q.build (some r) with activities := displayed.activities } ∧
      (displayed = r ∨ Agent.Grpc.Activities.client route deadline
        ⟨scope, r.handle, r.evidence⟩ s = .ok displayed.activities t) := by
  open Std.WP in
  apply Triple.of_BaseIO read; unfold Result.withActivities
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    first | rfl | exact .inl rfl |
      (cases ‹Option (Array Store.Realization.Activity)› <;> simp_all <;> first | rfl | exact .inr ‹_›)
/-- Even with a caller-supplied transport, a live result requires a
snapshot past the held and pending phases. It can be historical. -/
public theorem probe_observed {q : Query} {scope : String} {h : DispatchHandle} {r : Result q}
    {transport : ScopedTransport} {s t : World} (got : probe q scope h transport s = .ok (some r) t) :
    r.handle = h ∧ ∃ snap,
      (transport.send scope h .observe).toIO s = .ok (.ok (.observation (some snap))) t ∧
      snap.localReply = some (.ok r.evidence) ∧ snap.phase ≠ .held ∧ snap.phase ≠ .pending := by
  open Std.WP in
  apply Triple.of_ok got; unfold probe
  set_option experimental.vcgen true in vcgen <;> simp_all [Snapshot.replyFitsPhase] <;> grind
/-- A positive result from the live probe came from a successful unary
observation of exactly the supplied dispatch, under its original scope. -/
public theorem observed {q : Query} {scope : String} {h : DispatchHandle} {r : Result q}
    {call : String → String → ByteArray → IO _root_.Grpc.CallResult} {s t : World}
    (got : probe q scope h (ScopedTransport.viaGrpc call) s = .ok (some r) t) :
    r.handle = h ∧ ∃ snap,
      Agent.Grpc.callVia call ⟨h, .observe⟩ scope s = .ok (.ok (.observation (some snap))) t ∧
      snap.localReply = some (.ok r.evidence) := by
  obtain ⟨same, snap, sent, reply, _⟩ := probe_observed got
  exact ⟨same, snap, GrpcObservation.via_observation sent, reply⟩
/-- If the corresponding worker interpreter served the positive reply,
the result really names its checked bundle's single output. This does
not prove physical delivery, current availability or retention. -/
public theorem interpreted {q : Query} {r : Result q} {snap : Snapshot}
    {worker : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {s t : World} (served : Agent.Grpc.Interpreted worker r.handle snap s t)
    (positive : snap.localReply = some (.ok r.evidence)) :
    ∃ observed bundle, worker.observe r.handle s = .ok (some observed) t ∧
      observed.reply = some (.ok bundle) ∧ bundle.derivationPath = q.derivationPath ∧
      bundle.outputs.toList = [(q.selection.output, r.evidence.outputPath)] := by
  obtain ⟨observed, obs, _, result⟩ := Agent.Grpc.interpreted_observation served
  cases hrep : observed.reply with | none => simp [hrep, positive] at result | some val => cases val with
  | error => simp [hrep, positive] at result
    | ok bundle =>
    simp only [hrep, positive, Option.some.injEq, Except.ok.injEq] at result
    obtain ⟨ev, extracted, _⟩ := result; subst ev
    obtain ⟨drv, outputs⟩ := NativeResult.evidenceOf_exact extracted; obtain ⟨_, _, path, name, _⟩ := r.supported
    exact ⟨observed, bundle, obs, hrep, drv.trans path, by rw [outputs, name]⟩
end Hydra.Web.Jobsets.NamedResult

namespace Hydra.Web.Jobsets.RouteLoad
open Lean Hydra.Jobset Hydra.Controller Hydra.Controller.Planning Hydra.Controller.WarmPool
/-- Successful validation fixes the activation and ordered endpoints. -/
public theorem Manifest.bound {manifest : Manifest} {routes : Array NamedRealizationConsumer.Route}
    {history scope : String} (valid : manifest.validate routes history scope = .ok ()) :
    manifest.history = history ∧ manifest.scope = scope ∧
    manifest.sources.map (address ·.route) = routes.map address := by
  unfold validate at valid; split at valid
  · rename_i h; simpa [and_assoc] using h
  · cases valid
/-- Both the age of the start and the lag of the end consume the configured
window. A later observation cut must satisfy the same tests afresh. -/
public theorem recent_iff (cut : Nat) (policy : Baseline.Policy) (pair : Baseline.Pair)
    (last elapsed cpu rate : Nat) (gauge : Option LoadMemory) :
    classify cut policy pair = .recent last elapsed cpu rate gauge ↔
      pair.meter = policy.expected ∧ Pressure.identified pair.meter = true ∧
      pair.first.incarnation = pair.meter.incarnation ∧ pair.last.incarnation = pair.meter.incarnation ∧
      pair.first.clockUsec < pair.last.clockUsec ∧ pair.lastAtMs ≤ cut ∧
      (∃ b, Baseline.bindAt cut policy pair = some b ∧
        b.cutUsec ≤ pair.first.clockUsec + b.maxAgeUsec ∧
        b.cutUsec + 0 ≤ pair.last.clockUsec + b.persistUsec) ∧
      Pressure.rate pair = some rate ∧ pair.lastAtMs = last ∧
      pair.last.clockUsec - pair.first.clockUsec = elapsed ∧
      (∃ a b, pair.first.cpuUsec = some a ∧ pair.last.cpuUsec = some b ∧ a ≤ b ∧ b - a = cpu) ∧
      memory pair = gauge := by
  by_cases ordered : pair.first.clockUsec < pair.last.clockUsec
  · rw [Baseline.bindAt_window_iff cut 0 policy pair ordered]
    cases h : pair.first.cpuUsec <;> cases k : pair.last.cpuUsec <;> cases r : Pressure.rate pair <;>
      simp [classify, h, k, r, ordered]; grind only
  · simp [classify, ordered]
/-- An expired sample still identifies a valid nonfuture interval. -/
public theorem stale_iff (cut : Nat) (policy : Baseline.Policy) (pair : Baseline.Pair) (last : Nat) :
    classify cut policy pair = .stale last ↔
      pair.meter = policy.expected ∧ Pressure.identified pair.meter = true ∧
      pair.first.incarnation = pair.meter.incarnation ∧ pair.last.incarnation = pair.meter.incarnation ∧
      pair.first.clockUsec < pair.last.clockUsec ∧ pair.lastAtMs ≤ cut ∧ pair.lastAtMs = last ∧
      (∃ a b, pair.first.cpuUsec = some a ∧ pair.last.cpuUsec = some b ∧ a ≤ b) ∧
      Pressure.rate pair ≠ none ∧
      (policy.maxAgeUsec < pair.last.clockUsec - pair.first.clockUsec + (cut - pair.lastAtMs) * 1000 ∨
       policy.persistUsec < (cut - pair.lastAtMs) * 1000) := by
  cases h : pair.first.cpuUsec <;> cases k : pair.last.cpuUsec <;> cases r : Pressure.rate pair <;>
    simp [classify, h, k, r]; grind only
public theorem project_claimants (sources : Array Source) (samples : Array (Option Baseline.Pair))
    (cut : Option Nat) :
    (project sources samples cut).map (·.claimant) = sources.map (·.route.claimant) := by
  ext i <;> simp [project, row]
/-- The table retains every route. A reported cut follows both the
source reads and a successful check of the protected assignment. -/
public theorem observe_exact {sources : Array Source} {read : Reader} {verify : IO Unit}
    {clock : IO (Option Nat)} {s t : Hydra.WP.World} {rows : Array RouteLoad}
    (ok : observe sources read verify clock s = .ok rows t) :
    rows.map (·.claimant) = sources.map (·.route.claimant) ∧
    ∃ samples a cut, sources.mapM (sample read) s = .ok samples a ∧
      rows = project sources samples cut ∧
      (∀ ms, cut = some ms → ∃ b, verify a = .ok () b ∧ clock b = .ok (some ms) t) := by
  open Hydra.WP Std.WP in
  unfold observe at ok
  obtain ⟨samples, a, readings, ok⟩ := EIO.bind_ok ok
  obtain ⟨cut, u, stamp, ok⟩ := EIO.bind_ok ok; obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
  refine ⟨project_claimants .., samples, a, cut, readings, rfl, fun ms h => ?_⟩
  subst h; apply Triple.of_ok (IOBridge.tryCatch_ok_of_fallback_none stamp)
  set_option experimental.vcgen true in (vcgen; grind)
end Hydra.Web.Jobsets.RouteLoad

namespace Hydra.Web.Jobsets.NamedQueue
open Lean Hydra.Jobset Hydra.Controller Hydra.Completion Hydra.WP Std.WP
open Hydra.Controller.RealizationHandoff (SelectedIntent)

/-- Every accepted roster restart retains exactly the ordered alternatives
whose journal differs from the parent's. -/
public theorem restartSchedule_alternatives (first : EvaluationEnrollment.Alternative) (others : Array EvaluationEnrollment.Alternative)
    (previous : String) (fresh : ProducerBinding) (next : EvaluationEnrollment.Alternative) (rest : Array EvaluationEnrollment.Alternative) :
    restartSchedule (.alternatives first others) previous fresh = some (.alternatives next rest) ↔
      (first :: others.toList).filter (·.authority != previous) = next :: rest.toList := by
  unfold restartSchedule; dsimp only
  cases (first :: others.toList).filter (·.authority != previous) <;> simp [← Array.toList_inj]
/-- A single target requires a protected authority distinct from the parent. -/
public theorem restartSchedule_single (placement : EvaluationEnrollment.Placement) (previous : String)
    (fresh : ProducerBinding) :
    restartSchedule (.single placement) previous fresh = some (.single placement) ↔
      ∃ authority, fresh.authority = some authority ∧
        Evaluator.JournalAuthority.valid authority ∧ authority ≠ previous := by
  unfold restartSchedule
  cases fresh.authority with | none => simp | some _ => simp [guard]; split <;> simp_all; assumption
/-- A disabled publication performs no capacity observation. -/
public theorem readResources_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.readCapacity = false) :
    readResources sqlite config lineage identity = pure none := by
  simp [readResources, disabled, OptionT.run_failure, guard]
public theorem checkedHolds_exact {routes : Array UInt64} {counts : Array (UInt64 × Nat)}
    {rows : Array RouteHold} (read : checkedHolds routes counts = some rows) :
    rows.map (·.claimant) = routes ∧ rows.map (fun row => (row.claimant, row.held)) = counts := by
  simp only [checkedHolds] at read; split at read <;> try contradiction
  cases read; exact ⟨by assumption, by simp [Array.map_map, Function.comp_def]⟩
public theorem readRouteHolds_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.readRouteHolds = false) :
    readRouteHolds sqlite config lineage identity = pure none := by
  simp [readRouteHolds, disabled, OptionT.run_failure, guard]

section
set_option experimental.vcgen true
/-- An affirmative observation uses this exact worker and both original pins. -/
public theorem checkRoute_answered (history scope : String) (worker : NamedRealizationConsumer.Route)
    (remaining : Nat) {s t : Hydra.WP.World} {row : RouteObservation}
    (read : checkRoute history scope worker remaining s = .ok row t) (answer : row.response = .answered) :
    row.claimant = worker.claimant ∧
      Agent.Grpc.RouteCheck.client
        ⟨worker.host, worker.port.toUInt16, min remaining (min 500 (worker.timeoutMs.getD 500))⟩
        ⟨history, scope, worker.claimant⟩ s = .ok true t := by
  apply Triple.of_ok read; unfold checkRoute; vcgen <;> grind
public theorem readRouteChecks_disabled (config : Config) (history scope : String) (cursor : Std.Mutex Nat)
    (disabled : config.readRouteChecks = false) :
    readRouteChecks config history scope cursor = pure none := by
  simp [readRouteChecks, disabled, OptionT.run_failure, guard]
/-- Every enabled result has the ordered roster of the activation at open,
even if all meters were unavailable. Each successful cut checks that same
history, worker scope and pool after the samples. -/
public theorem readRouteLoads_exact {sqlite : System.FilePath} {config : Config}
    {lineage : LedgerLineage} {identity : String} {rows : Array RouteLoad} {s t : Hydra.WP.World}
    (ok : readRouteLoads sqlite config lineage identity s = .ok (some rows) t) :
    config.realizationRoutes = some (rows.map (·.claimant)) ∧
    ∃ manifest, config.routeLoads = some manifest ∧ manifest.history = lineage.identity ∧
      manifest.scope = identity ∧
      RouteLoad.observe manifest.sources readMeter (loadGuard sqlite config lineage identity)
        RouteLoad.utcMs s = .ok rows t := by
  suffices h : ∃ manifest, config.routeLoads = some manifest ∧ config.checkLoads lineage.identity identity = .ok () ∧
      RouteLoad.observe manifest.sources readMeter (loadGuard sqlite config lineage identity) RouteLoad.utcMs s = .ok rows t by
    rcases h with ⟨manifest, h_man, h_chk, h_meas⟩
    unfold Config.checkLoads at h_chk; rw [h_man] at h_chk
    cases roster : config.schedulerRoster <;> rw [roster] at h_chk; · cases h_chk
    obtain ⟨history, scope, ordered⟩ := RouteLoad.Manifest.bound h_chk
    refine ⟨?_, manifest, h_man, history, scope, h_meas⟩
    simp only [Config.realizationRoutes, roster, (RouteLoad.observe_exact h_meas).1]
    simpa [Array.map_map, Function.comp_def, RouteLoad.address] using (congrArg (Array.map Prod.fst) ordered).symm
  unfold readRouteLoads at ok; apply Triple.of_OptionT_some ok; vcgen <;> subst_vars
  · rename_i h_man h_chk _ _ h_obs
    simp only [OptionT.run_mk, OptionT.run_lift, EIO.pure_ok_iff, EIO.bind_ok_iff] at h_man h_obs
    obtain ⟨h_man_eq, rfl⟩ := h_man; obtain ⟨_, _, h_meas, h_some, rfl⟩ := h_obs; cases h_some
    exact ⟨_, h_man_eq, h_chk, h_meas⟩
  · rename_i h_fail _; rw [OptionT.run_failure] at h_fail; exact absurd (EIO.pure_ok h_fail).1 (by simp)
public theorem readRouteLoads_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.routeLoads = none) :
    readRouteLoads sqlite config lineage identity = pure none := by
  simp [readRouteLoads, disabled, OptionT.run_bind, OptionT.run_mk]
/-- A reported count vector comes from the enabled reader, with exactly
the configured claimants and the complete provider response in order. -/
public theorem readRouteHolds_exact {sqlite : System.FilePath} {config : Config}
    {lineage : LedgerLineage} {identity : String} {rows : Array RouteHold} {s t : Hydra.WP.World}
    (read : readRouteHolds sqlite config lineage identity s = .ok (some rows) t) :
    config.readRouteHolds = true ∧ config.realizationRoutes = some (rows.map (·.claimant)) ∧
    ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger lineage identity config.pool
      DurableQueue.firstRealization DurableQueue.lastRealization (rows.map (·.claimant)) s =
        .ok (rows.map (fun row => (row.claimant, row.held))) t := by
  suffices h : ∃ routes raw, config.readRouteHolds = true ∧ config.realizationRoutes = some routes ∧
      ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger lineage identity config.pool
        DurableQueue.firstRealization DurableQueue.lastRealization routes s = .ok raw t ∧
      checkedHolds routes raw = some rows by
    rcases h with ⟨routes, raw, h_guard, h_routes, h_counts, h_chk⟩
    obtain ⟨ids, values⟩ := checkedHolds_exact h_chk; rw [ids, values]; exact ⟨h_guard, h_routes, h_counts⟩
  unfold readRouteHolds at read; apply Triple.of_OptionT_some read; vcgen; subst_vars
  rename_i h_guard _ h_routes _ h_counts _ h_raw _ _ h_chk
  obtain ⟨h_guard_eq, rfl⟩ := OptionT.guard_some h_guard
  simp only [OptionT.run_mk, OptionT.run_lift, EIO.pure_ok_iff, EIO.bind_ok_iff] at h_routes h_counts h_raw h_chk
  obtain ⟨h_routes_eq, rfl⟩ := h_routes; obtain ⟨counts', _, h_counts_ok, h_c, rfl⟩ := h_counts
  cases h_c; obtain ⟨h_toOpt, rfl⟩ := h_raw; obtain ⟨h_chk_eq, rfl⟩ := h_chk
  cases counts with
  | error => simp [Except.toOption] at h_toOpt
  | ok _ =>
    simp only [Except.toOption, Option.some.injEq] at h_toOpt; subst h_toOpt
    exact ⟨_, _, by simpa using h_guard_eq, h_routes_eq, EIO.lift_toBaseIO_ok h_counts_ok, h_chk_eq⟩
/-- Opening a named queue checks the roster and installs the hold and load readers
with the lineage and worker scope returned by this same open. -/
public theorem openSQLiteWithIdentity_observations {sqlite database : System.FilePath} {config : Config}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {gateway : Gateway} {lineage : LedgerLineage} {identity : String} {s t : Hydra.WP.World}
    (opened : openSQLiteWithIdentity sqlite database config registry encode s =
      .ok (gateway, lineage, identity) t) :
    config.checkRoster database = .ok () ∧
    gateway.routeHolds = readRouteHolds sqlite config lineage identity ∧
    config.checkLoads lineage.identity identity = .ok () ∧
    gateway.routeLoads = readRouteLoads sqlite config lineage identity := by
  unfold openSQLiteWithIdentity at opened
  split at opened <;> [skip; exact (EIO.throw_bind_ok_absurd opened).elim]
  obtain ⟨_, _, hroster, opened⟩ := EIO.bind_ok opened; iterate 6 obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
  obtain ⟨store, _, _, opened⟩ := EIO.bind_ok opened; iterate 6 obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
  dsimp only at opened; cases hlin : store.authority.lineage <;> rw [hlin] at opened
  · exact (EIO.throw_ok_absurd opened).elim
  obtain ⟨_, _, hloads, opened⟩ := EIO.bind_ok opened; obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
  obtain ⟨hret, _⟩ := EIO.pure_ok opened; cases hret
  exact ⟨(IO.ofExcept_ok hroster).1, rfl, (IO.ofExcept_ok hloads).1, rfl⟩
end

public theorem openSQLiteWithIdentity_holds {sqlite database : System.FilePath} {config : Config}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {gateway : Gateway} {lineage : LedgerLineage} {identity : String} {s t : Hydra.WP.World}
    (opened : openSQLiteWithIdentity sqlite database config registry encode s =
      .ok (gateway, lineage, identity) t) :
    config.checkRoster database = .ok () ∧
    gateway.routeHolds = readRouteHolds sqlite config lineage identity :=
  let h := openSQLiteWithIdentity_observations opened; ⟨h.1, h.2.1⟩
end Hydra.Web.Jobsets.NamedQueue
