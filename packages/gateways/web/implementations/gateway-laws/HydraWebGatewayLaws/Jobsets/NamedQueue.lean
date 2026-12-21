module

public import HydraWeb.Jobsets.NamedQueue
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
public import HydraWebGatewayLaws.Jobsets.NamedResult.Runtime
public import HydraWebGatewayLaws.Jobsets.RouteLoad
public import HydraFoundationProof.WP
import all HydraWeb.Jobsets.NamedQueue
import all HydraWeb.Jobsets.RouteLoad
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.NamedResult
import all HydraWeb.Jobsets.SQLiteMode
import all HydraQueueSQLite.NamedRealizationConsumer

namespace Hydra.Web.Jobsets.NamedQueue

open Lean Hydra.Jobset Hydra.Controller Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.WP Std.WP

/-- Every accepted roster restart retains exactly the ordered alternatives
whose journal differs from the parent's. -/
public theorem restartSchedule_alternatives (first : EvaluationEnrollment.Alternative) (others : Array EvaluationEnrollment.Alternative)
    (previous : String) (fresh : ProducerBinding) (next : EvaluationEnrollment.Alternative) (rest : Array EvaluationEnrollment.Alternative) :
    restartSchedule (.alternatives first others) previous fresh = some (.alternatives next rest) ↔
      (first :: others.toList).filter (·.authority != previous) = next :: rest.toList := by
  unfold restartSchedule
  dsimp only
  cases h : (first :: others.toList).filter (·.authority != previous) with
  | nil => simp
  | cons head tail => simp [← Array.toList_inj]

/-- A single target requires a protected authority distinct from the parent. -/
public theorem restartSchedule_single (placement : EvaluationEnrollment.Placement) (previous : String)
    (fresh : ProducerBinding) :
    restartSchedule (.single placement) previous fresh = some (.single placement) ↔
      ∃ authority, fresh.authority = some authority ∧
        Evaluator.JournalAuthority.valid authority ∧ authority ≠ previous := by
  unfold restartSchedule
  cases h : fresh.authority with
  | none => simp
  | some authority =>
    simp [guard]
    split <;> simp_all
    assumption

/-- A disabled publication performs no capacity observation. -/
public theorem readResources_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.readCapacity = false) :
    readResources sqlite config lineage identity = pure none := by
  simp [readResources, disabled, OptionT.run_failure, guard]

public theorem checkedHolds_exact {routes : Array UInt64} {counts : Array (UInt64 × Nat)}
    {rows : Array RouteHold} (read : checkedHolds routes counts = some rows) :
    rows.map (·.claimant) = routes ∧ rows.map (fun row => (row.claimant, row.held)) = counts := by
  simp only [checkedHolds] at read
  split at read
  · cases read
    exact ⟨by assumption, by simp [Array.map_map, Function.comp_def]⟩
  · contradiction

public theorem readRouteHolds_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.readRouteHolds = false) :
    readRouteHolds sqlite config lineage identity = pure none := by
  simp [readRouteHolds, disabled, OptionT.run_failure, guard]

section
set_option experimental.vcgen true

/-- An affirmative observation uses this exact worker and both original pins. -/
public theorem checkRoute_answered (history scope : String) (worker : NamedRealizationConsumer.Route)
    (remaining : Nat) {s t : Hydra.WP.World} {row : RouteObservation}
    (read : checkRoute history scope worker remaining s = .ok row t)
    (answer : row.response = .answered) :
    row.claimant = worker.claimant ∧
      Agent.Grpc.RouteCheck.client
        ⟨worker.host, worker.port.toUInt16, min remaining (min 500 (worker.timeoutMs.getD 500))⟩
        ⟨history, scope, worker.claimant⟩ s = .ok true t := by
  apply Triple.of_ok read
  unfold checkRoute
  vcgen <;> grind

public theorem readRouteChecks_disabled (config : Config) (history scope : String) (cursor : Std.Mutex Nat)
    (disabled : config.readRouteChecks = false) :
    readRouteChecks config history scope cursor = pure none := by
  simp [readRouteChecks, disabled, OptionT.run_failure, guard]

/-- Every enabled result has the ordered roster of the activation at open,
even if all meters were unavailable. Each successful cut checks that same
history, worker scope and pool after the samples. -/
public theorem readRouteLoads_exact {sqlite : System.FilePath} {config : Config}
    {lineage : LedgerLineage} {identity : String} {rows : Array RouteLoad}
    {s t : Hydra.WP.World}
    (ok : readRouteLoads sqlite config lineage identity s = .ok (some rows) t) :
    config.realizationRoutes = some (rows.map (·.claimant)) ∧
    ∃ manifest, config.routeLoads = some manifest ∧ manifest.history = lineage.identity ∧
      manifest.scope = identity ∧
      RouteLoad.observe manifest.sources readMeter (loadGuard sqlite config lineage identity)
        RouteLoad.utcMs s = .ok rows t := by
  suffices h : ∃ manifest, config.routeLoads = some manifest ∧
      config.checkLoads lineage.identity identity = .ok () ∧
      RouteLoad.observe manifest.sources readMeter (loadGuard sqlite config lineage identity)
        RouteLoad.utcMs s = .ok rows t by
    rcases h with ⟨manifest, h_man, h_chk, h_meas⟩
    unfold Config.checkLoads at h_chk
    rw [h_man] at h_chk
    cases roster : config.schedulerRoster <;> rw [roster] at h_chk
    · cases h_chk
    obtain ⟨history, scope, ordered⟩ := RouteLoad.Manifest.bound h_chk
    refine ⟨?_, manifest, h_man, history, scope, h_meas⟩
    have ids := congrArg (Array.map Prod.fst) ordered
    simp only [Config.realizationRoutes, roster, (RouteLoad.observe_exact h_meas).1]
    simpa [Array.map_map, Function.comp_def, RouteLoad.address] using ids.symm
  unfold readRouteLoads at ok
  apply Triple.of_OptionT_some ok
  vcgen <;> subst_vars
  · rename_i h_man h_chk _ _ h_obs
    simp only [OptionT.run_mk, OptionT.run_lift, EIO.pure_ok_iff, EIO.bind_ok_iff] at h_man h_obs
    obtain ⟨h_man_eq, rfl⟩ := h_man
    obtain ⟨_, _, h_meas, h_some, rfl⟩ := h_obs
    cases h_some
    exact ⟨_, h_man_eq, h_chk, h_meas⟩
  · rename_i h_fail _
    rw [OptionT.run_failure] at h_fail
    exact absurd (EIO.pure_ok h_fail).1 (by simp)

public theorem readRouteLoads_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.routeLoads = none) :
    readRouteLoads sqlite config lineage identity = pure none := by
  simp [readRouteLoads, disabled, OptionT.run_bind, OptionT.run_mk]

/-- A reported count vector comes from the enabled reader, with exactly
the configured claimants and the complete provider response in order. -/
public theorem readRouteHolds_exact {sqlite : System.FilePath} {config : Config}
    {lineage : LedgerLineage} {identity : String} {rows : Array RouteHold}
    {s t : Hydra.WP.World}
    (read : readRouteHolds sqlite config lineage identity s = .ok (some rows) t) :
    config.readRouteHolds = true ∧ config.realizationRoutes = some (rows.map (·.claimant)) ∧
    ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger lineage identity config.pool
      DurableQueue.firstRealization DurableQueue.lastRealization (rows.map (·.claimant)) s =
        .ok (rows.map (fun row => (row.claimant, row.held))) t := by
  suffices h : ∃ routes raw, config.readRouteHolds = true ∧
      config.realizationRoutes = some routes ∧
      ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger lineage identity config.pool
        DurableQueue.firstRealization DurableQueue.lastRealization routes s = .ok raw t ∧
      checkedHolds routes raw = some rows by
    rcases h with ⟨routes, raw, h_guard, h_routes, h_counts, h_chk⟩
    obtain ⟨ids, values⟩ := checkedHolds_exact h_chk
    rw [ids, values]
    exact ⟨h_guard, h_routes, h_counts⟩
  unfold readRouteHolds at read
  apply Triple.of_OptionT_some read
  vcgen; subst_vars
  rename_i h_guard _ h_routes _ h_counts _ h_raw _ _ h_chk
  obtain ⟨h_guard_eq, rfl⟩ := OptionT.guard_some h_guard
  simp only [OptionT.run_mk, OptionT.run_lift, EIO.pure_ok_iff, EIO.bind_ok_iff] at h_routes h_counts h_raw h_chk
  obtain ⟨h_routes_eq, rfl⟩ := h_routes
  obtain ⟨counts', _, h_counts_ok, h_c, rfl⟩ := h_counts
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
    {gateway : Gateway} {lineage : LedgerLineage} {identity : String}
    {s t : Hydra.WP.World}
    (opened : openSQLiteWithIdentity sqlite database config registry encode s =
      .ok (gateway, lineage, identity) t) :
    config.checkRoster database = .ok () ∧
    gateway.routeHolds = readRouteHolds sqlite config lineage identity ∧
    config.checkLoads lineage.identity identity = .ok () ∧
    gateway.routeLoads = readRouteLoads sqlite config lineage identity := by
  unfold openSQLiteWithIdentity at opened
  split at opened <;> [skip; exact (EIO.throw_bind_ok_absurd opened).elim]
  obtain ⟨_, _, hroster, opened⟩ := EIO.bind_ok opened
  iterate 6 obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
  obtain ⟨store, _, _, opened⟩ := EIO.bind_ok opened
  iterate 6 obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
  dsimp only at opened
  cases hlin : store.authority.lineage <;> rw [hlin] at opened
  · exact (EIO.throw_ok_absurd opened).elim
  obtain ⟨_, _, hloads, opened⟩ := EIO.bind_ok opened
  obtain ⟨_, _, _, opened⟩ := EIO.bind_ok opened
  obtain ⟨hret, _⟩ := EIO.pure_ok opened
  cases hret
  exact ⟨(IO.ofExcept_ok hroster).1, rfl, (IO.ofExcept_ok hloads).1, rfl⟩

end

public theorem openSQLiteWithIdentity_holds {sqlite database : System.FilePath} {config : Config}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {gateway : Gateway} {lineage : LedgerLineage} {identity : String}
    {s t : Hydra.WP.World}
    (opened : openSQLiteWithIdentity sqlite database config registry encode s =
      .ok (gateway, lineage, identity) t) :
    config.checkRoster database = .ok () ∧
    gateway.routeHolds = readRouteHolds sqlite config lineage identity := by
  obtain ⟨roster, holds, _⟩ := openSQLiteWithIdentity_observations opened
  exact ⟨roster, holds⟩

end Hydra.Web.Jobsets.NamedQueue
