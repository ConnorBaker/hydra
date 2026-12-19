module

public import HydraWeb.Jobsets.NamedQueue
public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerRpc.NamedObservation
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoverySQLite.Recovery.DirectObservation
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraCompletionSQLite.ResourceReserved
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueueSQLite.DurableQueue.Capacity
public import HydraQueueSQLite.DurableQueue.Identity
public import HydraAdmission.EvaluationEnrollment
public import HydraAdmission.EvaluationEnrollment.Selection
public import HydraAdmissionSQLite.GrantProposalJournal
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraRegistrySQLite.RealizationRegistration
public import HydraWeb.Jobsets.Durable
public import HydraWeb.Jobsets.SQLiteMode
public import HydraWeb.Jobsets.NamedResult
public import HydraWeb.Jobsets.RouteLoad
public import HydraQueueSQLite.NamedRealizationConsumer
public import HydraTransport.Grpc
import HydraFoundationProof.WP
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
public import HydraWebGatewayLaws.Jobsets.NamedResult.Runtime
public import HydraWebGatewayLaws.Jobsets.RouteLoad
import all HydraWeb.Jobsets.NamedQueue
import all HydraWeb.Jobsets.RouteLoad
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.NamedResult
import all HydraWeb.Jobsets.SQLiteMode
import all HydraQueueSQLite.NamedRealizationConsumer
import all HydraWebGatewayLaws.Jobsets.RouteLoad

namespace Hydra.Web.Jobsets.NamedQueue

open Lean Hydra.Jobset Hydra.Controller Hydra.Completion

open Hydra.Controller.RealizationHandoff (SelectedIntent)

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
  unfold readResources readResourcesM
  dsimp only [ReaderT.run]
  simp only [disabled, OptionT.run_bind, guard, failure, Alternative.failure, OptionT.fail,
    OptionT.run_mk, Option.elimM, Option.elim, Bool.false_eq_true, ↓reduceIte, pure_bind]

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
  unfold readRouteHolds readRouteHoldsM
  dsimp only [ReaderT.run]
  simp only [disabled, OptionT.run_bind, guard, failure, Alternative.failure, OptionT.fail,
    OptionT.run_mk, Option.elimM, Option.elim, Bool.false_eq_true, ↓reduceIte, pure_bind]

/-- An affirmative observation uses this exact worker and both original pins. -/
public theorem checkRoute_answered (history scope : String) (worker : NamedRealizationConsumer.Route)
    (remaining : Nat) {s t : ST.Internal.Void IO.RealWorld} {row : RouteObservation}
    (read : checkRoute history scope worker remaining s = .ok row t)
    (answer : row.response = .answered) :
    row.claimant = worker.claimant ∧
      Agent.Grpc.RouteCheck.client
        ⟨worker.host, worker.port.toUInt16, min remaining (min 500 (worker.timeoutMs.getD 500))⟩
        ⟨history, scope, worker.claimant⟩ s = .ok true t := by
  unfold checkRoute at read
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : ST.Internal.Void IO.RealWorld}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨reply, w, call, read⟩ := step read
  have hok : RouteObservation.mk worker.claimant (if reply then .answered else .unconfirmed) = row ∧ w = t := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok read; vcgen <;> simp_all
  obtain ⟨rfl, rfl⟩ := hok
  cases reply
  · contradiction
  · exact ⟨rfl, call⟩

public theorem readRouteChecks_disabled (config : Config) (history scope : String) (cursor : Std.Mutex Nat)
    (disabled : config.readRouteChecks = false) :
    readRouteChecks config history scope cursor = pure none := by
  unfold readRouteChecks readRouteChecksM
  simp only [disabled, OptionT.run_bind, guard, failure, Alternative.failure, OptionT.fail,
    OptionT.run_mk, Option.elimM, Option.elim, Bool.false_eq_true, ↓reduceIte, pure_bind]

/-- Every enabled result has the ordered roster of the activation at open,
even if all meters were unavailable. Each successful cut checks that same
history, worker scope and pool after the samples. -/
public theorem readRouteLoads_exact {sqlite : System.FilePath} {config : Config}
    {lineage : LedgerLineage} {identity : String} {rows : Array RouteLoad}
    {s t : ST.Internal.Void IO.RealWorld}
    (ok : readRouteLoads sqlite config lineage identity s = .ok (some rows) t) :
    config.realizationRoutes = some (rows.map (·.claimant)) ∧
    ∃ manifest, config.routeLoads = some manifest ∧ manifest.history = lineage.identity ∧
      manifest.scope = identity ∧
      RouteLoad.observe manifest.sources readMeter (loadGuard sqlite config lineage identity)
        RouteLoad.utcMs s = .ok rows t := by
  unfold readRouteLoads readRouteLoadsM at ok
  dsimp only [ReaderT.run] at ok
  cases disclosed : config.routeLoads with
  | none =>
    rw [disclosed] at ok
    simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, Option.elim_none, pure_bind] at ok
    exfalso
    have hnone : (pure none : IO (Option (Array RouteLoad))) s = .ok (some rows) t → False := by
      intro h; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok h; vcgen; simp_all
    exact hnone ok
  | some manifest =>
    rw [disclosed] at ok
    simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, Option.elim_some, pure_bind] at ok
    cases valid : config.checkLoads lineage.identity identity with
    | error e =>
      rw [valid] at ok
      simp only [OptionT.run_failure] at ok
      exfalso
      have hnone : (pure none : IO (Option (Array RouteLoad))) s = .ok (some rows) t → False := by
        intro h; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok h; vcgen; simp_all
      exact hnone ok
    | ok value =>
      rw [valid] at ok
      cases value
      simp only [OptionT.run_lift] at ok
      rw [show (loadGuardM { sqlite := sqlite, config := config, lineage := lineage, identity := identity }) =
        loadGuard sqlite config lineage identity from rfl] at ok
      have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : ST.Internal.Void IO.RealWorld}
          (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
      obtain ⟨rows', w, measured, ok⟩ := step ok
      have hok : some rows' = some rows ∧ w = t := by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok ok; vcgen <;> simp_all
      obtain ⟨hrows, rfl⟩ := hok
      cases hrows
      unfold Config.checkLoads at valid
      rw [disclosed] at valid
      dsimp only at valid
      cases roster : config.schedulerRoster <;> rw [roster] at valid
      case none => cases valid
      obtain ⟨history, scope, ordered⟩ := RouteLoad.Manifest.bound valid
      refine ⟨?_, manifest, rfl, history, scope, measured⟩
      have ids := congrArg (Array.map Prod.fst) ordered
      simp [Config.realizationRoutes, roster, (RouteLoad.observe_exact measured).1]
      simpa [Array.map_map, Function.comp_def, RouteLoad.address] using ids.symm

public theorem readRouteLoads_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.routeLoads = none) :
    readRouteLoads sqlite config lineage identity = pure none := by
  unfold readRouteLoads readRouteLoadsM
  dsimp only [ReaderT.run]
  simp only [disabled, OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind]
  rfl

/-- A reported count vector comes from the enabled reader, with exactly
the configured claimants and the complete provider response in order. -/
public theorem readRouteHolds_exact {sqlite : System.FilePath} {config : Config}
    {lineage : LedgerLineage} {identity : String} {rows : Array RouteHold}
    {s t : ST.Internal.Void IO.RealWorld}
    (read : readRouteHolds sqlite config lineage identity s = .ok (some rows) t) :
    config.readRouteHolds = true ∧ config.realizationRoutes = some (rows.map (·.claimant)) ∧
    ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger lineage identity config.pool
      DurableQueue.firstRealization DurableQueue.lastRealization (rows.map (·.claimant)) s =
        .ok (rows.map (fun row => (row.claimant, row.held))) t := by
  unfold readRouteHolds readRouteHoldsM at read
  dsimp only [ReaderT.run] at read
  cases enabled : config.readRouteHolds with
  | false =>
    simp only [enabled, OptionT.run_bind, guard, failure, Alternative.failure, OptionT.fail,
      OptionT.run_mk, Option.elimM, Option.elim, Bool.false_eq_true, ↓reduceIte, pure_bind] at read
    exfalso
    have hnone : (pure none : IO (Option (Array RouteHold))) s = .ok (some rows) t → False := by
      intro h; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok h; vcgen; simp_all
    exact hnone read
  | true =>
    simp only [enabled, OptionT.run_bind, guard, OptionT.run_mk, Option.elimM,
      ↓reduceIte, pure_bind] at read
    cases roster : config.realizationRoutes with
    | none =>
      rw [roster] at read
      simp only [Option.elim_none] at read
      exfalso
      have hnone : (pure none : IO (Option (Array RouteHold))) s = .ok (some rows) t → False := by
        intro h; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok h; vcgen; simp_all
      exact hnone read
    | some routes =>
      rw [roster] at read
      simp only [Option.elim_some] at read
      rw [OptionT.run_lift, bind_assoc] at read
      let query := ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger lineage identity
        config.pool DurableQueue.firstRealization DurableQueue.lastRealization routes
      have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : ST.Internal.Void IO.RealWorld}
          (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
      obtain ⟨rawRes, w', raw, done⟩ := step read
      simp only [pure_bind, Option.elim_some] at done
      change (liftM query.toBaseIO : IO _) s = _ at raw
      cases call : query s with
      | error e u =>
        have hraw : rawRes = .error e ∧ w' = u := by
          have hq : (liftM query.toBaseIO : IO _) s = .ok (.error e) u := by
            have he := Hydra.WP.EIO.toBaseIO_eq_error.mpr call
            open Hydra.WP Std.WP in set_option experimental.vcgen true in
            exact Triple.ok_of (by vcgen <;> simp_all [query])
          rw [hq] at raw
          open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok raw; vcgen <;> simp_all
        obtain ⟨rfl, _⟩ := hraw
        dsimp only [Option.elim, Except.toOption] at done
        exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok done; vcgen; simp_all
      | ok counts u =>
        have hraw : rawRes = .ok counts ∧ w' = u := by
          have hq : (liftM query.toBaseIO : IO _) s = .ok (.ok counts) u := by
            have he := Hydra.WP.EIO.toBaseIO_eq_ok.mpr call
            open Hydra.WP Std.WP in set_option experimental.vcgen true in
            exact Triple.ok_of (by vcgen <;> simp_all [query])
          rw [hq] at raw
          open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok raw; vcgen <;> simp_all
        obtain ⟨rfl, hu⟩ := hraw
        dsimp only [Option.elim, Except.toOption] at done
        have hdone : checkedHolds routes counts = some rows ∧ w' = t := by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok done; vcgen <;> simp_all
        obtain ⟨ok, ht⟩ := hdone
        have hut : u = t := hu.symm.trans ht
        subst hut
        obtain ⟨ids, values⟩ := checkedHolds_exact ok
        rw [ids, values]
        exact ⟨rfl, rfl, call⟩

set_option maxRecDepth 2048 in

/-- Opening a named queue checks the roster and installs the hold and load readers
with the lineage and worker scope returned by this same open. -/
public theorem openSQLiteWithIdentity_observations {sqlite database : System.FilePath} {config : Config}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {gateway : Gateway} {lineage : LedgerLineage} {identity : String}
    {s t : ST.Internal.Void IO.RealWorld}
    (opened : openSQLiteWithIdentity sqlite database config registry encode s =
      .ok (gateway, lineage, identity) t) :
    config.checkRoster database = .ok () ∧
    gateway.routeHolds = readRouteHolds sqlite config lineage identity ∧
    config.checkLoads lineage.identity identity = .ok () ∧
    gateway.routeLoads = readRouteLoads sqlite config lineage identity := by
  unfold openSQLiteWithIdentity at opened
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : ST.Internal.Void IO.RealWorld}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  split at opened
  case isFalse => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok opened; vcgen
  obtain ⟨_, _, valid, opened⟩ := step opened
  constructor
  · cases check : config.checkRoster database with
    | error e =>
      rw [check] at valid
      exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok valid; vcgen; simp_all
    | ok u => cases u; rfl
  · dsimp only at opened
    iterate 6
      obtain ⟨_, _, _, opened⟩ := step opened
    obtain ⟨store, _, _, opened⟩ := step opened
    obtain ⟨_, _, _, opened⟩ := step opened
    obtain ⟨id', _, _, opened⟩ := step opened
    iterate 4
      obtain ⟨_, _, _, opened⟩ := step opened
    cases pin : store.authority.lineage with
    | none =>
      rw [pin] at opened
      exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok opened; vcgen
    | some lin' =>
      rw [pin] at opened
      obtain ⟨_, _, checked, opened⟩ := step opened
      obtain ⟨_, _, _, opened⟩ := step opened
      have hok : gateway.routeHolds = readRouteHolds sqlite config lineage identity ∧
          gateway.routeLoads = readRouteLoads sqlite config lineage identity ∧
          lin' = lineage ∧ id' = identity := by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in
        apply Triple.of_ok opened
        vcgen
        all_goals
          rename_i heq _
          obtain ⟨hgw, rfl, rfl⟩ := Prod.mk.inj heq
          first | exact rfl | exact hgw ▸ rfl
      obtain ⟨hholds, hloads, hlin, hid⟩ := hok
      rw [hlin, hid] at checked
      refine ⟨hholds, ?_, hloads⟩
      cases check : config.checkLoads lineage.identity identity <;> rw [check] at checked
      · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok checked; vcgen; simp_all

public theorem openSQLiteWithIdentity_holds {sqlite database : System.FilePath} {config : Config}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {gateway : Gateway} {lineage : LedgerLineage} {identity : String}
    {s t : ST.Internal.Void IO.RealWorld}
    (opened : openSQLiteWithIdentity sqlite database config registry encode s =
      .ok (gateway, lineage, identity) t) :
    config.checkRoster database = .ok () ∧
    gateway.routeHolds = readRouteHolds sqlite config lineage identity := by
  obtain ⟨roster, holds, _⟩ := openSQLiteWithIdentity_observations opened
  exact ⟨roster, holds⟩

end Hydra.Web.Jobsets.NamedQueue
