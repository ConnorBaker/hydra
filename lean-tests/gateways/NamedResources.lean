import HydraWeb.Jobsets.Remote
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History
import HydraWebGatewayLaws.Jobsets.Remote
import HydraTestSupport.Assertions

/-! Sample the whole named pool from a gateway with no matching jobs. -/

open Hydra.Web.Jobsets Hydra.Completion Lean
open Hydra.TestSupport (check)

private def maximum : Nat := 9223372036854775807

def main (args : List String) : IO Unit := do
  let [tool, path] := args | throw (IO.userError "expected SQLITE LEDGER")
  let sqlite := System.FilePath.mk tool
  let ledger := System.FilePath.mk path
  let limits : Array ResourceReservation.Limit := #[⟨"zero", 0⟩, ⟨"build", maximum⟩]
  let config := Json.mkObj [
    ("ledger", toJson ledger), ("pool", toJson "fixture"), ("resourceLimits", toJson limits),
    ("evaluationPlacement", ← IO.ofExcept (Json.parse
      "{\"worker\":\"producer\",\"operation\":\"17\",\"claimant\":\"7\",\"demand\":[{\"name\":\"build\",\"units\":1}]}"))]
  let parse := fun json => fromJson? (α := NamedQueue.Config) json
  check (!(parse (config.setObjVal! "readCapacity" .null)).isOk) "null permitted as a switch"
  check (!(parse (config.setObjVal! "readRouteChecks" .null)).isOk) "null permitted as route switch"
  check (!(parse (config.setObjVal! "readRouteHolds" .null)).isOk) "null permitted as hold switch"
  let service := fun json => do
    let queue ← IO.ofExcept (parse json)
    let remote ← IO.ofExcept <| RemoteConfig.check {
      registry := .sqlite (ledger.addExtension "registry") (some sqlite)
      evaluator := some ⟨"origin", "127.0.0.1", 50060, none⟩, namedQueue := some queue }
    openScheduledService #[] remote (some tool)
  -- Result lookups do not advertise the scheduler's execution roster.
  let route := fun (id : String) => Json.mkObj [
    ("claimant", toJson id), ("host", toJson "127.0.0.1"), ("port", toJson 50061)]
  let readers := config.setObjVal! "resultWorkers" (.arr #[route "23"])
  check (← (← service readers).operations).realizationRoutes.isNone "advertised a historical reader"
  let roster := Json.mkObj [
    ("ledger", toJson ledger), ("registrations", toJson (ledger.addExtension "registry")),
    ("pool", toJson "fixture"), ("resourceLimits", toJson limits.reverse),
    ("realizationWorkers", .arr #[route "19", route "7"])]
  let enabledChecks := readers.setObjVal! "readRouteChecks" (toJson true)
  let .error _ ← (service enabledChecks).toBaseIO
    | throw (IO.userError "result readers authorized route checks without a roster")
  let withHolds := readers.setObjVal! "readRouteHolds" (toJson true)
  let .error _ ← (service withHolds).toBaseIO
    | throw (IO.userError "result readers authorized holds without a roster")
  let inspect := fun json => service (readers.setObjVal! "schedulerRoster" json)
  let status ← (← inspect roster).operations
  check status.realizationLoads.isNone "load readings enabled by default"
  check status.realizationHolds.isNone "hold counts enabled by default"
  check ((NamedQueue.checkedHolds #[] #[]).isSome &&
    (NamedQueue.checkedHolds #[7] #[]).isNone &&
    (NamedQueue.checkedHolds #[7, 19] #[(19, 0), (7, 0)]).isNone)
    "missing or reordered readings masqueraded as zero"
  check status.realizationChecks.isNone "route checks enabled by default"
  check (status.machines.isEmpty && status.resources.isNone &&
    (← IO.ofExcept ((toJson status).getObjVal? "realizationRoutes")) == toJson #["19", "7"])
    "lost scheduler route order or invented executor evidence"
  for (field, value) in [
      ("pool", toJson "other"), ("ledger", toJson (ledger.addExtension "other")),
      ("registrations", toJson ledger), ("resourceLimits", toJson (limits.take 1)),
      ("realizationWorkers", .arr #[]), ("realizationWorkers", .arr #[route "7", route "007"])] do
    let .error _ ← (inspect (roster.setObjVal! field value)).toBaseIO
      | throw (IO.userError s!"accepted invalid scheduler roster {field}")
  let disabled ← service config
  let enabled ← service (config.setObjVal! "readCapacity" (toJson true))
  let read := do
    let ops ← enabled.operations
    IO.ofExcept ((toJson ops).getObjVal? "resources")
  let expect := fun charged => do
    let row := fun (name : String) (limit held : Nat) =>
      Json.mkObj [("name", toJson name), ("capacity", toJson limit), ("charged", toJson held),
        ("free", toJson (limit - held))]
    let observed ← read
    check (observed == .arr #[row "build" maximum charged, row "zero" 0 0])
      s!"unexpected pool observation {observed.compress}"
  expect 0
  let store ← ResourceReservedSQLite.openStore sqlite ledger "fixture" limits
  let key : Key := ⟨123, 0⟩
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"work", #[⟨"build", maximum - 1⟩]⟩)
  store.authority.reserve key
  let .grant (.recorded (.granted n)) ← store.authority.grant key 8 ⟨1, none, descriptor⟩
    | throw (IO.userError "grant missing")
  let .committed ← store.authority.resolve key 1 n .succeeded
    | throw (IO.userError "decision missing")
  check (← disabled.operations).resources.isNone "capacity published by default"
  expect (maximum - 1)
  check (← store.authority.release key n) "settlement failed"
  expect 0
  -- Same claimant in both roles. Count assignments, including prior ones,
  -- irrespective of charged units or completion. Exclude non-roster grants.
  let observer ← service (withHolds.setObjVal! "schedulerRoster" roster)
  let holds := do
    let ops ← observer.operations
    IO.ofExcept ((toJson ops).getObjVal? "realizationHolds")
  let expectHolds := fun (a b : Nat) => do
    let counts ← holds
    let row := fun (id : String) (n : Nat) => Json.mkObj [("claimant", toJson id), ("held", toJson n)]
    check (counts == .arr #[row "19" a, row "7" b]) s!"unexpected realization holds {counts.compress}"
  expectHolds 0 0
  let demand ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"work", #[⟨"build", 3⟩]⟩)
  let grant := fun (k : Key) op claimant previous => do
    store.authority.reserve k
    let .grant (.recorded (.granted assignment)) ← store.authority.grant k op ⟨claimant, previous, demand⟩
      | throw (IO.userError "missing named assignment")
    return assignment
  let first : Key := ⟨9223372036854775808, 0⟩
  let last : Key := ⟨18446744073709551615, 1⟩
  discard <| grant ⟨9223372036854775807, 0⟩ 1 7 none
  discard <| grant ⟨first.request, 1⟩ 2 23 none
  expectHolds 0 0
  let original ← grant first 3 19 none
  let replacement ← grant first 4 7 (some original)
  let .committed ← store.authority.resolve first 7 replacement .succeeded
    | throw (IO.userError "missing terminal replacement")
  discard <| grant last 5 7 none
  expectHolds 1 2
  check (← store.authority.release first replacement) "could not release terminal grant"
  expectHolds 1 1
  check (← store.authority.release first original) "could not release superseded grant"
  expectHolds 0 1
  -- A real file delivery, a throwing reader on the other route, and a
  -- deterministic clock for the two inclusive freshness boundaries.
  let path := ledger.addExtension "sample"
  let meter : Hydra.Scheduler.HeldLoad.Meter :=
    ⟨"native", ⟨"fixture", "daemon", .resourceGroup, some .charged⟩, "invocation", "boot"⟩
  let some now ← RouteLoad.utcMs | throw (IO.userError "missing UTC")
  let pair : Hydra.Controller.Planning.Baseline.Pair :=
    ⟨meter, ⟨"invocation", 10, some 71, none, none⟩, ⟨"invocation", 13, some 75, none, some 0⟩, now⟩
  let classify := fun p => RouteLoad.classify (now + 1) ⟨meter, 1003, 1000⟩ p
  let recent := Hydra.Jobset.LoadSample.recent now 3 4 1334 (some (.charged 0))
  check (classify pair == recent) "rejected inclusive endpoint or lost CPU rounding"
  check (classify {pair with last := {pair.last with cpuUsec := some 71, memoryBytes := none}} ==
    .recent now 3 0 0 none) "lost measured zero or invented memory"
  for invalid in [{pair with meter := {meter with clockId := "other"}},
      {pair with meter := {meter with scope := {meter.scope with identity := "other"}}},
      {pair with first := {pair.first with incarnation := "other"}},
      {pair with last := {pair.last with incarnation := "other"}},
      {pair with first := {pair.first with clockUsec := 13}},
      {pair with last := {pair.last with cpuUsec := none}},
      {pair with first := {pair.first with cpuUsec := some 76}},
      {pair with lastAtMs := now + 2}] do
    check (classify invalid == .rejected) "invalid sample became stale or recent"
  check (RouteLoad.classify (now + 1) ⟨meter, 1002, 1000⟩ pair == .stale now &&
    RouteLoad.classify (now + 1) ⟨meter, 1003, 999⟩ pair == .stale now) "lost an age budget"
  let pin := fun table => SQLiteHistory.query sqlite ledger s!"SELECT lower(hex(identity)) FROM {table};"
  let history ← pin "hydra_resource_reserved_lineage"
  let scope ← pin "hydra_resource_worker_scope"
  let source := fun id file => Json.mkObj [("route", route id), ("population", toJson "daemon"),
    ("meter", Json.mkObj [("expected", toJson meter), ("sample", toJson (file : System.FilePath)),
      ("maxAgeUsec", toJson 120000000), ("persistUsec", toJson 60000000)])]
  let sources := #[source "19" path, source "7" (path.addExtension "missing")]
  let manifest := Json.mkObj [("history", toJson history), ("scope", toJson scope), ("sources", .arr sources)]
  let observe := fun spec => service (((withHolds.setObjVal! "schedulerRoster" roster).setObjVal!
    "routeLoads" spec).setObjVal! "readRouteChecks" (toJson true))
  for bad in [manifest.setObjVal! "history" (toJson scope), manifest.setObjVal! "scope" (toJson history),
      manifest.setObjVal! "sources" (.arr sources.reverse), manifest.setObjVal! "sources" (.arr (sources.take 1)),
      manifest.setObjVal! "sources" (.arr (sources.set! 0 (sources[0]!.setObjVal! "route"
        ((route "19").setObjVal! "host" (toJson "elsewhere")))))] do
    let .error _ ← (observe bad).toBaseIO | throw (IO.userError "accepted crossed meter policy")
  let absent := ledger.addExtension "unprovisioned"
  let fresh := ((readers.setObjVal! "ledger" (toJson absent)).setObjVal! "schedulerRoster"
    (roster.setObjVal! "ledger" (toJson absent))).setObjVal! "routeLoads" manifest
  let .error _ ← (service fresh).toBaseIO | throw (IO.userError "opened an unprovisioned load ledger")
  check (!(← absent.pathExists)) "a failed load preflight provisioned the missing ledger"
  let measured ← observe manifest
  let loads := do
    let ops ← measured.operations
    let some rows := ops.realizationLoads | throw (IO.userError "lost enabled readings")
    check (rows.map (·.claimant) == #[19, 7] && rows[1]?.map (·.sample) == some .unavailable)
      "missing file lost another route"
    let some row := rows[0]? | throw (IO.userError "lost first route")
    return row.sample
  IO.FS.writeFile path pair.encode.compress
  check ((← loads) == recent) "gateway did not read the actual configured file"
  let observations ← measured.operations
  check (observations.realizationChecks == some #[⟨19, .unconfirmed⟩, ⟨7, .unconfirmed⟩] &&
    observations.realizationHolds == some #[⟨19, 0⟩, ⟨7, 1⟩]) "sample changed checks or holds"
  IO.FS.writeFile path "{"
  check ((← loads) == .unavailable) "malformed data became measured zero"
  IO.FS.writeFile path {pair with meter := {meter with clockId := "other"}}.encode.compress
  check ((← loads) == .rejected) "swapped boot identity"
  IO.FS.writeFile path pair.encode.compress
  for (table, column) in [("hydra_resource_reserved_scope", "name"),
      ("hydra_resource_reserved_lineage", "identity"), ("hydra_resource_worker_scope", "identity")] do
    let saved ← SQLiteHistory.query sqlite ledger s!"SELECT hex({column}) FROM {table};"
    discard <| SQLiteHistory.query sqlite ledger s!"UPDATE {table} SET {column}=randomblob(32);"
    check ((← read) == .null && (← holds) == .null) s!"accepted changed {table}"
    check ((← loads) == .unavailable) s!"meter survived changed {table}"
    discard <| SQLiteHistory.query sqlite ledger s!"UPDATE {table} SET {column}=X'{saved}';"
    expectHolds 0 1
  IO.FS.removeFile path
  IO.FS.removeFile ledger
  check ((← read) == .null && (← holds) == .null && !(← ledger.pathExists)) "missing ledger recreated"
