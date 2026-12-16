import HydraWeb.Jobsets.Remote
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History

/-! Sample the whole named pool from a gateway with no matching jobs. -/

open Hydra.Web.Jobsets Hydra.Completion Lean

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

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
    openScheduledService #[] {
      evaluator := some ⟨"origin", "127.0.0.1", 50060, none⟩
      registry := .sqlite (ledger.addExtension "registry") (some sqlite)
      namedQueue := some queue } (some tool)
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
  for (table, column) in [("hydra_resource_reserved_scope", "name"),
      ("hydra_resource_reserved_lineage", "identity"), ("hydra_resource_worker_scope", "identity")] do
    let saved ← SQLiteHistory.query sqlite ledger s!"SELECT hex({column}) FROM {table};"
    discard <| SQLiteHistory.query sqlite ledger s!"UPDATE {table} SET {column}=randomblob(32);"
    check ((← read) == .null && (← holds) == .null) s!"accepted changed {table}"
    discard <| SQLiteHistory.query sqlite ledger s!"UPDATE {table} SET {column}=X'{saved}';"
    expectHolds 0 1
  IO.FS.removeFile ledger
  check ((← read) == .null && (← holds) == .null && !(← ledger.pathExists)) "missing ledger recreated"
