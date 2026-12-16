import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service

/-! A retained realization can wake a cold fleet without advancing the held
cursor, even though no route can serve a command. The scheduler executable
does the admission; the fixture installs only the original registration. -/

open Lean (Json toJson)
open Hydra Hydra.Agent Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Controller.WarmPool.Postgres
open PostgresAdmission.Identity

private def check (ok : Bool) (reason : String) : IO Unit := do
  unless ok do throw (IO.userError reason)

def main (args : List String) : IO Unit := do
  let [scheduler, psql, nix, nixStore, profile, directory] := args
    | throw (IO.userError "expected scheduler, psql, nix, nix-store, service profile and fixture directory")
  let service : Hydra.Sql.Postgres.ServiceTarget := ⟨"cold", profile⟩
  let tx := (service.connection psql).transaction
  let fleet ← Managed.provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 1⟩], String.ofList (List.replicate 64 'a'), #[19]⟩
  let pool ← Managed.reopen tx fleet 19
  let some pin := pool.store.lineage | throw (IO.userError "missing managed history")
  let config : PostgresAdmission.Identity.Config := ⟨pin, ← freshOrigin, fleet.pool, fleet.limits, #[]⟩
  discard <| PostgresJobsetRunRegistry.openWith tx
  let registry ← PostgresRealizationRegistration.openWith tx firstRealization lastRealization
  provisionSource tx config
  provisionLedger tx tx config .managedWarm
  provisionCaller tx tx config .managedWarm
  provisionEnrollment tx tx config .managedWarm
  let identity : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  ExecutorDirectory.Postgres.provision tx identity
  let directoryPort ← ExecutorDirectory.Postgres.openWith tx identity
  let role := ExecutorDirectory.Role.realization 19
  let work ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"fixture", "/nix/store/11111111111111111111111111111111-selected.drv", "out",
      some "/nix/store/00000000000000000000000000000000-expected", some "/nix/store",
      some "local", some "local"⟩)
  let charges : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, charges⟩)
  let placement := Json.mkObj [("id", "local"), ("worker", "worker"), ("claimant", "19"),
    ("operation", "3"), ("descriptor", toJson work), ("demand", toJson charges)]
  let intent : RealizationHandoff.SelectedIntent :=
    ⟨⟨⟨1, 0⟩, ["selected"], "out"⟩, 0,
      (Json.mkObj [("placements", Json.arr #[placement])]).compress.toUTF8⟩
  let .registered key ← registry.ensure intent | throw (IO.userError "missing original registration")
  let call : GrantProposal.Call UInt64 UInt64 String := ⟨key, 3, ⟨19, none, descriptor⟩⟩
  retainUsing .managedWarm tx tx config call ⟨.realization intent, "local", "worker"⟩
  let settings := Json.mkObj [("postgres", toJson service), ("registry", toJson service),
    ("history", toJson fleet.history), ("wireHistory", toJson fleet.wireHistory),
    ("scope", toJson fleet.scope), ("pool", toJson fleet.pool), ("resourceLimits", toJson fleet.limits),
    ("claimants", toJson #["19"]), ("worker", "worker"), ("profile", "fixture"),
    ("route", Json.mkObj [("host", "127.0.0.1"), ("port", toJson (20070 : Nat)), ("claimant", "19")]),
    ("evaluationOrigin", toJson config.origin.evaluation), ("realizationOrigin", toJson config.origin.realization),
    ("admissionBatch", toJson (1 : Nat)), ("realizationBatch", toJson (1 : Nat))]
  let file := (⟨directory⟩ : System.FilePath) / "scheduler.json"
  let run := fun (fields : Json) => do
    IO.FS.writeFile file fields.compress
    IO.Process.output {
      cmd := scheduler
      args := #[psql, nix, nixStore, "schedule-managed-warm", file.toString, "--once"]}
  let cold := settings.setObjVal! "reserveWhileCold" (toJson true)
  let assertUnspent := do
    check ((← Managed.admitted tx fleet 19).isNone && (← directoryPort.read).revision role == 0)
      "admission created a live route or changed the worker revision"
    check ((← tx "SELECT count(*)::text FROM hydra_resource_reserved.launches" true) == "0")
      "scheduler opened a launch without an admitted instance"
  let registration := (scope tx tx config .managedWarm).cursor
  let registrationStatement ← IO.ofExcept (PostgresCursor.statement registration)
  let registrationSnapshot := do
    IO.ofExcept (PostgresCursor.snapshot registration (← tx registrationStatement true))
  let initialRegistration ← registrationSnapshot
  check (initialRegistration == (0, none)) "unexpected initial registration cursor"
  let missing ← run cold
  let diagnostic := missing.stdout ++ missing.stderr
  check (missing.exitCode != 0 &&
      (diagnostic.contains "held_cursor" || diagnostic.contains "missing or malformed cursor"))
    s!"missing held cursor returned an unexpected result: {diagnostic}"
  check ((← registrationSnapshot) == initialRegistration && (← pool.store.held).isEmpty &&
      (← pool.capacity) == #[⟨"cpu", 1, 0⟩]) "missing held cursor changed registration or capacity"
  assertUnspent
  let heldRole := NamedRealizationConsumer.Postgres.ManagedWarm.role 19
  HeldRound.Postgres.Cursor.provision tx pin fleet.pool fleet.limits #[heldRole] .managedWarm
  let heldCursor : HeldRound.Postgres.Cursor.Scope := ⟨heldRole, pin, fleet.pool, fleet.limits, .managedWarm⟩
  let statement ← IO.ofExcept (HeldRound.Postgres.Cursor.statement heldCursor)
  let heldSnapshot := do
    IO.ofExcept (HeldRound.Postgres.Cursor.snapshot heldCursor (← tx statement true))
  check ((← heldSnapshot) == (0, none)) "unexpected initial held cursor"
  let defaultResult ← run settings
  check (defaultResult.exitCode == 0) s!"default admission failed: {defaultResult.stdout}{defaultResult.stderr}"
  check ((← pool.store.held).isEmpty && (← pool.capacity) == #[⟨"cpu", 1, 0⟩])
    "default admission charged a cold worker"
  check ((← heldSnapshot) == (0, none)) "default admission advanced the held cursor"
  assertUnspent
  let before ← registrationSnapshot
  for _ in [:2] do
    let result ← run cold
    check (result.exitCode == 0) s!"cold schedule failed: {result.stdout}{result.stderr}"
    check ((← pool.store.held) == #[(key, 0)] && (← pool.capacity) == #[⟨"cpu", 1, 1⟩])
      "cold admission did not retain the original charge"
    check ((← pool.store.lookupGrantReceipt key call.operation call.request) ==
      some (.recorded (.granted 0))) "cold replay changed the original receipt"
    check ((← tx "SELECT count(*)::text FROM hydra_resource_reserved.recoverable_grants" true) == "1")
      "cold replay issued an additional grant"
    check ((← heldSnapshot) == (0, none)) "cold schedule advanced the held cursor"
    assertUnspent
  let after ← registrationSnapshot
  check (before.1 < after.1 && after.2.isSome) "cold scheduler did not consume registration page"
