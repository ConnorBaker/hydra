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
    #[⟨"cpu", 1⟩], String.ofList (List.replicate 64 'a'), #[19, 23]⟩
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
    ("claimants", toJson (fleet.claimants.map toString)), ("worker", "worker"), ("profile", "fixture"),
    ("route", Json.mkObj [("host", "127.0.0.1"), ("port", toJson (20070 : Nat)), ("claimant", "19")]),
    ("evaluationOrigin", toJson config.origin.evaluation), ("realizationOrigin", toJson config.origin.realization),
    ("admissionBatch", toJson (1 : Nat)), ("realizationBatch", toJson (1 : Nat))]
  let file := (⟨directory⟩ : System.FilePath) / "scheduler.json"
  let command := fun (fields : Json) (operation : String) (flags : Array String) => do
    IO.FS.writeFile file fields.compress
    IO.Process.output {
      cmd := scheduler
      args := #[psql, nix, nixStore, operation, file.toString] ++ flags}
  let run := fun fields => command fields "schedule-managed-warm" #["--once"]
  let install := fun fields => command fields "install-managed-warm-held" #[]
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
  let incompatible ← run (cold.setObjVal! "controlledIntake" (toJson true))
  check (incompatible.exitCode != 0 && incompatible.stderr.contains "conflicts with reserveWhileCold")
    "scheduler accepted cold reservations with controlled intake"
  check ((← registrationSnapshot) == initialRegistration && (← pool.store.held).isEmpty)
    "incompatible policy changed registration or issued a hold"
  let missing ← run cold
  let diagnostic := missing.stdout ++ missing.stderr
  check (missing.exitCode != 0 &&
      (diagnostic.contains "held_cursor" || diagnostic.contains "missing or malformed cursor"))
    s!"missing held cursor returned an unexpected result: {diagnostic}"
  check ((← registrationSnapshot) == initialRegistration && (← pool.store.held).isEmpty &&
      (← pool.capacity) == #[⟨"cpu", 1, 0⟩]) "missing held cursor changed registration or capacity"
  assertUnspent
  let otherOrigins := ['d', 'e', 'f'].map fun digit => String.ofList (List.replicate 64 digit)
  let some otherOrigin := otherOrigins.find? (fun value =>
    value != config.origin.evaluation && value != config.origin.realization)
    | throw (IO.userError "could not select a crossed registration identity")
  let badSource ← install (settings.setObjVal! "evaluationOrigin" (toJson otherOrigin))
  let heldTableMissing := do
    return (← tx "SELECT to_regclass('hydra_resource_reserved.held_cursor') IS NULL" true) == "t"
  check (badSource.exitCode != 0 &&
    (badSource.stdout ++ badSource.stderr).contains "missing or changed registration source" &&
    (← heldTableMissing)) "held installer accepted a crossed registration history"
  let crossed := settings.setObjVal! "wireHistory" (toJson (String.ofList (List.replicate 64 'e')))
  let rejected ← install crossed
  check (rejected.exitCode != 0 &&
    (rejected.stdout ++ rejected.stderr).contains "missing, changed or superseded warm fleet")
    "held installer accepted a crossed wire history"
  check (← heldTableMissing) "crossed installer created the held cursor"
  let initialInstall ← install settings
  check (initialInstall.exitCode == 0) s!"held install failed: {initialInstall.stdout}{initialInstall.stderr}"
  let heldRole := NamedRealizationConsumer.Postgres.ManagedWarm.role 19
  let otherRole := NamedRealizationConsumer.Postgres.ManagedWarm.role 23
  let heldCursor : HeldRound.Postgres.Cursor.Scope := ⟨heldRole, pin, fleet.pool, fleet.limits, .managedWarm⟩
  let otherCursor : HeldRound.Postgres.Cursor.Scope := {heldCursor with role := otherRole}
  let statement ← IO.ofExcept (HeldRound.Postgres.Cursor.statement heldCursor)
  let heldSnapshot := do
    IO.ofExcept (HeldRound.Postgres.Cursor.snapshot heldCursor (← tx statement true))
  check ((← heldSnapshot) == (0, none)) "unexpected initial held cursor"
  check (← (HeldRound.Postgres.Cursor.observe tx otherCursor).map (·.after.isNone))
    "installer left out the second claimant"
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
  let (page, some marker) ← HeldRound.Postgres.Cursor.read tx heldCursor 1 none
    | throw (IO.userError "missing a marker from the held page")
  check (page.size == 1) "held page omitted the original charge"
  check (← HeldRound.Postgres.Cursor.advance tx heldCursor 0 none marker) "could not advance held cursor"
  let resumed ← install settings
  check (resumed.exitCode == 0) s!"held reinstall failed: {resumed.stdout}{resumed.stderr}"
  check ((← heldSnapshot) == (1, some marker) && (← registrationSnapshot) == after &&
      (← pool.store.held) == #[(key, 0)] && (← pool.capacity) == #[⟨"cpu", 1, 1⟩])
    "reinstall changed a retained cursor or charge"
  discard <| tx "DELETE FROM hydra_resource_reserved.held_cursor WHERE revision = 0" false
  let incomplete ← install settings
  check (incomplete.exitCode != 0 && (incomplete.stdout ++ incomplete.stderr).contains "changed cursor roster" &&
    (← tx "SELECT count(*)::text FROM hydra_resource_reserved.held_cursor" true) == "1" &&
    (← heldSnapshot) == (1, some marker)) "reinstall repaired an incomplete cursor roster"
  discard <| tx "DROP TABLE hydra_resource_reserved.held_cursor" false
  let lost ← install settings
  check (lost.exitCode != 0 &&
    (lost.stdout ++ lost.stderr).contains "missing held cursor on a used reservation history" &&
    (← heldTableMissing) &&
    (← pool.store.held) == #[(key, 0)] && (← pool.capacity) == #[⟨"cpu", 1, 1⟩])
    "reinstall recreated a lost cursor roster after work was charged"
