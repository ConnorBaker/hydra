module

import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityKubernetes.WarmPool
import HydraElasticityPostgres.Managed
import HydraElasticityScheduler.WarmPool.Command
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraSqlPostgres.Service

/-! One managed fleet on a protected writer and a pinned Kubernetes
roster. Election waits only on confirmed progress. An uncertain result
ends the process, so a restart has to wait from a fresh observation. -/

open Cli Lean Hydra.ServiceCli Hydra.Controller.WarmPool

private def program := "hydra-managed-warm-scaler-postgres"

private structure Binding where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array Hydra.Completion.ResourceReservation.Limit
  deriving FromJson

private def unsupportedField (key : String) : String :=
  s!"unsupported PostgreSQL warm pool field: {key}"

private def parse (json : Json) : Except String (Binding × Settings × Option Nat) :=
  Hydra.Config.decodeStrictObj json
    #["postgres", "history", "wireHistory", "scope", "pool", "resourceLimits",
      "parallelism", "intervalMs", "graceMs", "kubernetes", "workers", "pressure",
      "electionQuietMs"] (formatKey := unsupportedField) fun fields =>
    let pgCheck := Hydra.Config.fieldWith fields "postgres"
      (Hydra.Config.onlyFieldsJson · #["service", "serviceFile"] unsupportedField)
    let limitsCheck := Hydra.Config.fieldWith fields "resourceLimits" fun arr =>
      Hydra.Config.decodeArray arr (Hydra.Config.onlyFieldsJson · #["name", "maximum"] unsupportedField)
    let quietVal := match fields.get? "electionQuietMs" with
      | none => .ok none
      | some raw => some <$> Hydra.Config.Validate.ofExcept (fromJson? (α := Nat) raw)
    (pgCheck *> limitsCheck *>
      ((fun settings quiet binding => (binding, settings, quiet)) <$>
        Hydra.Config.Validate.ofExcept (parseSettings json) <*>
        quietVal <*>
        Hydra.Config.Validate.ofExcept (fromJson? (α := Binding) json))).andThen
      fun (binding, settings, quiet) =>
        Hydra.Config.Validate.ensure (quiet.all (· > settings.intervalMs))
          "electionQuietMs must exceed intervalMs" (binding, settings, quiet)

private def waitForTurn (tx : Hydra.Sql.Postgres.Transaction) (fleet : Postgres.Config)
    (quiet : Nat) : IO Scaler := do
  repeat
    if let some owner ← Postgres.Managed.Election.acquire tx fleet quiet then return owner
    IO.eprintln s!"{program}: standby"

private def runScaler (psql : System.FilePath) (p : Parsed) : IO UInt32 := do
  let onceFlag := p.hasFlag "once"
  let inspect := p.hasFlag "inspect"
  if onceFlag && inspect then
    throw (IO.userError s!"usage: {program} CONFIG [--once | --inspect]")
  let file := p.positionalArg! "config" |>.as! System.FilePath
  let (binding, settings, quiet) ← Hydra.Cli.readJsonWith file parse
  let service := binding.postgres.connection psql
  -- Inspection must reach the same writable service too. The operator
  -- retains the writer lineage and excludes rollback and split brain.
  let tx := service.primaryTransaction
  let fleet : Postgres.Config := ⟨binding.history, binding.wireHistory, binding.pool,
    binding.resourceLimits, binding.scope, settings.workers.map (·.claimant)⟩
  let storage := Postgres.Managed.storage tx fleet
  if inspect then return ← inspectPrepared storage settings fleet.wireHistory fleet.scope program
  if onceFlag && quiet.isSome then throw (IO.userError "electionQuietMs conflicts with --once")
  let storage := match quiet with
    | none => storage
    | some ms => { storage with openScaler := waitForTurn tx fleet ms }
  let install := fun (scaler : Scaler) => Kubernetes.takeover scaler.epoch scaler.ledger settings.kubernetes
    fleet.wireHistory fleet.scope settings.workers
  runPrepared storage settings fleet.wireHistory fleet.scope onceFlag (some install) program

private def mkCmd (psql : System.FilePath) : Cmd :=
  let base := `[Cli|
    "hydra-managed-warm-scaler-postgres" NOOP;
    "Reconcile one managed PostgreSQL warm fleet against Kubernetes."

    FLAGS:
      once; "Execute a single scaler turn and exit."
      inspect; "Inspect fleet state without acquiring an epoch."

    ARGS:
      config : System.FilePath; "Path to strict JSON scaler configuration."
  ]
  .init base.meta (runScaler psql) #[] base.extension?

public def main (args : List String) : IO UInt32 := do
  let envPsql ← IO.getEnv "HYDRA_PSQL"
  let (pfx, rest) :=
    if args.length > 1 then normalizeLegacyToolPrefix 1 false args
    else (#[], args)
  let psql : System.FilePath := System.FilePath.mk (pfx[0]?.getD (envPsql.getD "psql"))
  runWithCleanup Hydra.Sql.Postgres.closePool (mkCmd psql) rest
