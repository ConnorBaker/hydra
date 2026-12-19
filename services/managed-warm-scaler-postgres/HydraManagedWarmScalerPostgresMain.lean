module

import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityKubernetes.WarmPool
import HydraElasticityPostgres.Managed.Election
import HydraElasticityScheduler.WarmPool.Command
import HydraFoundation.Cli
import HydraSqlPostgres.Service

/-! One managed fleet on a protected writer and a pinned Kubernetes
roster. Election waits only on confirmed progress. An uncertain result
ends the process, so a restart has to wait from a fresh observation. -/

open Lean (Json FromJson fromJson?)
open Hydra.Controller.WarmPool

private def program := "hydra-managed-warm-scaler-postgres"

private structure Binding where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array Hydra.Completion.ResourceReservation.Limit
  deriving FromJson

private def allowFields (fields : Hydra.Config.JsonObj) (allowed : Array String) :
    Hydra.Config.Validate String Unit :=
  fields.foldl (init := .ok ()) fun acc key _ =>
    if allowed.contains key then acc
    else acc *> .fail s!"unsupported PostgreSQL warm pool field: {key}"

private def parse (json : Json) : Except String (Binding × Settings × Option Nat) :=
  Hydra.Config.decodeObj json fun fields =>
    let topCheck := allowFields fields #["postgres", "history", "wireHistory", "scope", "pool",
      "resourceLimits", "parallelism", "intervalMs", "graceMs", "kubernetes", "workers",
      "pressure", "electionQuietMs"]
    let pgCheck := Hydra.Config.fieldWith fields "postgres" fun pg =>
      match pg.getObj? with
      | .ok pgObj => allowFields pgObj #["service", "serviceFile"]
      | .error err => .fail err
    let limitsCheck := Hydra.Config.fieldWith fields "resourceLimits" fun arr =>
      Hydra.Config.decodeArray arr fun limit =>
        match limit.getObj? with
        | .ok limitObj => allowFields limitObj #["name", "maximum"]
        | .error err => .fail err
    let quietVal := match fields.get? "electionQuietMs" with
      | none => .ok none
      | some raw => some <$> Hydra.Config.Validate.ofExcept (fromJson? (α := Nat) raw)
    (topCheck *> pgCheck *> limitsCheck *>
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

private def run (psql file : System.FilePath) (once inspect : Bool) : IO UInt32 := do
  let (binding, settings, quiet) ← Hydra.Cli.readJsonWith file parse
  let service := binding.postgres.connection psql
  -- Inspection must reach the same writable service too. The operator
  -- retains the writer lineage and excludes rollback and split brain.
  let tx : Hydra.Sql.Postgres.Transaction := fun sql ro => service.transaction
    ("DO $writer$ BEGIN
      IF pg_is_in_recovery() OR current_setting('default_transaction_read_only') <> 'off' THEN
        RAISE EXCEPTION 'expected a writable primary';
      END IF;
    END $writer$;" ++ sql) ro
  let fleet : Postgres.Config := ⟨binding.history, binding.wireHistory, binding.pool,
    binding.resourceLimits, binding.scope, settings.workers.map (·.claimant)⟩
  let storage := Postgres.Managed.storage tx fleet
  if inspect then return ← inspectPrepared storage settings fleet.wireHistory fleet.scope program
  if once && quiet.isSome then throw (IO.userError "electionQuietMs conflicts with --once")
  let storage := match quiet with
    | none => storage
    | some ms => { storage with openScaler := waitForTurn tx fleet ms }
  let install := fun (scaler : Scaler) => Kubernetes.takeover scaler.epoch scaler.ledger settings.kubernetes
    fleet.wireHistory fleet.scope settings.workers
  runPrepared storage settings fleet.wireHistory fleet.scope once (some install) program

private def usage : String :=
  s!"usage: {program} CONFIG [--once | --inspect]"

private def parseArgs : List String → Except String (System.FilePath × System.FilePath × Bool × Bool)
  | [psql, file] => .ok (psql, file, false, false)
  | [psql, file, "--once"] => .ok (psql, file, true, false)
  | [psql, file, "--inspect"] => .ok (psql, file, true, true)
  | _ => Hydra.Cli.failUsage usage

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatchWrappedAt 1 usage parseArgs fun (psql, file, once, inspect) =>
    run psql file once inspect
