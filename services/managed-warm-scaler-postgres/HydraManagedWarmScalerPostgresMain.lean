import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityKubernetes.WarmPool
import HydraElasticityPostgres.Managed.Election
import HydraElasticityScheduler.WarmPool.Command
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

private def only (json : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in ← json.getObj? do
    unless allowed.contains key do throw s!"unsupported PostgreSQL warm pool field: {key}"

private def parse (json : Json) : Except String (Binding × Settings × Option Nat) := do
  only json ["postgres", "history", "wireHistory", "scope", "pool", "resourceLimits",
    "parallelism", "intervalMs", "graceMs", "kubernetes", "workers", "pressure", "electionQuietMs"]
  only (← json.getObjVal? "postgres") ["service", "serviceFile"]
  for limit in ← json.getObjValAs? (Array Json) "resourceLimits" do only limit ["name", "maximum"]
  let settings ← parseSettings json
  let quiet ← ((← json.getObj?).get? "electionQuietMs").mapM (fromJson? (α := Nat))
  unless quiet.all (· > settings.intervalMs) do
    throw "electionQuietMs must exceed intervalMs"
  return (← fromJson? json, settings, quiet)

private def waitForTurn (tx : Hydra.Sql.Postgres.Transaction) (fleet : Postgres.Config)
    (quiet : Nat) : IO Scaler := do
  repeat
    if let some owner ← Postgres.Managed.Election.acquire tx fleet quiet then return owner
    IO.eprintln s!"{program}: standby"

private def run (psql file : System.FilePath) (once inspect : Bool) : IO UInt32 := do
  let (binding, settings, quiet) ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind parse)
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

def main : List String → IO UInt32
  | [psql, file] => run psql file false false
  | [psql, file, "--once"] => run psql file true false
  | [psql, file, "--inspect"] => run psql file true true
  | _ => throw (IO.userError s!"usage: {program} CONFIG [--once | --inspect]")
