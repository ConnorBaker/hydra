import HydraCompletionPostgres.Promotion
import HydraCompletionRouting.Provider
import HydraCompletionSql.PromotionJson

open Lean (FromJson Json fromJson? toJson)
open Hydra.Completion.Promotion (Request run)
open Hydra.Completion.Postgres.Promotion (Plan backend provision release)
open Hydra.Agent.RecoveryPostgres.Routing (Provider ExternalConfig)

private structure Config where
  request : Request
  old : String
  candidate : String
  systemId : Nat
  sourceTimeline : Nat
  routeAuthority : Option ExternalConfig := none
  deriving FromJson

private def arguments := "provision|promote [ROUTE_DB] CONFIG_JSON"
private def usage := "usage: hydra-postgres-promote " ++ arguments

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] =>
    IO.println ("usage: hydra-postgres-promote PSQL SQLITE " ++ arguments)
    return 0
  | [_, _, "--help"] | [_, _, "-h"] =>
    IO.println usage
    return 0
  | _ => pure ()
  let (psql, sqlite, command, database, configPath) ← match args with
    | [psql, sqlite, command, database, configPath] => pure (psql, sqlite, command, some database, configPath)
    | [psql, sqlite, command, configPath] => pure (psql, sqlite, command, none, configPath)
    | _ => throw (IO.userError usage)
  unless command == "provision" || command == "promote" do throw (IO.userError usage)
  let input ← IO.FS.readFile configPath
  let config : Config ← match Json.parse input >>= fromJson? with
    | .ok found => pure found
    | .error error => throw (IO.userError s!"invalid PostgreSQL promotion plan: {error}")
  let plan : Plan := {
    request := config.request
    old := ⟨psql, config.old⟩
    candidate := ⟨psql, config.candidate⟩
    systemId := config.systemId
    sourceTimeline := config.sourceTimeline
  }
  let provider ← match database, config.routeAuthority with
    | some file, none => do
      let path := System.FilePath.mk file
      let path ← if path.isAbsolute then pure path else do pure ((← IO.currentDir) / path)
      pure (Provider.sqlite sqlite path)
    | none, some authority => do
      unless authority.dataSystemId = config.systemId do
        throw (IO.userError "route provider and promotion plan identify different data clusters")
      authority.resolve psql
    | _, _ => throw (IO.userError "provide either a SQLite route file or a PostgreSQL routeAuthority")
  let store ← provider.openStore
  let request := plan.request
  match command with
  | "provision" =>
    if (← store.observe request.scope) = .unknown then
      unless ← provision plan do
        throw (IO.userError "could not initialize the original PostgreSQL gate")
    match ← store.provision request.scope request.expected request.watermark with
    | .created | .existing => return 0
    | other => throw (IO.userError s!"route provision failed: {repr other}")
  | "promote" =>
    match ← run store.routes (backend plan) request with
    | .published receipt =>
      if (← store.observe request.scope) = .active request.candidate receipt.fence.watermark then
        unless ← release plan receipt do
          throw (IO.userError "route receipt committed but PostgreSQL admission awaits exact recovery")
      IO.println (toJson receipt).compress
      return 0
    | other =>
      IO.eprintln s!"PostgreSQL promotion unobserved: {repr other}"
      return 1
  | _ => throw (IO.userError "expected provision or promote")
