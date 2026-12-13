import HydraWorkerRecovery.RecoveryPostgres.Routing

namespace Hydra.Agent.RecoveryPostgres.Routing

open Lean (FromJson)

/-- The operator's binding from a writer identity to a libpq service. -/
structure WriterConfig where
  writer : String
  service : String
  serviceFile : System.FilePath
  deriving FromJson

/-- The explicitly named route database and separate physical data cluster. -/
structure ExternalConfig where
  service : String
  serviceFile : System.FilePath
  systemId : Nat
  database : String
  dataSystemId : Nat
  deriving FromJson

/-- Resolve the same provider description for the promoter and route clients. -/
def ExternalConfig.resolve (config : ExternalConfig) (psql : System.FilePath) : IO Provider := do
  let provider := Provider.postgres ⟨psql, config.serviceFile, config.service⟩
    ⟨config.systemId, config.database⟩ config.dataSystemId
  provider.validate
  return provider

/-- The same route configuration is used by a gateway and its managed worker. -/
structure Config where
  sqlite : Option System.FilePath := none
  database : Option System.FilePath := none
  postgres : Option ExternalConfig := none
  scope : String
  writers : Array WriterConfig
  deriving FromJson

/-- Fill in packaged tools before passing the route to a detached executor. -/
def Config.resolve (config : Config) (psql : System.FilePath) (sqliteEnvironment : String) : IO Target := do
  let provider ← match config.postgres, config.database with
    | some external, none => do
      unless config.sqlite.isNone do
        throw (IO.userError "configure either a PostgreSQL route authority or a local route database")
      external.resolve psql
    | none, some database => do
      let some sqlite ← (match config.sqlite with
        | some sqlite => pure (some sqlite)
        | none => return (← IO.getEnv sqliteEnvironment).map System.FilePath.mk)
        | throw (IO.userError s!"expected an explicit route SQLite client or {sqliteEnvironment}")
      pure (.sqlite sqlite database)
    | _, _ => throw (IO.userError "configure either a PostgreSQL route authority or a local route database")
  let writers := config.writers.map fun entry =>
    { writer := entry.writer, service := ⟨psql, entry.serviceFile, entry.service⟩ : Writer }
  let target : Target := ⟨provider, config.scope, writers⟩
  target.validate
  return target

end Hydra.Agent.RecoveryPostgres.Routing
