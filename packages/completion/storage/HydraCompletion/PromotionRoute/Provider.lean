module

public import HydraCompletion.PromotionRoute.Postgres
public import HydraSql.Postgres.Service
import HydraCompletion.PromotionRoute.SQLite

/-! Shared route ledger configuration for the promoter and routed workers.
Keep the public routing names used by existing clients. Selecting a data
writer and opening its launch journal belong to worker recovery. -/

namespace Hydra.Agent.RecoveryPostgres.Routing

open Lean (FromJson ToJson)
open Hydra.Completion

/-- A route backend that a fresh process can consult independently. -/
public inductive Provider where
  /-- A retained local route ledger. -/
  | sqlite (executable database : System.FilePath)
  /-- A route database physically independent of the identified data cluster. -/
  | postgres (service : Hydra.Sql.Postgres.Service) (identity : PromotionRoute.Postgres.Identity) (dataSystemId : Nat)
  deriving FromJson, ToJson

/-- Check the serialized reference without selecting a data writer. -/
public def Provider.validate : Provider → IO Unit
  | .sqlite executable database =>
    unless executable.isAbsolute && database.isAbsolute do
      throw (IO.userError "routing requires absolute SQLite client and database paths")
  | .postgres service identity dataSystemId => do
    service.validate
    unless identity.valid && 0 < dataSystemId && dataSystemId < UInt64.size && identity.systemId != dataSystemId do
      throw (IO.userError "route authority requires an identified PostgreSQL cluster independent of the data writer")

/-- Open an exact route authority for provisioning or promotion. SQL checks
identity at each authoritative operation on the external backend. -/
public def Provider.openStore (provider : Provider) : IO PromotionRoute.Store := do
  provider.validate
  match provider with
  | .sqlite executable database => PromotionRoute.SQLite.openStore executable database
  | .postgres service identity _ => PromotionRoute.Postgres.openNamed service.transaction identity

/-- The explicitly named route database and separate physical data cluster. -/
public structure ExternalConfig where
  service : String
  serviceFile : System.FilePath
  systemId : Nat
  database : String
  dataSystemId : Nat
  deriving FromJson

/-- Resolve the same provider description for the promoter and route clients. -/
public def ExternalConfig.resolve (config : ExternalConfig) (psql : System.FilePath) : IO Provider := do
  let provider := Provider.postgres ⟨psql, config.serviceFile, config.service⟩
    ⟨config.systemId, config.database⟩ config.dataSystemId
  provider.validate
  return provider

end Hydra.Agent.RecoveryPostgres.Routing
