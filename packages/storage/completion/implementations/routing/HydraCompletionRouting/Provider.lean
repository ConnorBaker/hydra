module

public import HydraCompletionPostgres.PromotionRoute
public import HydraSqlPostgres.Service
import HydraCompletionSQLite.PromotionRoute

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

/-- Check the configured paths and identifiers without connecting. The
deployment must preserve one authoritative route history across reads. -/
public def Provider.validate : Provider → IO Unit
  | .sqlite executable database =>
    unless executable.isAbsolute && database.isAbsolute do
      throw (IO.userError "routing requires absolute SQLite client and database paths")
  | .postgres service identity dataSystemId => do
    service.validate
    unless identity.valid && 0 < dataSystemId && dataSystemId < UInt64.size && identity.systemId != dataSystemId do
      throw (IO.userError "route authority requires an identified PostgreSQL cluster independent of the data writer")

/-- Validate the reference and observe an existing route without
provisioning the ledger or choosing a data writer. -/
public def Provider.observe (provider : Provider) (scope : String) : IO PromotionRoute.View := do
  provider.validate
  match provider with
  | .sqlite executable database => PromotionRoute.SQLite.observe executable database scope
  | .postgres service identity _ => PromotionRoute.Postgres.observeNamed service.transaction identity scope

/-- Derive the next promotion `Request` from a committed `PromotionRoute.View`.
For an `.active` route, advances `epoch` by 1 using operation
`auto-promote-epoch-<next>` and preserves the active watermark.
For a `.pending` route matching `scope`, returns that exact request for
idempotent recovery. Returns `none` when `scope` is `.unknown` or empty. -/
public def discoverPromotionRequest? (scope candidateWriter : String)
    (view : PromotionRoute.View) : Option Promotion.Request :=
  if scope.isEmpty || candidateWriter.isEmpty then none
  else match view with
    | .unknown => none
    | .pending request =>
      if request.scope == scope then some request else none
    | .active route watermark =>
      let nextEpoch := route.epoch + 1
      some {
        operation := s!"auto-promote-epoch-{nextEpoch}"
        scope
        expected := route
        candidate := ⟨candidateWriter, nextEpoch⟩
        watermark
      }

/-- Observe the route authority for `scope` and derive the next promotion
`Request` dynamically from its committed epoch. -/
public def Provider.discoverRequest (provider : Provider) (scope candidateWriter : String) :
    IO (Option Promotion.Request) := do
  return discoverPromotionRequest? scope candidateWriter (← provider.observe scope)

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
