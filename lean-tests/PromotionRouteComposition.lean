import HydraCompletionSql.PromotionJson
import HydraCompletionPostgres.Promotion
import HydraNixExecution.NixExecutionBoundary
import HydraWorkerRecoveryPostgres.RouteConfig

open Hydra.Completion
open Hydra.Completion.Promotion
open Hydra.Completion.Postgres.Gate (Connection)
open Hydra.Agent.RecoveryPostgres
open Hydra.Agent.NixExecutionBoundary (LaunchLedger)
open Hydra.Agent.ExecutionAuthority (Handle)
open Lean (Json fromJson? toJson)

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def requireError (part : String) (action : IO α) : IO Unit := do
  let .error error ← action.toBaseIO | throw (IO.userError "unexpected authoritative reply")
  require ((error.toString.splitOn part).length > 1) s!"unexpected authority failure: {error}"

private def scope := "independent-route-authority"
private def old : Route := ⟨"old", 0⟩
private def next : Route := ⟨"next", 1⟩
private def oldKey : Key := ⟨71, 0⟩
private def newKey : Key := ⟨72, 0⟩
private def pool := "configured-route-pool"
private def grant : Handle UInt64 UInt64 String := ⟨⟨73, 0⟩, ⟨3, 9, 0, "exact claim"⟩⟩
private def occurrence : Hydra.Agent.Recovery.ExecutionIdentity := ⟨"exact boundary", "exact occurrence"⟩

private def connection (psql root name : String) : Connection :=
  ⟨psql, s!"host='{root}/{name}-socket' dbname=postgres port=5432 user=postgres"⟩

private def sql (target : Connection) : Postgres.Transaction :=
  Postgres.transactionOn { cmd := target.psql.toString, args := #["--dbname", target.database] }

private def locator (store : PromotionRoute.Store) (primary candidate : Connection) :
    IO (Option (Route × Connection)) := do
  match ← store.observe scope with
  | .active route _ =>
    if route = old then return some (route, primary)
    if route = next then return some (route, candidate)
    throw (IO.userError "unbound data writer")
  | .unknown | .pending _ => return none

def main (args : List String) : IO Unit := do
  let [phase, psql, root, configuration, cluster] := args
    | throw (IO.userError "expected PHASE PSQL DATA_ROOT ROUTE_CONFIG SYSTEM_ID")
  let some systemId := cluster.toNat? | throw (IO.userError "expected PostgreSQL system identifier")
  let cfg : Routing.Config ← IO.ofExcept (Json.parse (← IO.FS.readFile configuration) >>= fromJson?)
  let target ← cfg.resolve psql "HYDRA_WORKER_SQLITE"
  let some provider := cfg.postgres | throw (IO.userError "expected the external route config")
  let request : Request := ⟨"exact-handoff", scope, old, next, ⟨s!"postgres:{systemId}", 0⟩⟩
  let primary := connection psql root "primary"
  let candidate := connection psql root "replica"
  let plan : Hydra.Completion.Postgres.Promotion.Plan := ⟨request, primary, candidate, systemId, 1⟩
  let effects := Postgres.Promotion.backend plan
  let store ← target.provider.openStore
  let readRoute := store.observe scope
  let routed := Postgres.openRoutedStore scope (locator store primary candidate)
  let launchFile := System.FilePath.mk root / "detached-ledger.json"
  let expectPending := do
    require ((← readRoute) = .pending request) "fresh route client lost the exact pending request"
    requireError "no active route" routed
  match phase with
  | "prepare" =>
    require ((← readRoute) = .active old request.watermark) "the promotion CLI did not provision the route"
    let .postgres service identity _ := target.provider | throw (IO.userError "expected a PostgreSQL provider")
    let sameCluster := Routing.Provider.postgres service identity identity.systemId
    requireError "independent of the data writer" (sameCluster.observe scope)
    requireError "absolute SQLite" ((Routing.Provider.sqlite "relative/client" "route.db").observe scope)
    require ((← target.provider.observe scope) = .active old request.watermark) "direct provider lost the route"
    requireError "independent of the data writer" ({ provider with systemId }.resolve psql)
    let wrongDatabase ← { provider with database := "other-database" }.resolve psql
    requireError "unexpected PostgreSQL route authority database" wrongDatabase.openStore
    let wrongDataConfig := { cfg with postgres := some { provider with dataSystemId := systemId + 1 } }
    let wrongData ← wrongDataConfig.resolve psql "HYDRA_WORKER_SQLITE"
    requireError "unexpected PostgreSQL system identifier" (wrongData.transaction "SELECT 1" true)
    let aliased ← { provider with service := "old" }.resolve psql
    requireError "unexpected PostgreSQL system identifier" aliased.openStore
    requireError "configure either" ({ cfg with database := some "/unused" }.resolve psql "HYDRA_WORKER_SQLITE")
    let completion ← routed
    completion.reserve oldKey
    require ((← completion.resolve oldKey .succeeded) = .committed) "old data writer did not commit"
    let (managedStore, journal) ← Routing.openPool target pool 1
    managedStore.reserve grant.key
    require ((← managedStore.grant grant.key grant.dispatch.operation
      ⟨grant.dispatch.claimant, none, grant.dispatch.descriptor⟩) = .grant (.recorded (.granted 0)))
      "configured worker did not receive the exact grant"
    let some managed := journal.managed | throw (IO.userError "configured worker did not open its launch journal")
    require ((← managed.claim grant.key grant.dispatch occurrence) = .acquired) "worker did not consume the grant"
    let some writer := target.writers.find? (·.writer == old.writer)
      | throw (IO.userError "missing configured old writer")
    let client ← writer.service.client
    let locate : IO (Option (Route × IO.Process.SpawnArgs)) := pure (some (old, client))
    let localRoute := LaunchAuthority.routed scope locate
    let otherRoute := LaunchAuthority.externalRoute scope
      ⟨provider.systemId, "another-route-authority"⟩ systemId locate
    requireError "different authority mode" (Hydra.Agent.RecoveryPostgres.openWith localRoute pool 1)
    requireError "different authority mode" (Hydra.Agent.RecoveryPostgres.openWith otherRoute pool 1)
    IO.FS.writeFile launchFile (toJson (LaunchLedger.postgresRoutedAuthority target pool 1)).compress
  | "fence" =>
    requireError "promotion routes require the durable authority writer"
      (PromotionRoute.Postgres.observeWith (sql candidate) scope)
    require ((← run store.routes effects request) = .refused .replay)
      "could not isolate the pending route from the paused data candidate"
    expectPending
    requireError "Hydra writer incarnation is closed or stale"
      (Postgres.Gate.transaction primary scope old "SELECT 1")
  | "publish" =>
    expectPending
    let .pending ← Routing.observeLaunch target pool 1 grant.key grant.dispatch
      | throw (IO.userError "the configured detached worker selected an unpublished route")
    require ((← store.routes.begin request) = .pending) "replacement coordinator could not recover the reservation"
    let routes := { store.routes with install := fun checked => do
      let .published _ ← store.routes.install checked
        | throw (IO.userError "guarded route CAS did not publish")
      throw (IO.userError "simulated lost route receipt after commit") }
    requireError "simulated lost route receipt after commit" (run routes effects request)
  | "before-release" =>
    let unexpected {α} : IO (Option α) := throw (IO.userError "historical route recovery repeated a data-writer effect")
    let fresh : Backend := ⟨fun _ => unexpected, fun _ => unexpected, fun _ => unexpected⟩
    let .published receipt ← run store.routes fresh request
      | throw (IO.userError "replacement coordinator lost the original publication receipt")
    require ((← readRoute) = .active next receipt.fence.watermark) "route and cutoff diverged from its receipt"
    requireError "Hydra writer incarnation is closed or stale" routed
    IO.FS.writeFile (System.FilePath.mk root / "published-receipt") (toJson receipt).compress
  | "recover" =>
    let detached : LaunchLedger ← IO.ofExcept (Json.parse (← IO.FS.readFile launchFile) >>= fromJson?)
    let some claim ← detached.readClaim grant
      | throw (IO.userError "replacement detached worker lost the exact claim")
    require (claim.identity = occurrence ∧ claim.quiescence = none) "replacement changed the launch occurrence"
    require ((← detached.readClaim { grant with dispatch.descriptor := "changed" }).isNone)
      "replacement accepted another prepared launch"
    let completion ← routed
    require ((← completion.read oldKey) = .terminal .succeeded) "published route lost an acknowledged result"
    completion.reserve newKey
    require ((← completion.resolve newKey .succeeded) = .committed) "successor could not commit"
  | "stale" =>
    require ((← primary.batch #[s!"SELECT count(*) FROM hydra_completion.requests WHERE request_id = {newKey.request}"]) = "0")
      "restarted old endpoint did not expose its pre-switch data snapshot"
    requireError "Hydra writer incarnation is closed or stale"
      (Postgres.Gate.transaction primary scope old s!"SELECT state FROM hydra_completion.requests
        WHERE request_id = {newKey.request}")
    let completion ← routed
    require ((← completion.read newKey) = .terminal .succeeded) "independent route did not preserve successor observation"
  | "withdraw-again" | "historical" =>
    let .published receipt ← run store.routes effects request
      | throw (IO.userError "lost the original publication")
    let some promotion := verify receipt | throw (IO.userError "invalid first receipt")
    let later : Request := ⟨"withdraw-again", scope, next, ⟨"third", 2⟩, receipt.fence.watermark⟩
    if phase = "historical" then
      require ((← readRoute) = .pending later) "historical retry changed the second reservation"
      requireError "Hydra writer incarnation is closed or stale"
        (Postgres.Gate.transaction candidate scope next "SELECT 1")
      return
    -- Delay the writer effect across another withdrawal and close.
    let released ← store.releaseIfCurrent receipt fun _ => do
      let .pending ← store.routes.begin later | throw (IO.userError "second reservation failed")
      require ((← readRoute) = .pending later) "the old route was still advertised"
      require ((← Postgres.Gate.transaction candidate scope next "SELECT 1") = "1")
        "withdrawal unexpectedly closed a cached route"
      let some _ ← Postgres.Gate.close candidate later ""
        | throw (IO.userError "second writer did not close")
      Postgres.Gate.release candidate promotion ""
    require (released = some false) "late release reopened a fenced writer"
    requireError "Hydra writer incarnation is closed or stale"
      (Postgres.Gate.transaction candidate scope next "SELECT 1")
    let skipped ← store.releaseIfCurrent receipt fun _ => throw (IO.userError "released during withdrawal")
    require skipped.isNone "a historical retry attempted to release the pending route"
  | _ => throw (IO.userError s!"unknown route composition phase {phase}")
