import HydraSystemLaws.Execution.DatabaseFailover.Restart
import HydraNixExecutionRecovery.Boundary
import HydraCompletionPostgres.Store
import HydraCompletionPostgres.Promotion
import HydraCompletionSQLite.PromotionRoute
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraWeb.Jobsets.PostgresMode
import HydraCompletionPostgresLaws.Promotion
import HydraCompletionPostgresLaws.Store
import HydraCompletionSQLiteLaws.PromotionRoute

open Lean (Json fromJson? toJson)
open Hydra.Agent Hydra.Agent.RecoveryPostgres Hydra.Completion Hydra.Controller
open Hydra.Agent.NixExecutionBoundary (LaunchLedger)
open Hydra.Completion.Promotion (Request Route Routes Receipt Stage Result run)
open Hydra.Completion.Postgres (openPinnedRoutedStore)
open Hydra.Completion.Postgres.Gate (Connection)
open Hydra.Completion.Postgres.Promotion (Plan backend provision release)
open Hydra.Completion.PromotionRoute.SQLite (Store openStore)

private def assertThat (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def mustReject (action : IO α) (message : String) : IO Unit := do
  match ← action.toBaseIO with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError message)

private def requireGateError (part : String) (action : IO α) : IO Unit := do
  let .error error ← action.toBaseIO | throw (IO.userError s!"expected gate refusal: {part}")
  assertThat ((error.toString.splitOn part).length > 1) s!"unexpected gate error: {error}"

private def primary : Route := ⟨"primary", 0⟩
private def standby : Route := ⟨"replica", 1⟩
private def scope := "fixture"
private def key : Hydra.Completion.Key := ⟨19, 0⟩
private def exposed : Key := ⟨key.request, 1⟩
private def undecided : Key := ⟨key.request, 2⟩

private def connection (psql root endpoint role : String) : Connection :=
  ⟨psql, s!"host='{root}/{endpoint}-socket' dbname=postgres port=5432 user={role}"⟩

private def installation (root : System.FilePath) (systemId : Nat) (route : Route) :
    Postgres.Gate.WriterPin :=
  ⟨"postgres", systemId, (root / route.writer).toString⟩

private def expectedWriter (root : System.FilePath) (systemId : Nat) (route : Route) :
    Option Postgres.Gate.WriterPin :=
  if route = primary ∨ route = standby then some (installation root systemId route) else none

private def requireEpochFence (action : IO α) : IO Unit := do
  let .error error ← action.toBaseIO | throw (IO.userError "a closed route authorized application SQL")
  assertThat ((error.toString.splitOn "Hydra writer incarnation is closed or stale").length > 1)
    s!"application SQL failed outside the writer gate: {error}"

private def candidateCannotServe (app : Connection) : IO Unit :=
  requireEpochFence (Hydra.Completion.Postgres.Gate.transaction app scope standby
    "SELECT count(*) FROM public.events")

namespace Probe

open Hydra.Persistence Hydra.Persistence.Failover
deriving instance Lean.ToJson, Lean.FromJson for Key, Outcome, ResolveResult, Observation, Call, Reply

-- The harness admits one basic completion operation at a time. Its SQL
-- probes bracket the transaction under exclusive control of this table.
private structure Snapshot where
  directory : String
  flush : Nat
  rows : List (Key × Observation)
  deriving Lean.ToJson, Lean.FromJson

private def snapshot (db : Connection) (cluster : String) : IO Snapshot := do
  let result ← db.batch #["SELECT current_setting('data_directory'), pg_current_wal_flush_lsn(),
    (SELECT system_identifier FROM pg_control_system()), pg_is_in_recovery(),
    COALESCE((SELECT string_agg(request_id || ':' || generation || ':' || state, ',' ORDER BY request_id, generation)
      FROM hydra_completion.requests), '')"]
  let [directory, offset, systemId, "f", data] := result.splitOn "|"
    | throw (IO.userError "missing a direct completion writer")
  assertThat (systemId = cluster) "different PostgreSQL cluster"
  let some flush := Postgres.Promotion.lsn? offset | throw (IO.userError "bad flush position")
  let mut rows := []
  unless data.isEmpty do
    for row in data.splitOn "," do
      let [raw, gen, state] := row.splitOn ":" | throw (IO.userError "invalid completion row")
      let some id := raw.toNat? | throw (IO.userError "invalid request")
      let some generation := gen.toNat? | throw (IO.userError "invalid generation")
      let value : Observation ← match state with
        | "pending" => pure .pending
        | "succeeded" => pure (.terminal .succeeded)
        | "failed" => pure (.terminal .failed)
        | "cancelled" => pure (.terminal .cancelled)
        | _ => throw (IO.userError "invalid completion state")
      assertThat (id < 2^64 ∧ generation < 2^64) "oversize key"
      rows := (⟨id.toUInt64, generation.toUInt64⟩, value) :: rows
  return ⟨directory, flush, rows⟩

private inductive Event where
  | start (call : Call)
  | returned (start : Nat) (call : Call) (directory : String)
      (prior : Observation) (result : Reply) (after : Observation)
  | delivered (start : Nat) (answer : Reply)
  | closed (image : Snapshot)
  | activated (image : Snapshot)
  | retained (image : Snapshot)
  deriving Lean.ToJson, Lean.FromJson

-- One harness process at a time appends, including the cached client's
-- delayed delivery after it receives the release signal.
private def log (root : System.FilePath) (event : Event) : IO Unit :=
  IO.FS.withFile (root / "events") .append fun h => h.putStrLn (toJson event).compress

private def capture (root : System.FilePath) (cluster : String) (db : Connection)
    (store : Hydra.Completion.Store) (call : Call) : IO (Nat × Reply) := do
  let path := root / "events"
  let start ← if ← path.pathExists then do pure (← IO.FS.lines path).size else pure 0
  log root (.start call)
  let before ← snapshot db cluster
  let (k, answer) ← match call with
    | .reserve k => do store.reserve k; pure (k, Reply.reserved)
    | .read k => do pure (k, .observed (← store.read k))
    | .resolve k outcome => do pure (k, .resolved (← store.resolve k outcome))
  let after ← snapshot db cluster
  let others := fun (s : Snapshot) => s.rows.filter (·.1 != k)
  assertThat (before.directory = after.directory ∧ before.flush ≤ after.flush ∧
    others before = others after) "writer, WAL or unrelated generation changed during call"
  let lookup := fun (s : Snapshot) => (s.rows.lookup k).getD .unknown
  log root (.returned start call after.directory (lookup before) answer (lookup after))
  return (start, answer)

private def deliver (root : System.FilePath) (result : Nat × Reply) : IO Reply := do
  log root (.delivered result.1 result.2)
  return result.2

private def observed (root : System.FilePath) (cluster : String) (db : Connection)
    (store : Hydra.Completion.Store) : Hydra.Completion.Store where
  reserve k := do
    let .reserved ← deliver root (← capture root cluster db store (.reserve k))
      | throw (IO.userError "unexpected reserve reply")
  read k := do
    let .observed row ← deliver root (← capture root cluster db store (.read k))
      | throw (IO.userError "unexpected read reply")
    return row
  resolve k outcome := do
    let .resolved answer ← deliver root (← capture root cluster db store (.resolve k outcome))
      | throw (IO.userError "unexpected resolution reply")
    return answer

private def check (root : System.FilePath) (cluster : String) (db : Connection)
    (receipt : Receipt) : IO Unit := do
  let some promotion := Promotion.verify receipt | throw (IO.userError "invalid promotion receipt")
  let events ← (← IO.FS.lines (root / "events")).toList.mapM fun line =>
    IO.ofExcept (Lean.Json.parse line >>= fromJson? (α := Event))
  let indexed := events.zipIdx
  let [(closed, boundary)] := indexed.filterMap fun (e, i) =>
      match e with | .closed s => some (s, i) | _ => none
    | throw (IO.userError "expected one close")
  let [(activated, release)] := indexed.filterMap fun (e, i) =>
      match e with | .activated s => some (s, i) | _ => none
    | throw (IO.userError "expected one activation")
  let [(retained, checkpoint)] := indexed.filterMap fun (e, i) =>
      match e with | .retained s => some (s, i) | _ => none
    | throw (IO.userError "expected one protected checkpoint")
  let reopened ← snapshot db cluster
  let old : Writer := ⟨scope, primary, (root / primary.writer).toString⟩
  let fresh : Writer := ⟨scope, standby, (root / standby.writer).toString⟩
  let fence := receipt.fence.watermark
  let applied := receipt.activated.applied
  let protectedAt := { applied with offset := retained.flush }
  assertThat (boundary < release ∧ fence.offset ≤ closed.flush ∧ applied.offset ≤ activated.flush ∧
    activated.flush ≤ retained.flush ∧ retained.flush ≤ reopened.flush) "completion cut exceeds observed flush"
  let image := fun (pin : Writer) pos (s : Snapshot) =>
    (⟨{ pin with incarnation := s.directory }, pos, s.rows⟩ : Image)
  let deliveries : List (Nat × Nat × Reply) := indexed.filterMap fun (e, i) =>
    match e with | .delivered n answer => some (n, (i, answer)) | _ => none
  let starts : List (Hydra.ConcurrentGrants.Invocation Call Reply) := indexed.filterMap fun (e, i) =>
    match e with
    | .start call => some (Hydra.ConcurrentGrants.Invocation.mk i call (deliveries.lookup i))
    | _ => none
  let returns : List (Nat × Transaction) := indexed.filterMap fun (e, i) =>
    match e with
    | .returned n call directory prior answer after =>
      let pin := if i < boundary then old else fresh
      let reply := (deliveries.lookup n).map fun r => (r.1, answer)
      some (i, (⟨{ pin with incarnation := directory }, ⟨n, call, reply⟩, prior, answer, after⟩ : Transaction))
    | _ => none
  assertThat (starts.length = 13 ∧ deliveries.length = 12 ∧
      (deliveries.map Prod.fst).Nodup ∧ (deliveries.map Prod.fst).all (starts.map (·.start)).contains)
    "expected one lost completion answer"
  let [lost] := starts.filter (·.reply.isNone) | throw (IO.userError "missing lost answer")
  let .resolve k .succeeded := lost.call | throw (IO.userError "lost the wrong operation")
  let [delayed] := starts.filter (fun i => i.reply.any (·.1 > checkpoint))
    | throw (IO.userError "missing delayed answer")
  let .read saved := delayed.call | throw (IO.userError "delayed the wrong operation")
  assertThat (k = exposed ∧ saved = exposed ∧ delayed.start < lost.start ∧ lost.start < boundary)
    "unexpected lost or delayed operation"
  let tx := returns.map Prod.snd
  let points := returns.map fun (i, t) => (t.invocation.start, i)
  let serial : Serial := ⟨starts.filter (·.start < boundary), starts.filter (·.start ≥ boundary),
    fun n => (points.lookup n).getD 0, boundary⟩
  let x : Transfer := ⟨tx.takeWhile (·.invocation.start < boundary), image old fence closed,
    image fresh applied activated, tx.dropWhile (·.invocation.start < boundary),
    image fresh protectedAt reopened⟩
  let beforeRestart := { x with reopened := image fresh protectedAt retained }
  unless serial.check x && beforeRestart.check promotion old fresh protectedAt &&
      x.check promotion old fresh protectedAt &&
      serial.later.all (fun i => release < i.start && serial.point i.start < checkpoint) do
    throw (IO.userError "invalid completion history across writer restart")

end Probe

private def otherScope := "different scope"
private def pool := "routed-fixture"
private def slots : UInt64 := 4
private def managedKey : Key := ⟨30, 0⟩
private def grant : Hydra.Agent.ExecutionAuthority.Handle UInt64 UInt64 String :=
  ⟨managedKey, ⟨3, 9, 0, "selected output"⟩⟩
-- Repeat the first grant's operation, worker and work in the adjacent generation.
private def adjacent : Key := ⟨managedKey.request, managedKey.generation + 1⟩
private def resolved : Key := ⟨managedKey.request, managedKey.generation + 2⟩
private def original : GrantRecovery.Request UInt64 String :=
  ⟨grant.dispatch.claimant, none, grant.dispatch.descriptor⟩
private def nextGrant : GrantRecovery.Dispatch UInt64 UInt64 String :=
  ⟨4, original.claimant, 1, original.descriptor⟩
private def losingOperation : UInt64 := 5
private def replacement := { original with expected := some 0 }

private def identity : Hydra.Agent.Recovery.ExecutionIdentity := ⟨"fixture-boundary", "fixture-occurrence"⟩
private def jobset := "project/jobset".toUTF8
private def trigger := "exact-trigger".toUTF8
private def submission := "exact-submission".toUTF8
private def evaluatorBinding := "exact-evaluator-binding".toUTF8

private def intent (attempt : Hydra.Evaluator.Journal.Attempt) :
    Hydra.Realization.Registration.Intent Hydra.Evaluator.Journal.Attempt (List String) String ByteArray :=
  ⟨⟨attempt, ["job"], "out"⟩, 5, "accepted report".toUTF8⟩

private def service (psql root : System.FilePath) (name : String) : RecoveryPostgres.Service :=
  ⟨psql, root / "services.conf", name⟩

private def routingTarget (psql sqlite root : System.FilePath) : SQLiteRoute.Target :=
  ⟨sqlite, root / "gate-routes.sqlite", scope,
    #[⟨primary.writer, service psql root primary.writer⟩, ⟨standby.writer, service psql root standby.writer⟩]⟩

private def requireModeConflict (action : IO α) : IO Unit := do
  let .error error ← action.toBaseIO | throw (IO.userError "a different launch authority mode opened the pool")
  assertThat ((error.toString.splitOn "PostgreSQL launch pool uses a different authority mode").length > 1)
    s!"managed pool refused outside the authority-mode guard: {error}"

private def seedRouted (target : SQLiteRoute.Target) (old : RecoveryPostgres.Service) : IO Unit := do
  let execute := target.transaction
  let triggers ← PostgresJobsetRunRegistry.openWith execute
  let intents ← PostgresRealizationRegistration.openWith execute managedKey.request 100
  discard <| Postgres.openGuardedWith execute
  let (store, journal) ← SQLiteRoute.openPool target pool slots
  Hydra.Web.Jobsets.PostgresMode.bind execute (some "exact worker".toUTF8)
  let .accepted run ← triggers.ensure jobset trigger submission evaluatorBinding
    | throw (IO.userError "routed trigger could not register")
  assertThat ((← intents.ensure (intent run.attempt)) = .registered managedKey)
    "routed intent could not register"
  store.reserve grant.key
  assertThat ((← store.grant grant.key grant.dispatch.operation
    ⟨grant.dispatch.claimant, none, grant.dispatch.descriptor⟩) = .grant (.recorded (.granted 0)))
    "routed pool did not retain the exact grant"
  let some managed := journal.managed | throw (IO.userError "routed managed journal missing")
  assertThat ((← managed.claim grant.key grant.dispatch identity) = .acquired)
    "routed worker did not consume one launch permission"
  requireModeConflict (RecoveryPostgres.openService old pool slots)
  let client ← old.client
  let other := LaunchAuthority.routed otherScope (pure (some (primary, client)))
  requireModeConflict (RecoveryPostgres.openWith other pool slots)
  assertThat ((← RecoveryPostgres.readClaim old pool slots grant.key grant.dispatch).isNone)
    "a fixed detached worker recovered a routed launch claim"
  let payload := String.ofList (List.replicate (192 * 1024) 'x')
  assertThat ((← execute s!"SELECT length('{payload}')" true) = "196608")
    "routed transaction did not preserve the standard-input SQL path"

-- Run after the base backup. Hide only the accepted comparison from its caller.
private def replaceGrant (store : ReservedStore) : IO Unit := do
  store.reserve adjacent
  let lost : IO Unit := do
    let .grant (.recorded (.granted 0)) ← store.grant adjacent grant.dispatch.operation original
      | throw (IO.userError "comparison did not grant")
    throw (IO.userError "lost grant reply")
  let .error (.userError "lost grant reply") ← lost.toBaseIO
    | throw (IO.userError "did not lose the committed grant reply")
  -- The same proposal under a fresh operation now loses its comparison.
  -- Capacity remains for the later replacement.
  let .grant (.recorded .rejected) ← store.grant adjacent losingOperation original
    | throw (IO.userError "missing losing comparison")
  let .grant (.recorded (.granted 1)) ← store.grant adjacent nextGrant.operation replacement
    | throw (IO.userError "could not replace the unanswered grant")

-- Lose the decision reply after the base backup. The allocation remains held across promotion.
private def loseResolution (store : ReservedStore) : IO Unit := do
  store.reserve resolved
  let .grant (.recorded (.granted 0)) ← store.grant resolved grant.dispatch.operation original
    | throw (IO.userError "could not grant the generation for resolution replay")
  assertThat ((← store.dispatch resolved) = some grant.dispatch)
    "pending dispatch did not identify the held assignment"
  let lost : IO Unit := do
    let .committed ← store.resolve resolved grant.dispatch.claimant grant.dispatch.assignment .succeeded
      | throw (IO.userError "old writer did not resolve the held generation")
    throw (IO.userError "lost reserved resolution reply")
  let .error (.userError "lost reserved resolution reply") ← lost.toBaseIO
    | throw (IO.userError "did not lose the reserved resolution reply")

private def verifyRouted (target : SQLiteRoute.Target) : IO Unit := do
  let execute := target.transaction
  let triggers ← PostgresJobsetRunRegistry.openWith execute
  let intents ← PostgresRealizationRegistration.openWith execute managedKey.request 100
  let (store, journal) ← SQLiteRoute.openPool target pool slots
  Hydra.Web.Jobsets.PostgresMode.bind execute (some "exact worker".toUTF8)
  let .replayed run ← triggers.ensure jobset trigger submission "different input".toUTF8
    | throw (IO.userError "successor did not retain the trigger receipt")
  assertThat (run.binding.data = evaluatorBinding.data) "successor changed the evaluator binding"
  assertThat ((← intents.ensure (intent run.attempt)) = .registered managedKey)
    "successor allocated another generation for the selected report"
  assertThat ((← store.lookupGrantReceipt grant.key grant.dispatch.operation
    ⟨grant.dispatch.claimant, none, grant.dispatch.descriptor⟩) = some (.recorded (.granted 0)))
    "successor did not retain the original grant receipt"
  -- Both clients route to the successor. Neither answer depends on delivery order.
  let (retry, _) ← SQLiteRoute.openPool target pool slots
  let resolve := retry.resolve resolved grant.dispatch.claimant grant.dispatch.assignment
  let replayTask ← IO.asTask (resolve .succeeded)
  let current ← store.dispatch resolved
  assertThat (current.isNone ∧ (← IO.ofExcept replayTask.get) = .alreadyCommitted)
    "a terminal retry or dispatch disagreed with the protected decision"
  assertThat ((← resolve .failed) = .conflict)
    "a different decision replayed the terminal result"
  assertThat ((← retry.resolve resolved 10 grant.dispatch.assignment .succeeded) = .stale)
    "a different claimant replayed the terminal result"
  assertThat ((← retry.resolve resolved grant.dispatch.claimant 1 .succeeded) = .stale)
    "a different assignment replayed the terminal result"
  let some (.recorded (.granted 0)) ← store.lookupGrantReceipt resolved grant.dispatch.operation original
    | throw (IO.userError "successor lost the resolved generation's grant")
  let .grant (.recorded (.granted 0)) ← store.grant resolved grant.dispatch.operation original
    | throw (IO.userError "the resolved generation's grant did not replay at full capacity")
  let encoded := (toJson (LaunchLedger.postgresRouted target pool slots)).compress
  let detached : LaunchLedger ← IO.ofExcept (Json.parse encoded >>= fromJson?)
  let some claim ← detached.readClaim grant
    | throw (IO.userError "serialized detached authority lost the exact managed claim")
  assertThat (claim.identity = identity ∧ claim.quiescence = none)
    "successor changed the launch occurrence or invented quiescence"
  let .published (.ok (some authorized)) ← SQLiteRoute.observeLaunch target pool slots grant.key grant.dispatch
    | throw (IO.userError "the successor could not authorize entry for the exact held claim")
  assertThat (authorized.identity = identity) "the pre-entry check changed the occurrence"
  let wrong := { grant with dispatch := { grant.dispatch with descriptor := "unrelated dispatch" } }
  assertThat ((← detached.readClaim wrong).isNone) "detached executor accepted an unrelated claim"
  let .published (.ok none) ← SQLiteRoute.observeLaunch target pool slots wrong.key wrong.dispatch
    | throw (IO.userError "the pre-entry check accepted an unrelated dispatch")
  assertThat ((← store.resolve grant.key grant.dispatch.claimant grant.dispatch.assignment .succeeded) = .committed)
    "successor did not commit the same managed generation"
  let .published (.ok none) ← SQLiteRoute.observeLaunch target pool slots grant.key grant.dispatch
    | throw (IO.userError "the pre-entry check accepted a resolved but still-held claim")
  assertThat ((← detached.readClaim grant).isSome) "the pre-entry guard erased historical evidence"
  assertThat ((← store.authority grant.key) = .terminal grant.dispatch.assignment .succeeded)
    "fresh routing did not observe the new terminal decision"
  let held ← store.held
  assertThat (held.size = 4 ∧ held.contains (resolved, 0) ∧ held.contains (grant.key, 0) ∧
    held.contains (adjacent, 0) ∧ held.contains (adjacent, 1)) "successor did not retain all four allocations"
  let other : Key := ⟨31, 0⟩
  store.reserve other
  assertThat ((← store.grant other 1 ⟨9, none, "different output"⟩) = .reservationRefused)
    "successor admitted more work before the retained claim settled"

  -- At full capacity the old receipt still replays. Only the new operation is current.
  let some (.recorded (.granted 0)) ← store.lookupGrantReceipt adjacent grant.dispatch.operation original
    | throw (IO.userError "missing unanswered grant")
  let some (.recorded .rejected) ← store.lookupGrantReceipt adjacent losingOperation original
    | throw (IO.userError "promotion omitted the losing comparison")
  let .none ← store.lookupGrantReceipt other 1 ⟨9, none, "different output"⟩
    | throw (IO.userError "quota refusal left a comparison receipt")
  let .grant (.recorded .rejected) ← store.grant adjacent losingOperation original
    | throw (IO.userError "full quota blocked replay of the losing comparison")
  let .grant .conflict ← store.grant adjacent losingOperation { original with descriptor := "changed" }
    | throw (IO.userError "the losing operation forgot its descriptor")
  let replay := store.grant adjacent grant.dispatch.operation original
  let .grant (.recorded (.granted 0)) ← replay | throw (IO.userError "lost historical replay")
  let some (.recorded (.granted 1)) ← store.lookupGrantReceipt adjacent nextGrant.operation replacement
    | throw (IO.userError "missing replacement receipt")
  let .none ← store.lookupGrantReceipt grant.key nextGrant.operation replacement
    | throw (IO.userError "receipt crossed generations")
  assertThat ((← store.dispatch adjacent) = some nextGrant) "replay replaced the winning operation"
  let some managed := journal.managed | throw (IO.userError "missing successor journal")
  let .refused ← managed.claim adjacent grant.dispatch { identity with occurrence := "adjacent-fresh" }
    | throw (IO.userError "an old held grant authorized a fresh launch")
  let .unused ← journal.retire adjacent nextGrant | throw (IO.userError "could not retire unused winner")
  assertThat (← store.release adjacent 1) "could not release exact winner"
  let .grant (.recorded (.granted 1)) ← store.grant adjacent nextGrant.operation replacement
    | throw (IO.userError "release erased winning receipt")
  let remaining ← store.held
  assertThat (remaining.size = 3 ∧ remaining.contains (resolved, 0) ∧
    remaining.contains (grant.key, 0) ∧ remaining.contains (adjacent, 0))
    "settling the winner changed an unrelated hold"
  assertThat ((← store.authority adjacent) = .pending (some 1) ∧ (← store.dispatch adjacent).isNone)
    "a predecessor hold authorized the unheld winner"

-- Hold the actual scalar completion result through a received-but-unapplied
-- interval. No other completion operation runs between capture and release.
private def protectedRead (plan : Plan) (root : System.FilePath) (key : Key) :
    IO Observation := do
  let statement := Postgres.readStatement key
  let readerAlias := connection plan.candidate.psql.toString root.toString "reader" "postgres"
  let viaAlias := { plan with candidate := readerAlias }
  let writer := installation root plan.systemId primary
  let target := (installation root plan.systemId standby).directory
  let invalid := "invalid PostgreSQL read plan"
  requireGateError invalid (viaAlias.captureRead statement none (some target))
  for path in ["replica", writer.directory] do
    requireGateError invalid (viaAlias.captureRead statement (some writer) (some path))
  let cut ← viaAlias.captureRead statement (some writer) (some target)
  -- The control skips only the standby installation check. It is not
  -- delivered as an application observation.
  let control ← viaAlias.captureRead statement (some writer)
  IO.FS.writeFile (root / "read-cut") (toString (max cut.required.offset control.required.offset))
  assertThat ((← (← IO.getStdin).getLine) = "received\n") "missing receive signal"
  assertThat (← cut.release).isNone "receipt of WAL released a terminal answer"
  assertThat (← control.release).isNone "control did not see the paused standby"
  IO.FS.writeFile (root / "withheld") ""
  assertThat ((← (← IO.getStdin).getLine) = "sibling\n") "missing sibling signal"
  let some (observed, answer) ← control.release | throw (IO.userError "sibling not eligible for control")
  assertThat (observed.Covers cut.required ∧ (← Sql.parseObservation answer) = .terminal .succeeded)
    "sibling control missed the exposed resolution"
  assertThat (← cut.release).isNone "a different physical standby released the read"
  IO.FS.writeFile (root / "sibling-refused") ""
  assertThat ((← (← IO.getStdin).getLine) = "restored\n") "missing restored alias"
  assertThat (← cut.release).isNone "restoring the alias bypassed paused replay"
  IO.FS.writeFile (root / "still-paused") ""
  assertThat ((← (← IO.getStdin).getLine) = "applied\n") "missing replay signal"
  let some (applied, value) ← cut.release | throw (IO.userError "replayed read unavailable")
  assertThat (applied.Covers cut.required ∧ cut.statement = statement) "wrong read evidence"
  Sql.parseObservation value

-- Missing route or replay evidence is an I/O failure, never a completion
-- observation. Poll the captured value without rerunning the original query.
private def readGuarded (routes : PromotionRoute.Store) (plan : Plan) (key : Key)
    (probes := 50) (afterReplay : IO Unit := pure ()) : IO Observation :=
  Postgres.readGuardedUsing (fun statement => do
    let request := plan.request
    let active := fun () => do
      assertThat ((← routes.observe request.scope) = .active request.expected request.watermark)
        "guarded read route unavailable"
    active ()
    let cut ← plan.captureRead statement
    for _ in [:probes] do
      if let some (_, answer) ← cut.release then
        afterReplay
        active ()
        return answer
      IO.sleep 20
    throw (IO.userError "guarded read replay unavailable")) key

private def checkCached (routes : PromotionRoute.Store) (plan : Plan)
    (old : RecoveryPostgres.Service) (root : System.FilePath) (endpoint : Connection)
    (cluster : String) : IO Unit := do
  let locate : IO (Option (Route × Connection)) := pure (some (primary, endpoint))
  let direct ← openPinnedRoutedStore scope locate (expectedWriter root plan.systemId)
  let completion := Probe.observed root cluster endpoint direct
  let guarded ← Postgres.openGuardedWith fun statement _ =>
    Postgres.Gate.transaction endpoint scope primary statement
  let observer := { guarded with read := fun k => readGuarded routes plan k }
  let changed := { plan.request with watermark := { plan.request.watermark with offset := 1 } }
  requireGateError "guarded read route unavailable"
    (readGuarded routes { plan with request := changed } exposed)
  assertThat ((← observer.read exposed) = .unknown) "missing guarded generation was not unknown"
  guarded.reserve exposed
  let some assignment ← guarded.assign exposed none | throw (IO.userError "missing guarded assignment")
  assertThat ((← observer.read exposed) = .pending) "guarded reservation did not replay"
  -- The same key in basic completion has a separate history. Keep its
  -- pending read in flight before the resolver loses its success reply.
  completion.reserve exposed
  completion.reserve undecided
  -- The same active route, cluster, database and rows cannot compensate
  -- for a different installation. Test the command used after schema open.
  let wrong := installation root plan.systemId standby
  let refused := "unexpected PostgreSQL writer installation"
  let misplaced := Postgres.pinnedCommand scope locate (fun _ => some wrong)
  let before ← Probe.snapshot endpoint cluster
  let wrongCluster := { installation root plan.systemId primary with systemId := plan.systemId + 1 }
  requireGateError refused (Postgres.pinnedCommand scope locate (fun _ => some wrongCluster)
    (Postgres.readStatement exposed))
  requireGateError refused (misplaced (Postgres.readStatement exposed))
  requireGateError refused (misplaced (Postgres.basicResolution exposed .failed))
  requireGateError refused (misplaced (Postgres.basicReservation ⟨key.request, 3⟩))
  requireGateError refused (plan.captureRead (Postgres.readStatement exposed) (some wrong))
  requireGateError "missing PostgreSQL writer installation"
    (Postgres.pinnedCommand scope locate (fun _ => none) (Postgres.readStatement exposed))
  assertThat (before.rows = (← Probe.snapshot endpoint cluster).rows) "rejected pin changed completion"
  let delayed ← Probe.capture root cluster endpoint direct (.read exposed)
  IO.FS.writeFile (root / "pending-cut") ""
  assertThat ((← (← IO.getStdin).getLine) = "paused\n") "missing pause signal"
  let lost : IO Unit := do
    let (_, .resolved .committed) ← Probe.capture root cluster endpoint direct (.resolve exposed .succeeded)
      | throw (IO.userError "first old-writer resolution did not commit")
    throw (IO.userError "lost completion reply")
  let .error (.userError "lost completion reply") ← lost.toBaseIO
    | throw (IO.userError "did not lose the first resolution reply")
  assertThat ((← guarded.resolve exposed assignment .cancelled) = .committed)
    "guarded cancellation did not commit"
  assertThat ((← guarded.read exposed) = .terminal .cancelled) "guarded cancellation invisible"
  requireGateError "guarded read replay unavailable" (readGuarded routes plan exposed 1)
  let basic := Probe.observed root cluster endpoint { direct with read := protectedRead plan root }
  assertThat ((← basic.read exposed) = .terminal .succeeded)
    "terminal read failed to expose the lost resolution"
  assertThat ((← observer.read exposed) = .terminal .cancelled)
    "guarded read returned basic status for the same generation"
  let client ← old.client
  let cached := LaunchAuthority.routed scope (pure (some (primary, client)))
  let (store, _) ← RecoveryPostgres.openWith cached pool slots
  assertThat ((← store.read grant.key) = .pending) "expected pending on the old route before fencing"
  replaceGrant store
  loseResolution store
  -- Withdraw the route after the candidate covers the answer, before delivery.
  let withdraw : IO Unit := do
    IO.FS.writeFile (root / "routed-ready") ""
    assertThat ((← (← IO.getStdin).getLine) = "withdrawn\n") "missing withdrawal signal"
  requireGateError "guarded read route unavailable"
    (readGuarded routes plan exposed (afterReplay := withdraw))
  requireGateError "guarded read route unavailable" (observer.read exposed)
  -- The parent signals after the successor has verified its terminal decision.
  assertThat ((← (← IO.getStdin).getLine) = "released\n") "missing release signal"
  assertThat (← (root / "routed-terminal").pathExists) "successor did not reach the terminal observation"
  requireGateError "guarded read route unavailable" (observer.read exposed)
  let .observed row ← Probe.deliver root delayed | throw (IO.userError "expected delayed read")
  assertThat (row = .pending) "delayed pre-decision read changed"
  requireEpochFence (direct.read exposed)
  requireEpochFence (direct.resolve undecided .cancelled)
  requireEpochFence (direct.reserve ⟨key.request, 3⟩)
  let raw ← old.transaction
    "SELECT state FROM hydra_reserved_launch_completion.recoverable_requests WHERE request_id = 30 AND generation = 0" true
  assertThat (raw = "pending") "old writer was unreachable or did not have the stale snapshot"
  requireEpochFence (store.authority grant.key)
  requireEpochFence (store.lookupGrantReceipt adjacent grant.dispatch.operation original)
  requireEpochFence (store.grant adjacent grant.dispatch.operation original)
  requireEpochFence (store.lookupGrantReceipt adjacent losingOperation original)
  requireEpochFence (store.grant adjacent losingOperation original)
  requireEpochFence (store.dispatch adjacent)
  requireEpochFence (store.dispatch resolved)
  requireEpochFence (store.resolve resolved grant.dispatch.claimant grant.dispatch.assignment .succeeded)
  requireEpochFence store.held
  requireEpochFence (RecoveryPostgres.readClaimWith cached pool slots grant.key grant.dispatch)
  IO.FS.writeFile (root / "cached-fenced") ""
  assertThat ((← (← IO.getStdin).getLine) = "restarted\n") "missing former writer restart"
  requireEpochFence (direct.read exposed)
  requireEpochFence (direct.resolve undecided .cancelled)
  requireEpochFence (direct.reserve ⟨key.request, 3⟩)

def main (args : List String) : IO Unit := do
  let [phase, psql, sqlite, root, cluster] := args
    | throw (IO.userError "expected PHASE PSQL SQLITE ROOT SYSTEM_ID")
  let some systemId := cluster.toNat? | throw (IO.userError "expected a PostgreSQL system identifier")
  let request : Request := ⟨"physical-gate", scope, primary, standby, ⟨s!"postgres:{systemId}", 0⟩⟩
  let admin := connection psql root "admin" "postgres"
  let candidate := connection psql root "replica" "postgres"
  let candidateApp := connection psql root "replica" "hydra_fixture_writer"
  let plan : Plan := ⟨request, admin, candidate, systemId, 1⟩
  let rootPath := System.FilePath.mk root
  let target := routingTarget psql sqlite rootPath
  let routing ← openStore sqlite target.database
  let expectPending := do
    assertThat ((← routing.observe scope) = .pending request) "an unobserved candidate exposed a route"
  let locate : IO (Option (Route × Connection)) := do
    let .active route _ ← routing.observe scope | return none
    return some (route, if route = primary then admin else candidate)
  let routed := openPinnedRoutedStore scope locate (expectedWriter rootPath systemId)
  match phase with
  | "provision" =>
    assertThat (Hydra.Completion.Postgres.Promotion.directFork? "1\t0/FF\tparent\n" 2 3 = none)
      "an older common ancestor was accepted as the exact source timeline"
    -- Both scopes must pass the writer gate to exercise the pool binding itself.
    assertThat (← Postgres.Gate.provision admin otherScope primary "") "could not provision the other scope"
    assertThat (← Postgres.Gate.provision admin scope primary "") "could not provision the primary scope"
    requireGateError "requires exactly one active route" (provision plan)
    assertThat ((← routing.provision scope primary request.watermark) = .created) "could not provision routing"
    let completion := Probe.observed rootPath cluster admin (← routed)
    completion.reserve key
    assertThat ((← completion.resolve key .succeeded) = .committed) "failed to protect completion on initial route"
    seedRouted target (service psql rootPath primary.writer)
    -- The alias never bound a pool or route. Remove only the disposable
    -- fixture row after testing the two-scope binding above.
    discard <| admin.batch #["DELETE FROM hydra_authority_gate.routes WHERE scope = 'different scope'"]
    assertThat (← provision plan) "could not dedicate the active gate"
    assertThat (← provision plan) "exact dedication retry failed"
    -- Retain an unsealed close in another database on this same cluster.
    discard <| admin.batch #["CREATE DATABASE legacy"]
    let legacy := { admin with database := admin.database.replace "dbname=postgres" "dbname=legacy" }
    assertThat (← Postgres.Gate.provision legacy scope primary "") "legacy provision failed"
    -- The same gate is open in a second database. Switch the endpoint
    -- after opening the store to catch checks performed only at setup.
    let targetDb ← IO.mkRef admin
    let switched ← openPinnedRoutedStore scope (do return some (primary, ← targetDb.get))
      (expectedWriter rootPath systemId)
    targetDb.set legacy
    let refused := "unexpected PostgreSQL writer installation"
    requireGateError refused (switched.read key)
    requireGateError refused (switched.reserve exposed)
    requireGateError refused (switched.resolve exposed .failed)
    discard <| legacy.batch #["ALTER TABLE hydra_authority_gate.routes SET UNLOGGED"]
    requireGateError "unexpected dedicated gate index" (provision { plan with old := legacy })
    discard <| legacy.batch #["ALTER TABLE hydra_authority_gate.routes SET LOGGED"]
    discard <| legacy.batch #["CREATE UNIQUE INDEX dedicated_scope ON hydra_authority_gate.routes (scope)"]
    requireGateError "unexpected dedicated gate index" (provision { plan with old := legacy })
    let some _ ← Postgres.Gate.close legacy request "" | throw (IO.userError "legacy close failed")
    requireGateError "requires exactly one active route" (provision { plan with old := legacy })
  | "legacy" =>
    let legacy := fun (c : Connection) => { c with database := c.database.replace "dbname=postgres" "dbname=legacy" }
    let prior := { plan with old := legacy admin, candidate := legacy candidate }
    let "closed" ← prior.candidate.batch #[s!"SELECT {Postgres.Gate.stateQuery request}"]
      | throw (IO.userError "legacy close marker did not replay")
    let "t" ← prior.candidate.batch #[s!"SELECT {Postgres.Gate.cutoffQuery request} IS NOT NULL"]
      | throw (IO.userError "legacy cutoff did not replay")
    let effects := backend prior
    assertThat ((← effects.replay request).isNone) "legacy close supplied replay coverage"
    requireGateError "requires exactly one active route" (effects.fence request)
  | "cached" =>
    let statement := "SELECT 'test'"
    let other := systemId + 1
    let mark := { request with watermark := ⟨s!"postgres:{other}", 0⟩ }
    let wrongCluster := { plan with systemId := other, request := mark }
    mustReject (wrongCluster.captureRead statement) "wrong cluster read"
    mustReject (plan.captureRead "SELECT NULL::text") "missing scalar result"
    mustReject (({ plan with sourceTimeline := 2 } : Plan).captureRead statement)
      "wrong timeline read"
    let wrong := { request with scope := otherScope }
    mustReject (({ plan with request := wrong } : Plan).captureRead statement) "wrong scope read"
    let otherDb := { candidate with database := candidate.database.replace "dbname=postgres" "dbname=legacy" }
    let crossed ← ({ plan with candidate := otherDb } : Plan).captureRead statement
    assertThat (← crossed.release).isNone "different standby database authorized release"
    let writerEndpoint := connection psql root primary.writer "postgres"
    let writer ← ({ plan with candidate := writerEndpoint } : Plan).captureRead statement
    assertThat (← writer.release).isNone "writer was taken for a standby"
    checkCached routing plan (service psql rootPath primary.writer) rootPath
      (connection psql root primary.writer "postgres") cluster
  | "unreachable" =>
    mustReject (run routing.routes (backend plan) request) "promotion accepted an unavailable former writer"
    expectPending
    mustReject routed "a pending route issued a completion connection"
    mustReject (SQLiteRoute.readClaim target pool slots grant.key grant.dispatch)
      "a pending route issued a detached claim read"
  | "behind" =>
    assertThat ((← run routing.routes (backend plan) request) = .refused .replay)
      "promotion accepted a standby below the protected fence"
    assertThat (!(← Postgres.Gate.provision admin otherScope primary ""))
      "a manager added a scope to the closed writer"
    requireGateError "dedicated_scope" (admin.batch #["INSERT INTO hydra_authority_gate.routes (scope, writer, epoch)
      VALUES ('late', 'alias', 42) ON CONFLICT (scope) DO NOTHING"])
    requireEpochFence (Postgres.Gate.transaction admin otherScope primary "SELECT 1")
    expectPending
    Probe.log rootPath (.closed (← Probe.snapshot admin cluster))
  | "applied-before-record" =>
    assertThat ((← run routing.routes (backend plan) request) = .refused .activation)
      "numeric replay coverage allowed physical promotion without the durable cutoff record"
    expectPending
  | "wrong-cut" =>
    let changes := #[
      { request with operation := "another-promotion" },
      { request with scope := "another-scope" },
      { request with expected := ⟨"another-primary", primary.epoch⟩ },
      { request with expected := ⟨primary.writer, 3⟩, candidate := ⟨standby.writer, 4⟩ }]
    for changed in changes do
      let other := { plan with request := changed }
      mustReject ((backend other).fence changed) "a different request used the applied fence cutoff"
    let wrongSource := { plan with sourceTimeline := 2 }
    mustReject ((backend wrongSource).fence request) "the applied fence was accepted on a different source timeline"
    expectPending
  | "staged" =>
    let routes : Routes := { routing.routes with install := fun checked => do
      candidateCannotServe candidateApp
      IO.FS.writeFile (rootPath / "staged-cutoff") (toString checked.receipt.fence.watermark.offset)
      IO.sleep 60000
      throw (IO.userError "fixture coordinator was not interrupted before route install") }
    discard <| run routes (backend plan) request
    throw (IO.userError "could not recover and stage the applied cutoff with the old endpoint unreachable")
  | "published" =>
    let wrongSource := { plan with sourceTimeline := 2 }
    mustReject ((backend wrongSource).fence request) "a staged writer accepted a different source fork"
    let .published receipt ← run routing.routes (backend plan) request
      | throw (IO.userError "could not publish the exact staged writer")
    let staged ← IO.FS.readFile (rootPath / "staged-cutoff")
    assertThat (toString receipt.fence.watermark.offset = staged) "exact recovery changed the durable fenced cutoff"
    assertThat ((← routing.observe scope) = .active standby receipt.fence.watermark)
      "route did not retain its protected cut"
    candidateCannotServe candidateApp
  | "released" =>
    let .published receipt ← run routing.routes (backend plan) request
      | throw (IO.userError "could not recover the exact installed receipt")
    let wrongCut := { receipt with fence.watermark := request.watermark }
    assertThat (!(← release plan wrongCut)) "a weaker cutoff opened the staged writer"
    candidateCannotServe candidateApp
    assertThat (← release plan receipt) "could not release the committed writer"
    assertThat (← release plan receipt) "exact release was not idempotent"
    assertThat (!(← Postgres.Gate.provision candidate otherScope standby ""))
      "a fresh manager widened the promoted inventory"
    Probe.log rootPath (.activated (← Probe.snapshot candidate cluster))
    let completion := Probe.observed rootPath cluster candidate (← routed)
    assertThat ((← completion.read key) = .terminal .succeeded)
      "the guarded adapter lost an acknowledged completion across promotion"
    assertThat ((← completion.read exposed) = .terminal .succeeded)
      "successor lost a terminal read after a lost resolution reply"
    assertThat ((← completion.resolve exposed .succeeded) = .alreadyCommitted)
      "retry made a second first commit"
    assertThat ((← completion.resolve exposed .failed) = .conflict)
      "changed resolution overwrote an exposed decision"
    assertThat ((← completion.read undecided) = .pending)
      "another generation's commit changed this reservation"
    assertThat ((← completion.resolve undecided .failed) = .committed)
      "could not resolve an undecided generation on the successor"
    let answer ← Hydra.Completion.Postgres.Gate.transaction candidateApp scope standby
      "SELECT string_agg(event, ',') FROM public.events"
    assertThat (answer = "before-fence") "the new writer lost data from an in-flight former writer transaction"
    verifyRouted target
    Probe.log rootPath (.retained (← Probe.snapshot candidate cluster))
    IO.FS.writeFile (rootPath / "routed-terminal") ""
  | "reopened" =>
    let .published receipt ← run routing.routes (backend plan) request
      | throw (IO.userError "lost installed receipt after successor restart")
    Probe.check rootPath cluster candidate receipt
  | _ => throw (IO.userError s!"unknown PostgreSQL gate fixture phase: {phase}")
