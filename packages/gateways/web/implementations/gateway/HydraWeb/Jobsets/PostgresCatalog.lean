module

public import HydraRegistryStorage.RealizationRegistration
public import HydraWeb.Jobsets.CatalogSql
public import HydraWeb.Jobsets.PostgresMode
public import HydraWeb.Jobsets.NativeAdmission
public import HydraWorkerRecoveryPostgres.Routing
import HydraSqlPostgres.Codec

/-! One statement observes a page of configured registrations and the reserved
authorities of a native PostgreSQL gateway. An assignment is independent of
slot settlement, worker activity, retained output and publication. -/

public section

namespace Hydra.Web.Jobsets.PostgresCatalog

open Lean Hydra.Controller Hydra.Completion Hydra.Jobset
open Hydra.Agent.RecoveryPostgres

private def invalid := IO.userError "inconsistent PostgreSQL catalog observation"

private def blob (bytes : ByteArray) : String := Hydra.Sql.Postgres.sqlBytes bytes

open PostgresMode (nullable)

private def pins (binding : ByteArray) (route : Option Routing.Target)
    (evaluation : Option ByteArray) (pool : String) (slots : Nat) (evidence : Option PostgresMode.Evidence) : String :=
  let scope := route.map (·.scope)
  let identity := PostgresMode.authority route
  let policy := PostgresMode.bindingHex (some binding) scope evaluation
  let evaluator := evaluation.elim "" fun bytes => s!"
    AND EXISTS (SELECT 1 FROM hydra_web_gateway.evaluation_mode
      WHERE singleton AND binding = {blob bytes})
    AND EXISTS (SELECT 1 FROM hydra_reserved_evaluation.slot_pool
      WHERE singleton AND name = {blob bytes})"
  let realization := match evidence with
    | some policy => policy.pins binding evaluation
    | none => s!"EXISTS (SELECT 1 FROM hydra_reserved_launch_completion.slot_pool
      WHERE singleton AND name = {blob pool.toUTF8} AND slots = {slots}
        AND launch_route_scope IS NOT DISTINCT FROM {nullable scope}
        AND launch_route_authority IS NOT DISTINCT FROM {nullable identity})"
  s!"EXISTS (SELECT 1 FROM hydra_web_gateway.completion_mode
      WHERE singleton AND mode = 'native-worker' AND binding = {policy.sqlBytea})
    AND {realization}
    AND NOT EXISTS (SELECT 1 FROM hydra_jobset_run_registry.allocation)
    {evaluator}"

-- Operation zero is a real winner. An absent request is distinct from a
-- pending request without a winner. Never substitute a historical grant.
private def authority := "CASE
    WHEN r.winning_operation IS NULL THEN concat(coalesce(r.state, 'unknown'), '|')
    WHEN g.assignment IS NOT NULL AND g.claimant = 0
      THEN concat(r.state, ':', g.assignment, '|', encode(g.descriptor, 'hex'))
    ELSE 'invalid' END"

private def joins (schema key : String) := s!"
  LEFT JOIN {schema}.recoverable_requests AS r
    ON (r.request_id, r.generation) = ({key}, 0)
  LEFT JOIN {schema}.recoverable_grants AS g
    ON (g.request_id, g.generation, g.operation) = (r.request_id, r.generation, r.winning_operation)"

private def slot (schema : String) (enabled : Bool) : String :=
  if !enabled then "" else s!"
    LEFT JOIN {schema}.slot_grants AS s
      ON (s.request_id, s.generation, s.operation) = (g.request_id, g.generation, g.operation)"

private def winner (enabled : Bool) : String :=
  if !enabled then "'-'" else "CASE
    WHEN r.winning_operation IS NULL THEN '-'
    WHEN s.held IS NOT NULL THEN concat(g.operation, ':', g.claimant, ':', g.assignment, ':', s.held::int)
    ELSE 'invalid' END"

private def statement (guard schema : String) (evaluation readGrants : Bool) (scopes : Array Scope)
    (query : CatalogQuery) : String :=
  let values := scopes.mapIdx fun i scope => s!"({i}, {blob (toJson scope).compress.toUTF8})"
  let configured := if values.isEmpty then "SELECT 0, NULL::bytea WHERE false"
    else "VALUES " ++ String.intercalate "," values.toList
  let upper := query.before.elim "" fun cursor => s!"AND invocation < {cursor.id}"
  let evaluate := if evaluation then authority else "'unknown|'"
  let evalGrant := winner (readGrants && evaluation)
  let evaluator := if evaluation then joins "hydra_reserved_evaluation" "p.invocation" ++
    slot "hydra_reserved_evaluation" readGrants else ""
  let realize := joins schema "b.request_id" ++
    slot schema readGrants
  -- The indexed lateral seeks return only IDs, including one extra for
  -- continuation. Fetch bindings and decisions for the displayed IDs only.
  s!"WITH configured(idx, scope) AS ({configured}), candidates AS (
    SELECT c.idx, k.invocation FROM configured c CROSS JOIN LATERAL (
      SELECT invocation FROM hydra_jobset_run_registry.runs t
      WHERE md5(t.scope) = md5(c.scope) AND t.scope = c.scope {upper}
      ORDER BY invocation DESC LIMIT {query.limit + 1}
    ) k ORDER BY invocation DESC LIMIT {query.limit + 1}
  ), page AS (
    SELECT * FROM candidates ORDER BY invocation DESC LIMIT {query.limit}
  ), observations AS (
    SELECT NULL::bigint AS invocation, NULL::numeric AS request_id,
      CASE WHEN {guard} THEN (SELECT count(*)::text FROM candidates) ELSE 'invalid' END AS line
    UNION ALL
    SELECT p.invocation, NULL, concat(p.idx, '|', encode(t.trigger_id, 'hex'), ':', p.invocation, ':',
      encode(t.submission, 'hex'), ':', encode(t.binding, 'hex'), '|', {evaluate}, '|', {evalGrant})
    FROM page p JOIN hydra_jobset_run_registry.runs t USING (invocation) {evaluator}
    UNION ALL
    SELECT p.invocation, b.request_id, concat('build|', b.invocation, ':', b.attempt, ':',
      encode(b.name, 'hex'), ':', encode(b.selection, 'hex'), ':', b.ordinal, ':',
      CASE WHEN r.winning_operation IS NOT NULL THEN encode(b.evidence, 'hex') END,
      ':', b.request_id, '|', {authority}, '|', {winner readGrants})
    FROM page p JOIN hydra_realization_registration.bindings b
      ON b.invocation = p.invocation AND b.attempt = 0 {realize}
  )
  SELECT line FROM observations ORDER BY invocation DESC NULLS FIRST, request_id NULLS FIRST"

private def check (answer descriptor : String) (expected : IO String) : IO Authorized.Entry := do
  let entry ← Sql.parseAuthorityEntry answer
  match entry with
  | .unknown | .pending none => unless descriptor.isEmpty do throw invalid
  | .terminal .. | .pending (some _) =>
    unless descriptor == Sql.encodeBlob (← expected).toUTF8 do throw invalid
  return entry

private def producer (run : DurableReceipt) : IO String := do
  let retained := run.binding.producer
  let some authority := retained.authority | throw invalid
  let some operation := retained.operation | throw invalid
  let work ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create run.attempt authority
    retained.profile retained.journalSource operation)
  return work.encode

private def observeWork (key : Key) (entry : Authorized.Entry) (grant : Option String) : IO Work :=
  grant.elim (pure (CatalogSql.work key entry)) (CatalogSql.observe key entry)

private def build (worker : NativeWorker.Pool) (run : DurableReceipt)
    (encoded answer descriptor : String) (grant : Option String) : IO CatalogBuild := do
  let #[(intent, key)] ← RegistrationSql.decodeInventory RegistrationSql.decodeUInt64 encoded
    | throw invalid
  let selection : Selection := ⟨intent.origin.name, intent.origin.selection⟩
  unless intent.origin.attempt == run.attempt && run.binding.selections.contains selection do throw invalid
  let entry ← check answer descriptor do
    let evidence ← WorkEvidence.decode intent
    IO.ofExcept (worker.descriptor ⟨evidence.derivationPath, evidence.outputs⟩ selection.output)
  return ⟨selection, some intent.ordinal, ← observeWork key entry grant⟩

/-- Read only through the transaction runner that opened the native worker.
The same configured scopes and service token must be retained across calls.
Invocation order is not commit order. A later page can miss a concurrent
registration with a previously allocated ID. -/
def read (execute : Hydra.Sql.Postgres.Transaction) (worker : NativeWorker.Pool)
    (binding : ByteArray) (route : Option Routing.Target) (evaluation : Option ByteArray)
    (pool : String) (slots : Nat) (targets : Array Jobset) (token : String)
    (query : CatalogQuery) (readGrants := false) (evidence : Option PostgresMode.Evidence := none) : IO CatalogResult := do
  unless query.valid && query.limit ≤ maxHistoryPageSize do throw invalid
  if query.before.any (·.scope != token) then return .expired
  let scopes := targets.map fun target => (target.project, target.name)
  if let some policy := evidence then
    unless policy.scope == route.map (·.scope) && policy.authority == PostgresMode.authority route &&
        policy.pool == pool && policy.slots.toNat == slots do throw invalid
  let guard := pins binding route evaluation pool slots evidence
  let schema := if evidence.isSome then "hydra_reserved_evidenced" else "hydra_reserved_launch_completion"
  let reply ← execute (statement guard schema evaluation.isSome readGrants scopes query) true
  let count :: rows := reply.splitOn "\n" | throw invalid
  let total ← Sql.parseNatIO "inconsistent PostgreSQL catalog observation" count
  let mut runs : Array CatalogRun := #[]
  let mut current : Option DurableReceipt := none
  for row in rows do
    let [kind, encoded, answer, descriptor, winnerRow] := row.splitOn "|" | throw invalid
    let grant := if readGrants then some winnerRow else none
    if kind == "build" then
      let some run := current | throw invalid
      let some previous := runs.back? | throw invalid
      let item ← build worker run encoded answer descriptor grant
      runs := runs.pop.push { previous with builds := previous.builds.push item }
    else
      let some scope := (Hydra.Sql.parseNat "invalid scope index" kind).toOption.bind (scopes[·]?) | throw invalid
      let (run, _) ← CatalogSql.parseRun scope encoded
      let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
      let entry ← check answer descriptor (producer run)
      let observed ← if evaluation.isSome then observeWork key entry grant else pure {}
      runs := runs.push ⟨scope.1, scope.2, ⟨run.binding.producer.historyEpoch, key.request.toNat⟩,
        some key.generation.toNat, observed, #[]⟩
      current := some run
  unless total ≤ query.limit + 1 && runs.size == min total query.limit do throw invalid
  let next := if runs.size < total then runs.back?.map fun r => ⟨token, r.handle.id⟩ else none
  let page : Catalog := ⟨.scheduled, token, runs, next⟩
  unless page.valid query do throw invalid
  return .page page

end Hydra.Web.Jobsets.PostgresCatalog
