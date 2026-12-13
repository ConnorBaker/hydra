import Hydra.Web.Jobsets.NamedQueue
import Hydra.Web.Jobsets.CatalogSql
import Hydra.Web.Jobsets.ReadDetail
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Completion.ReservedSQLite
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLiteHistory
import Batteries.Tactic.OpenPrivate

/-! Read a page of configured registrations and their intents, then consult
the named ledger for just that page. These are two separate observations.
Neither reading can authorize or initiate execution. -/

namespace Hydra.Web.Jobsets.NamedCatalog

open Lean Hydra.Controller Hydra.Completion Hydra.Jobset EvaluationEnrollment
open RegistrationSql (SelectedIntent)
open private offers parse from Hydra.Web.Jobsets.NamedQueue
open private decodeRequest selectionColumns from Hydra.Controller.SQLiteRealizationRegistration
open private grantReceiptQuery authorityQuery from Hydra.Completion.ReservedSQLite
open private tablePrefix from Hydra.Completion.ResourceReservedSQLite

private structure Enrollment where
  run : DurableReceipt
  roster : Array GrantOffer
  intents : Array (SelectedIntent × Key)

private def Enrollment.key (e : Enrollment) : Key :=
  ⟨e.run.attempt.invocation, e.run.attempt.number⟩

private def invalid := IO.userError "inconsistent SQLite catalog observation"

-- Use configured scope bytes to select the page before joining intents.
-- Read one extra invocation to decide whether to issue a continuation.
private def pageQuery (scopes : Array Scope) (before : Option Nat) (limit : Nat) : String :=
  let values := scopes.mapIdx fun i scope =>
    s!"({i}, X'{Sql.encodeBlob (toJson scope).compress.toUTF8}')"
  let configured := if values.isEmpty then "SELECT 0, NULL WHERE 0"
    else "VALUES " ++ String.intercalate "," values.toList
  let upper := before.elim "" fun n => s!"WHERE invocation < {n}"
  s!"WITH configured(idx, scope) AS ({configured}), page AS (
    SELECT idx, invocation, trigger, submission, binding FROM configured
    CROSS JOIN hydra_jobset_runs INDEXED BY hydra_jobset_runs_scope_order USING (scope)
    {upper} ORDER BY invocation DESC LIMIT {limit + 1})"

private def runRows := "
    SELECT idx || '|' || lower(hex(trigger)) || ':' || invocation || ':' ||
      lower(hex(submission)) || ':' || lower(hex(binding))
      FROM page ORDER BY invocation DESC;"

private def registration (scopes : Array Scope) (row : String) : IO (DurableReceipt × ByteArray) := do
  let [idx, encoded] := row.splitOn "|" | throw invalid
  let some scope := idx.toNat?.bind (scopes[·]?) | throw invalid
  CatalogSql.parseRun scope encoded

private def registrations (sqlite database : System.FilePath) (config : NamedQueue.Config)
    (identity : String) (scopes : Array Scope) (before : Option Nat) (limit : Nat) :
    IO (Array Enrollment × Bool × String) := do
  let page := pageQuery scopes before limit
  let text ← SQLiteHistory.query sqlite database s!"
    BEGIN;
    SELECT lower(hex(evaluation)) || ':' || lower(hex(realization))
      FROM hydra_queue_registration_identity WHERE singleton = 1
      AND NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation)
      AND EXISTS (SELECT 1 FROM hydra_queue_ledger_pin WHERE singleton = 1 AND identity = X'{identity}');
    {page}
    {runRows}
    SELECT '-';
    {page}
    {selectionColumns}
      FROM (SELECT CAST(invocation AS TEXT) AS wanted FROM page ORDER BY page.invocation DESC LIMIT {limit})
      CROSS JOIN hydra_realization_intents ON invocation = wanted
        AND attempt_number = '0' ORDER BY request_id;
    COMMIT;"
  let binding :: rows := text.splitOn "\n" | throw invalid
  let (runs, rest) := rows.span (· != "-")
  let "-" :: intentRows := rest | throw invalid
  let intents ← RegistrationSql.decodeInventory decodeRequest (String.intercalate "\n" intentRows)
  let entries ← (runs.take limit).toArray.mapM fun row => do
    let (run, raw) ← registration scopes row
    let roster ← IO.ofExcept (parse raw >>= fun json => offers config json run.attempt)
    return (⟨run, roster, intents.filter (·.1.origin.attempt == run.attempt)⟩ : Enrollment)
  return (entries, runs.length > limit, binding)

-- Read only the winner in the same pinned transaction as its decision.
-- Historical charges can outlive a replacement or a terminal outcome.
private def decision (readGrants : Bool) (key : Key) : String :=
  authorityQuery tablePrefix key ++ if !readGrants then "" else s!"
    SELECT COALESCE((
      SELECT g.operation || ':' || g.claimant || ':' || g.assignment || ':' || g.slot_held
      FROM {tablePrefix}_requests AS r {SQLiteHistory.winningGrantJoin tablePrefix}
      WHERE {SQLiteHistory.keyCondition key "r."}
    ), '-');"

-- Each scalar statement produces one line. Keep the roster and intent
-- order unchanged in a single guarded, deferred transaction.
private def statements (readGrants : Bool) (e : Enrollment) : IO String := do
  let mut sql := decision readGrants e.key
  for (_, op, request) in e.roster do
    let bytes ← Sql.encodeDispatchDescriptor request.descriptor
    let receipt := grantReceiptQuery tablePrefix e.key op request bytes
    sql := sql ++ s!"\nSELECT COALESCE(({receipt}), 'unrecorded');"
  for (_, key) in e.intents do
    sql := sql ++ "\n" ++ decision readGrants key
  return sql

private def ledger (readGrants : Bool) (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (identity binding : String) (entries : Array Enrollment) : IO (List String) := do
  unless lineage.domain == tablePrefix do throw invalid
  let sql ← entries.mapM (statements readGrants)
  let reply ← SQLiteHistory.queryPinned lineage sqlite database s!"
    BEGIN;
    SELECT lower(hex(evaluation)) || ':' || lower(hex(realization))
      FROM hydra_queue_registration_binding WHERE singleton = 1
      AND EXISTS (SELECT 1 FROM hydra_resource_worker_scope WHERE singleton = 1 AND identity = X'{identity}');
    {String.intercalate "\n" sql.toList}
    COMMIT;"
  let got :: lines := reply.splitOn "\n" | throw invalid
  unless !binding.isEmpty && binding == got do throw invalid
  return lines

private def assignment : Authorized.Entry → Option Nat
  | .unknown => none
  | .pending current => current
  | .terminal n _ => some n

/-- Attribute the evaluation decision only to the original enrolled grant.
A successor may hold the same key with a different assignment. -/
def correlated (entry : Authorized.Entry) (reads : List GrantRead) :
    Except String (Option SelectedGrant) :=
  match selectGrant reads with
  | .error err => .error err
  | .ok grant =>
    if grant.map (·.2.2) == assignment entry then .ok grant
    else .error "scheduled evaluator assignment changed"

/-- The original lookup succeeded once and the decision still names that
assignment. This only concerns the retained ledger, independently of launch. -/
theorem correlated_terminal (n : Nat) (result : Outcome) (reads : List GrantRead)
    (authority : String) (op : UInt64) (m : Nat) :
    correlated (.terminal n result) reads = .ok (some (authority, op, m)) ↔
      m = n ∧ ∃ left right,
        reads = left ++ (authority, op, some (.recorded (.granted m))) :: right ∧
        Unassigned left ∧ Unassigned right := by
  rw [← selectGrant_some, correlated]
  cases h : selectGrant reads with
  | error => simp
  | ok grant =>
    simp only [assignment, Except.ok.injEq, beq_iff_eq]
    split
    · rename_i eq
      constructor
      · intro out
        cases out
        exact ⟨Option.some.inj eq, rfl⟩
      · exact fun h => congrArg _ h.2
    · rename_i ne
      simp only [reduceCtorEq, false_iff, not_and]
      rintro rfl rfl
      simp at ne

private def decisionRow (readGrants : Bool) (key : Key) (lines : List String) :
    IO (Authorized.Entry × Work × List String) := do
  let line :: tail := lines | throw invalid
  let entry ← Sql.parseAuthorityEntry line
  unless readGrants do return (entry, CatalogSql.work key entry, tail)
  let row :: rest := tail | throw invalid
  return (entry, ← CatalogSql.observe key entry row, rest)

private def decode (readGrants : Bool) (entries : Array Enrollment) (lines : List String) :
    IO (Array CatalogRun) := do
  let mut rest := lines
  let mut runs := #[]
  for e in entries do
    let (entry, evaluation, xs) ← decisionRow readGrants e.key rest
    rest := xs
    let mut reads := #[]
    for (authority, op, _) in e.roster do
      let line :: xs := rest | throw invalid
      rest := xs
      reads := reads.push (authority, op, ← Sql.parseGrantReceiptLookup line)
    let grant ← IO.ofExcept (correlated entry reads.toList)
    let mut builds := #[]
    for (intent, key) in e.intents do
      let some (authority, op, n) := grant | throw invalid
      discard <| IO.ofExcept (NamedQueue.citedReport e.run authority op n intent)
      let (_, work, xs) ← decisionRow readGrants key rest
      rest := xs
      builds := builds.push {
        selection := ⟨intent.origin.name, intent.origin.selection⟩,
        ordinal := some intent.ordinal, work : CatalogBuild }
    runs := runs.push {
      project := e.run.scope.1, name := e.run.scope.2,
      handle := DurableService.handle e.run, attempt := some e.run.attempt.number.toNat,
      evaluation, builds : CatalogRun }
  unless rest.isEmpty do throw invalid
  return runs

private def checkedPage (source : CatalogSource) (token : String) (q : CatalogQuery)
    (runs : Array CatalogRun) (more : Bool) : IO CatalogResult := do
  let next : Option CatalogCursor := if more then runs.back?.map fun run => ⟨token, run.handle.id⟩ else none
  let page : Catalog := ⟨source, token, runs, next⟩
  unless page.valid q do throw invalid
  return .page page

/-- The ordinary remote SQLite registry supplies registrations only.
Consult no evaluator, completion service or worker. -/
def readRegistry (sqlite database : System.FilePath) (targets : Array Jobset)
    (token : String) (q : CatalogQuery) : IO CatalogResult := do
  unless q.valid && q.limit ≤ maxHistoryPageSize do throw invalid
  if q.before.any (fun c => c.scope != token || c.id > 9223372036854775807) then return .expired
  let scopes := targets.map fun job => (job.project, job.name)
  let page := pageQuery scopes (q.before.map (·.id)) q.limit
  let text ← Sql.readOnlySQLite sqlite database s!"
    BEGIN;
    SELECT NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation);
    {page}
    {runRows}
    COMMIT;"
  let "1" :: rows := text.splitOn "\n" | throw invalid
  let runs ← (rows.take q.limit).toArray.mapM fun row => do
    let (run, _) ← registration scopes row
    return { project := run.scope.1, name := run.scope.2, handle := DurableService.handle run,
             attempt := some run.attempt.number.toNat, evaluation := {}, builds := #[] : CatalogRun }
  checkedPage .registry token q runs (rows.length > q.limit)

/-- Page in descending admission order. The caller supplies the identities
from the same open gateway, its fixed visible targets and its lifetime token.
The grant lookup follows the registration cut and can observe later progress. -/
def read (sqlite database : System.FilePath) (config : NamedQueue.Config)
    (lineage : LedgerLineage) (identity : String) (targets : Array Jobset)
    (token : String) (q : CatalogQuery) (readGrants := false) : IO CatalogResult := do
  unless q.valid && q.limit ≤ maxHistoryPageSize && Agent.ReservationScope.valid identity do
    throw invalid
  if q.before.any (fun c => c.scope != token || c.id > 9223372036854775807) then return .expired
  let scopes := targets.map fun job => (job.project, job.name)
  let (entries, more, binding) ← registrations sqlite database config identity scopes
    (q.before.map (·.id)) q.limit
  let runs ← decode readGrants entries (← ledger readGrants sqlite config.ledger lineage identity binding entries)
  checkedPage .scheduled token q runs more

end Hydra.Web.Jobsets.NamedCatalog
