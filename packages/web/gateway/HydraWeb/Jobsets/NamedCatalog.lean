import HydraWeb.Jobsets.NamedQueue
import HydraWeb.Jobsets.CatalogSql
import HydraWeb.Jobsets.ReadDetail
import HydraRegistrySql.SQLiteRealizationRegistration
import HydraCompletion.ResourceReservedSQLite

/-! Read a page of configured registrations and their intents, then consult
the named ledger for just that page. These are two separate observations.
Neither reading can authorize or initiate execution. -/

namespace Hydra.Web.Jobsets.NamedCatalog

open Lean Hydra.Controller Hydra.Completion Hydra.Jobset EvaluationEnrollment
open RegistrationSql (SelectedIntent)

private structure Enrollment where
  run : DurableReceipt
  roster : Array GrantOffer
  intents : Array (SelectedIntent × Key)

private def Enrollment.key (e : Enrollment) : Key :=
  ⟨e.run.attempt.invocation, e.run.attempt.number⟩

private def invalid := IO.userError "inconsistent SQLite catalog observation"

private def registration (scopes : Array Scope) (idx : Nat) (row : String) :
    IO (DurableReceipt × ByteArray) := do
  let some scope := scopes[idx]? | throw invalid
  CatalogSql.parseRun scope row

private def enrollments (sqlite database : System.FilePath) (config : NamedQueue.Config)
    (identity : String) (scopes : Array Scope) (before : Option Nat) (limit : Nat) :
    IO (Array Enrollment × Bool × String) := do
  let (runs, more, intents, binding) ← SQLiteRealizationRegistration.scheduledPage sqlite database
    identity (scopes.map fun s => (toJson s).compress.toUTF8) before limit (registration scopes)
  let entries ← runs.mapM fun (run, raw) => do
    let roster ← IO.ofExcept (NamedQueue.decodeOffers config raw run.attempt)
    return (⟨run, roster, intents.filter (·.1.origin.attempt == run.attempt)⟩ : Enrollment)
  return (entries, more, binding)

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

private def ledger (readGrants : Bool) (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (identity binding : String) (entries : Array Enrollment) : IO (Array CatalogRun) := do
  let mut requests := #[]
  for e in entries do
    requests := requests.push (e.key, e.roster)
    for (_, key) in e.intents do
      requests := requests.push (key, #[])
  let mut rest ← ResourceReservedSQLite.decisionPage sqlite database lineage identity binding requests
    (if readGrants then some CatalogSql.observe else none)
  let mut runs := #[]
  for e in entries do
    let (key, entry, winner, reads) :: xs := rest | throw invalid
    unless key == e.key do throw invalid
    let evaluation := winner.getD (CatalogSql.work key entry)
    rest := xs
    let grant ← IO.ofExcept (correlated entry reads)
    let mut builds := #[]
    for (intent, key) in e.intents do
      let some (authority, op, n) := grant | throw invalid
      discard <| IO.ofExcept (NamedQueue.citedReport e.run authority op n intent)
      let (actual, decision, winner, []) :: xs := rest | throw invalid
      unless actual == key do throw invalid
      let work := winner.getD (CatalogSql.work key decision)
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
  let (rows, more) ← SQLiteRealizationRegistration.registryPage sqlite database
    (scopes.map fun s => (toJson s).compress.toUTF8) (q.before.map (·.id)) q.limit (registration scopes)
  let runs := rows.map fun (run, _) =>
    { project := run.scope.1, name := run.scope.2, handle := DurableService.handle run,
             attempt := some run.attempt.number.toNat, evaluation := {}, builds := #[] : CatalogRun }
  checkedPage .registry token q runs more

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
  let (entries, more, binding) ← enrollments sqlite database config identity scopes
    (q.before.map (·.id)) q.limit
  let runs ← ledger readGrants sqlite config.ledger lineage identity binding entries
  checkedPage .scheduled token q runs more

end Hydra.Web.Jobsets.NamedCatalog
