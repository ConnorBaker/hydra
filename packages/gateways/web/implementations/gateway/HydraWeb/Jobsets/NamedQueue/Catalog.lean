module

public import HydraWeb.Jobsets.NamedQueue.Core
public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueueSQLite.DurableQueue.ProposalFile
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraCompletionSQLite.ResourceReserved
public import HydraRegistryStorage.RealizationRegistration
public import HydraRegistrySQLite.RealizationRegistration
public import HydraSqlApi.Batch
public import HydraSqlSQLite.Client
public import HydraWeb.Jobsets.CatalogSql
import HydraFoundation.Hex
import Init.Data.Array.Sort

public section

/-! Read a page of configured registrations and their intents, then consult
the named ledger for just that page. These are two separate observations.
Neither reading can authorize or initiate execution. -/

namespace Hydra.Web.Jobsets.NamedCatalog

open Lean Hydra.Controller Hydra.Completion Hydra.Jobset EvaluationEnrollment
open RealizationHandoff (SelectedIntent)

private structure Enrollment where
  run : DurableReceipt
  roster : Array GrantOffer
  intents : Array (SelectedIntent × Key)

private def Enrollment.key (e : Enrollment) : Key :=
  ⟨e.run.attempt.invocation, e.run.attempt.number⟩

private def invalid := IO.userError "inconsistent SQLite catalog observation"

-- Use configured scope bytes to select the page before joining intents.
-- Read one extra invocation to decide whether to issue a continuation.
private def pageQuery (scopes : Array ByteArray) (before : Option Nat) (limit : Nat) : String :=
  let values := scopes.mapIdx fun i scope =>
    s!"({i}, X'{RegistrationSql.encodeHex scope}')"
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

private def decodePage (limit : Nat) (rows : List String)
    (decode : Nat → String → IO α) : IO (Array α × Bool) := do
  let runs ← (rows.take limit).toArray.mapM fun row => do
    let [idx, encoded] := row.splitOn "|" | throw invalid
    let some i := idx.toNat? | throw invalid
    decode i encoded
  return (runs, rows.length > limit)

/-- Read configured registrations in descending invocation order, retaining
the scope index for each receipt decoder. The caller bounds the page size. -/
private def registryPage (sqlite database : System.FilePath) (scopes : Array ByteArray)
    (before : Option Nat) (limit : Nat) (decode : Nat → String → IO α) :
    IO (Array α × Bool) := do
  let page := pageQuery scopes before limit
  let text ← Hydra.Sql.readOnlySQLite sqlite database s!"
    BEGIN;
    SELECT NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation);
    {page}
    {runRows}
    COMMIT;"
  let "1" :: rows := text.splitOn "\n" | throw invalid
  decodePage limit rows decode

/-- Read the configured page and its original intents in one snapshot.
Check the ledger pin before decoding any registration. The caller bounds the
page size and compares the returned binding at the separate ledger read. -/
def scheduledPage (sqlite database : System.FilePath) (identity : String)
    (scopes : Array ByteArray) (before : Option Nat) (limit : Nat)
    (decode : Nat → String → IO α) :
    IO (Array α × Bool × Array (SelectedIntent × Hydra.Completion.Key) × String) := do
  unless Hydra.Hex.isLowerHex 64 identity do
    throw invalid
  let page := pageQuery scopes before limit
  let text ← Hydra.Sql.SQLite.query sqlite database s!"
    BEGIN;
    SELECT COALESCE((SELECT lower(hex(evaluation)) || ':' || lower(hex(realization))
      FROM hydra_queue_registration_identity WHERE singleton = 1
      AND NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation)
      AND EXISTS (SELECT 1 FROM hydra_queue_ledger_pin WHERE singleton = 1 AND identity = X'{identity}')), 'missing');
    {page}
    {runRows}
    SELECT '-';
    {page}
    {SQLiteRealizationRegistration.selectionColumns}
      FROM (SELECT CAST(invocation AS TEXT) AS wanted FROM page ORDER BY page.invocation DESC LIMIT {limit})
      CROSS JOIN hydra_realization_intents ON invocation = wanted
        AND attempt_number = '0' ORDER BY request_id;
    COMMIT;"
  let binding :: rows := text.splitOn "\n" | throw invalid
  if binding == "missing" then throw invalid
  let (runs, rest) := rows.span (· != "-")
  let "-" :: intentRows := rest | throw invalid
  let intents ← SQLiteRealizationRegistration.decodeSelections (String.intercalate "\n" intentRows)
  let (entries, more) ← decodePage limit runs decode
  return (entries, more, intents, binding)

private def registration (scopes : Array Scope) (idx : Nat) (row : String) :
    IO (DurableReceipt × ByteArray) := do
  let some scope := scopes[idx]? | throw invalid
  CatalogSql.parseRun scope row

private def enrollments (sqlite database : System.FilePath) (config : NamedQueue.Config)
    (identity : String) (scopes : Array Scope) (before : Option Nat) (limit : Nat) :
    IO (Array Enrollment × Bool × String) := do
  let (runs, more, intents, binding) ← scheduledPage sqlite database
    identity (scopes.map fun s => (toJson s).compress.toUTF8) before limit (registration scopes)
  let byAttempt := intents.toList.groupByKey (·.1.origin.attempt)
  let entries ← runs.mapM fun (run, raw) => do
    let roster ← IO.ofExcept (NamedQueue.decodeOffers config raw run.attempt)
    return (⟨run, roster, (byAttempt[run.attempt]?.getD []).toArray⟩ : Enrollment)
  return (entries, more, binding)

/-- Attribute the evaluation decision only to the original enrolled grant.
A successor may hold the same key with a different assignment. -/
def correlated {requests : Array (Key × Array GrantOffer)}
    (row : ResourceReservedSQLite.Decision requests Work) : Except String (Option SelectedGrant) := do
  let grant ← selectGrant <| List.ofFn fun j : Fin row.offers.size =>
    let (authority, op, _) := row.offers[j]
    (authority, op, row.reads[j.val]'(by rw [← row.source]; exact j.isLt))
  unless grant.map (·.2.2) == row.entry.assignment do throw "scheduled evaluator assignment changed"
  return grant

/-- Attach only the batch token and checked ordinal to an already visible
winning route. Registration, grant and proposal are independent observations. -/
private def annotate (batch : Option (Σ b : ProposalBatch.Batch, Array.KeyLookup ProposalBatch.Row (Fin b.rows.size)))
    (evaluation : Bool) (key : Key) (work : Work)
    (enrolled : GrantObservation → IO Bool) : IO Work := do
  let some ⟨batch, index⟩ := batch | return work
  let some grant := work.grant | return work
  let row : ProposalBatch.Row :=
    ⟨evaluation, key.request, key.generation, grant.operation, grant.claimant⟩
  let some index := index.get row | return work
  unless (← (enrolled grant).toBaseIO).toOption == some true do return work
  return { work with proposal := some ⟨batch.token, index.val + 1⟩ }

/-- Equal visible ordinals share a rank but occupy distinct places before later ones. -/
@[expose] def rankIndex (xs : Array Nat) := xs.mergeSort.positionsBy id xs.size

/-- Reindex within one already filtered catalog page. Retain the order of
matching proposals without publishing how many other jobs came before them. -/
def visiblePositions (runs : Array CatalogRun) : Array CatalogRun :=
  let positions := runs.flatMap fun run =>
    (#[run.evaluation] ++ run.builds.map (·.work)).filterMap fun work =>
      work.proposal.map (·.position)
  let ranks := rankIndex positions
  let update := fun (work : Work) =>
    { work with proposal := work.proposal.map fun p =>
      { p with position := 1 + ((ranks.get p.position).map Fin.val).getD 0 } }
  runs.map fun run =>
    { run with
      evaluation := update run.evaluation
      builds := run.builds.map fun build => { build with work := update build.work } }

private def ledger (readGrants : Bool) (sqlite : System.FilePath) (config : NamedQueue.Config)
    (reader : Option ProposalBatch.Reader) (lineage : LedgerLineage)
    (identity binding : String) (entries : Array Enrollment) : IO (Array CatalogRun) := do
  let mut requests := #[]
  for e in entries do
    requests := requests.push (e.key, e.roster)
    for (_, key) in e.intents do
      requests := requests.push (key, #[])
  let page ← ResourceReservedSQLite.decisionPage sqlite config.ledger lineage identity binding requests
    Prod.snd (if readGrants then some CatalogSql.observe else none)
  let scope : ProposalBatch.Scope := ⟨lineage.identity, identity, config.pool⟩
  let batch ← match readGrants, reader with
    | true, some read => do pure (← (read scope).toBaseIO).toOption.join
    | _, _ => pure none
  let batch := batch.map fun b => Sigma.mk (β := fun t : ProposalBatch.Batch =>
    Array.KeyLookup ProposalBatch.Row (Fin t.rows.size)) b (b.index scope page.toArray.size)
  -- Consume each row and its own source without retaining the whole page during annotation.
  let mut rest := page.toList
  let mut runs := #[]
  for e in entries do
    let row :: xs := rest | throw invalid
    unless row.key == e.key do throw invalid
    let evaluation ← annotate batch true row.key (row.winner.getD (CatalogSql.work row.key row.entry)) fun g =>
      pure (row.offers.any fun (_, op, call) => op == g.operation && call.claimant == g.claimant)
    rest := xs
    let grant ← IO.ofExcept (correlated row)
    let check := (NamedQueue.citations e.run e.intents.size).val
    let mut builds := #[]
    for (intent, key) in e.intents do
      let some (authority, op, n) := grant | throw invalid
      discard <| IO.ofExcept (check authority op n intent)
      let row :: xs := rest | throw invalid
      unless row.reads.toArray.isEmpty && row.key == key do throw invalid
      let work ← annotate batch false key (row.winner.getD (CatalogSql.work key row.entry)) fun g => do
        let offers ← DurableQueue.placements (.named config.resourceLimits) intent.evidence (intent := some intent)
        return offers.any (fun offer => offer.operation == g.operation && offer.claimant == g.claimant)
      rest := xs
      builds := builds.push {
        selection := ⟨intent.origin.name, intent.origin.selection⟩,
        ordinal := some intent.ordinal, work : CatalogBuild }
    runs := runs.push {
      project := e.run.scope.1, name := e.run.scope.2,
      handle := DurableService.handle e.run, attempt := some e.run.attempt.number.toNat,
      evaluation, builds : CatalogRun }
  unless rest.isEmpty do throw invalid
  return if batch.isSome then visiblePositions runs else runs

/-- The ordinary remote SQLite registry supplies registrations only.
Consult no evaluator, completion service or worker. -/
def readRegistry (sqlite database : System.FilePath) (targets : Array Jobset)
    (token : String) (q : CatalogQuery) : IO CatalogResult := do
  let some scopes ← CatalogSql.scopesFor invalid targets token q true (some Hydra.Config.maxSignedInt64)
    | return .expired
  let (rows, more) ← registryPage sqlite database
    (scopes.map fun s => (toJson s).compress.toUTF8) (q.before.map (·.id)) q.limit (registration scopes)
  let runs := rows.map fun (run, _) =>
    { project := run.scope.1, name := run.scope.2, handle := DurableService.handle run,
             attempt := some run.attempt.number.toNat, evaluation := {}, builds := #[] : CatalogRun }
  CatalogSql.checkedPage invalid .registry token q runs more

/-- Page in descending admission order. The caller supplies the identities
from the same open gateway, its fixed visible targets and its lifetime token.
The grant lookup follows the registration cut and can observe later progress. -/
def read (sqlite database : System.FilePath) (config : NamedQueue.Config)
    (lineage : LedgerLineage) (identity : String) (targets : Array Jobset)
    (token : String) (q : CatalogQuery) (readGrants := false) : IO CatalogResult := do
  let some scopes ← CatalogSql.scopesFor invalid targets token q (Agent.ReservationScope.valid identity)
    (some Hydra.Config.maxSignedInt64)
    | return .expired
  let (entries, more, binding) ← enrollments sqlite database config identity scopes
    (q.before.map (·.id)) q.limit
  let reader := config.proposalDirectory.map DurableQueue.ProposalFile.reader
  let runs ← ledger readGrants sqlite config reader lineage identity binding entries
  CatalogSql.checkedPage invalid .scheduled token q runs more

end Hydra.Web.Jobsets.NamedCatalog

end
