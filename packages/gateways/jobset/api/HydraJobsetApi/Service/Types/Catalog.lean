module

public import HydraJobsetApi.Service.Types.Core
public import HydraJobsetApi.Service.Types.Activity
import HydraFoundation.Hex
import HydraFoundation.KeysetScan

/-! Cross-jobset catalog observations, grant disclosures, cursors, and validation. -/

namespace Hydra.Jobset

/-- The evidence consulted for a cross-jobset observation. -/
public inductive CatalogSource where
  /-- Observations recorded by the invoking service. -/
  | direct
  /-- Registrations and available decisions from the scheduling authority. -/
  | scheduled
  /-- Only registrations are observable. -/
  | registry
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- An operation identity within one role and scheduling authority. -/
public structure WorkKey where
  /-- Request identifier within the authority. -/
  request : Nat
  /-- Generation of this request. -/
  generation : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- The current winning assignment in this role's ledger. The reservation
belongs to that assignment alone, independently of the work's outcome. -/
public structure GrantObservation where
  /-- Operation that obtained the winning grant. -/
  operation : UInt64
  /-- Identity authorized by the grant, scoped to its role and authority. -/
  claimant : UInt64
  /-- Assignment number for this request and generation. -/
  assignment : Nat
  /-- Whether this assignment still reserves capacity at the time of the read. -/
  held : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Position in one observed proposal matching this grant's route.
The opaque batch identity permits comparison only within the same proposal. -/
public structure ProposalObservation where
  /-- Opaque identifier shared by selections from the same planning batch. -/
  batch : String
  /-- One-based position among matching selections visible on this page. -/
  position : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Registration alone supplies no decision. Assignment is a separate
observation on pending work and does not attest a live worker. -/
public structure Work where
  /-- Observed operation status, if established. -/
  status : Option Status := none
  /-- Whether a current assignment was observed for pending work. -/
  assigned : Option Bool := none
  /-- Scheduling identity when known. -/
  request : Option WorkKey := none
  /-- Optional disclosure of the winner, including after settlement. -/
  grant : Option GrantObservation := none
  /-- Separate proposal evidence, only for a disclosed grant. -/
  proposal : Option ProposalObservation := none
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- One admitted realization, preserving the original selection. -/
public structure CatalogBuild where
  /-- Segmented name and output of this realization. -/
  selection : Selection
  /-- Registration ordinal within the attempt, if supplied. -/
  ordinal : Option Nat := none
  /-- Evidence for this build. -/
  work : Work
  deriving Repr

/-- A retained invocation. Realizations need not exhaust configured selections. -/
public structure CatalogRun where
  /-- Project at registration. -/
  project : String
  /-- Jobset within that project. -/
  name : String
  /-- Invocation identity for a history lookup. -/
  handle : RunHandle
  /-- Registered attempt number, if available. -/
  attempt : Option Nat := none
  /-- Progress of evaluation independent of any builds. -/
  evaluation : Work
  /-- Realizations known for this invocation. -/
  builds : Array CatalogBuild
  deriving Repr

/-- Continue strictly below an admission ID in the same catalog lifetime. -/
public structure CatalogCursor where
  /-- Opaque catalog lifetime, independent of individual history links. -/
  scope : String
  /-- Exclusive upper bound. -/
  id : Nat
  deriving BEq, ReflBEq, LawfulBEq, Repr, DecidableEq

/-- Request up to a positive number of invocations. -/
public structure CatalogQuery where
  /-- Omit on the first page. -/
  before : Option CatalogCursor
  /-- Requested width. Adapters may reject excessive requests. -/
  limit : Nat
  deriving BEq, ReflBEq, LawfulBEq, Repr, DecidableEq

/-- One page of visible registrations in decreasing invocation order.
Separate reads need not share a snapshot or a completion order. -/
public structure Catalog where
  /-- Evidence available to this observer. -/
  source : CatalogSource
  /-- Lifetime of the visible registration namespace. -/
  scope : String
  /-- One entry per visible invocation on this page. -/
  runs : Array CatalogRun
  /-- Optional continuation below the final invocation. It can return an empty page. -/
  next : Option CatalogCursor
  deriving Repr

/-- Local and durable catalogs continue below the last displayed invocation,
not the extra candidate that established the existence of another page. -/
public def Catalog.fromPage (source : CatalogSource) (scope : String) (runs : Array CatalogRun)
    (more : Bool) : Catalog :=
  ⟨source, scope, runs, Semantics.KeysetScan.continuation runs (fun r => ⟨scope, r.handle.id⟩) more⟩

/-- Missing capability, expired cursor and a successful empty page differ. -/
public inductive CatalogResult where
  | unsupported
  | expired
  | page (value : Catalog)
  deriving Repr

private def catalogScopeV1 (s : String) : Bool :=
  s.length ≤ 40 && s.toNat?.any fun n => 0 < n && toString n == s

/-- The v1 cursor carries a positive bound and a canonical decimal lifetime. -/
public def CatalogCursor.valid (cursor : CatalogCursor) : Bool :=
  0 < cursor.id && catalogScopeV1 cursor.scope

/-- Check the v1 cursor before a read. Adapters may also bound the width. -/
public def CatalogQuery.valid (query : CatalogQuery) : Bool :=
  0 < query.limit && query.before.all CatalogCursor.valid

private def Work.valid (work : Work) : CatalogSource → Bool
  | .direct => work.proposal.isNone && work.grant.isNone && work.request.isNone && work.assigned.isNone &&
      work.status.any (· != .cancelled)
  | .registry => work.proposal.isNone && work.grant.isNone && work.request.isNone && work.assigned.isNone && work.status.isNone
  | .scheduled => (work.proposal.all fun p =>
        work.grant.isSome && 0 < p.position && p.position ≤ 1024 &&
        Hydra.Hex.isLowerHex 32 p.batch) &&
      (work.assigned.isNone || work.status == some .pending) &&
      work.status.all (fun s => s != .running && work.request.isSome) &&
      (work.grant.isNone || work.assigned == some true ||
        work.status.any fun s => [.succeeded, .failed, .cancelled].contains s)

private def Catalog.checkRows (page : Catalog) (query : CatalogQuery) : Bool := Id.run do
  unless page.runs.size ≤ query.limit &&
      query.before.all (·.scope == page.scope) do return false
  let mut previous := query.before.map (·.id)
  let mut proposals : Array ProposalObservation := #[]
  for row in page.runs do
    unless 0 < row.handle.id && previous.all (row.handle.id < ·) &&
        !row.handle.epoch.any (·.trimAscii.isEmpty) && row.evaluation.valid page.source &&
        (page.source != .direct || row.attempt.isNone) do return false
    if let some p := row.evaluation.proposal then proposals := proposals.push p
    for build in row.builds do
      if let some p := build.work.proposal then proposals := proposals.push p
      unless validJob build.selection.name && validOutput build.selection.output &&
          build.work.valid page.source && (page.source != .direct || build.ordinal.isNone) do
        return false
    previous := some row.handle.id
  if let some first := proposals[0]? then
    unless proposals.size ≤ 1024 && proposals.all (·.batch == first.batch) &&
        (proposals.map (·.position)).qsort (· < ·) == (Array.range proposals.size).map (· + 1) do
      return false
  return page.next.all fun cursor =>
    page.runs.size == query.limit && cursor.scope == page.scope && some cursor.id == previous

/-- Compare a catalog observation with its request. Lifetimes are opaque
strings compared exactly. A continuation names the last row of a full page.
Only the provider can establish completeness and lifetime stability. -/
public def CatalogResult.matchesQuery (answer : CatalogResult) (query : CatalogQuery) : Bool :=
  0 < query.limit && query.before.all (0 < ·.id) && match answer with
    | .unsupported => true
    | .expired => query.before.isSome
    | .page value => value.checkRows query

/-- Check the v1 representation of the requested and returned lifetimes.
Use with `matchesQuery`, which checks the next cursor against the page. -/
public def CatalogResult.v1Scopes (answer : CatalogResult) (query : CatalogQuery) : Bool :=
  query.before.all (catalogScopeV1 ·.scope) && match answer with
    | .page value => catalogScopeV1 value.scope
    | _ => true

/-- A page suitable for the v1 gateway. -/
public def Catalog.valid (page : Catalog) (query : CatalogQuery) : Bool :=
  query.valid && catalogScopeV1 page.scope && page.checkRows query

end Hydra.Jobset
