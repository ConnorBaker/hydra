module

public import HydraJobsetApi.Service.Types
import all HydraJobsetApi.Service.Types.Catalog

/-! Command-indexed observations and the service invocation shared by the
HTTP gateway and its session semantics. -/

namespace Hydra.Protocol.JobsetGateway

open Hydra.Jobset (Command Summary Operations StepSummary CatalogQuery CatalogResult
  LogKey LogObservation Detail History HistoryResult HistoryCursor JobResult RunDetail
  TriggerResult Restart RestartResult ParityQuery ParityResponse ParityControl ParityControlResult Service)

/-- Check a returned page against the scoped request. Only a continuation
can report that the original upper bound has expired. -/
public def pageMatches (p n : String) (cursor : Option HistoryCursor) (limit : Nat) :
    HistoryResult → Bool
  | .unknown => true
  | .expired => cursor.isSome
  | .page page => page.project == p && page.name == n && page.valid cursor limit

/-- A job page preserves the segmented name as well as the enclosing
jobset and page request. No output is chosen by this lookup. -/
public def jobPageMatches (p n : String) (job : List String) (cursor : Option HistoryCursor)
    (limit : Nat) : JobResult → Bool
  | .unknown => true
  | .expired => cursor.isSome
  | .page page => page.history.project == p && page.history.name == n &&
      page.job == job && page.valid cursor limit

/-- An exact read requires a matching retained binding, independently of the
provider's reply. Never fall back to a derivation log when an attempt was requested. -/
public def scopedLogMatches (key : LogKey) (request : Jobset.LogRequest)
    (observation : LogObservation) : Bool :=
  let log := observation.log
  decide (log.key = key) && !log.source.trimAscii.isEmpty && !log.derivationPath.isEmpty &&
    log.text.utf8ByteSize ≤ 65536 && key.step.all (·.subject == log.derivationPath) &&
    match request, observation.logScope with
    | .derivation, .derivation => true
    | .attempt (some binding), .attempt id =>
      !id.authority.trimAscii.isEmpty && !id.attempt.trimAscii.isEmpty && !id.stream.trimAscii.isEmpty &&
        decide (binding = ⟨key, log.derivationPath, id⟩)
    | _, _ => false

/-- No current v1 reader has a retained attempt binding. -/
public def logMatches (key : LogKey) (observation : LogObservation) : Bool :=
  scopedLogMatches key .derivation observation

/-- An accepted exact read cannot substitute the current derivation log.
Its key, derivation, authority, attempt and stream match the retained evidence. -/
public theorem scopedLogMatches_attempt {key : LogKey} {retained : Option Jobset.LogBinding}
    {observation : LogObservation}
    (accepted : scopedLogMatches key (.attempt retained) observation) :
    ∃ id, observation.logScope = .attempt id ∧
      retained = some ⟨key, observation.log.derivationPath, id⟩ := by
  cases observation with
  | mk log scope =>
    cases retained <;> cases scope <;> simp [scopedLogMatches] at accepted
    exact ⟨_, rfl, congrArg some accepted.2.2⟩

/-- A checked v1 reply cannot attribute text to an attempt. -/
public theorem logMatches_derivation {key : LogKey} {observation : LogObservation}
    (accepted : logMatches key observation) : observation.logScope = .derivation := by
  cases observation with
  | mk log scope =>
    cases scope <;> simp_all [logMatches, scopedLogMatches]

/-- The v1 gateway checks the decimal encoding in addition to the
provider-independent catalog comparison. -/
public def catalogMatches (query : CatalogQuery) (answer : CatalogResult) : Bool :=
  answer.v1Scopes query && answer.matchesQuery query

/-- The split preserves the v1 query and reply checks. Only a continuation
can expire. The unsupported reply remains distinct from an empty page. -/
public theorem catalogMatches_iff (query : CatalogQuery) (answer : CatalogResult) :
    catalogMatches query answer ↔ query.valid ∧
      match answer with
      | .unsupported => True
      | .expired => query.before.isSome
      | .page page => page.valid query := by
  rcases query with ⟨before, limit⟩
  cases before <;> cases answer <;>
    simp [catalogMatches, CatalogResult.matchesQuery, CatalogResult.v1Scopes,
      CatalogQuery.valid, Jobset.CatalogCursor.valid, Jobset.Catalog.valid] <;> grind

/-- Operations advertised on a present jobset. An installed handler establishes
neither authorization nor eligibility for a particular request. -/
public structure DetailCapabilities where
  /-- A log lookup handler is installed. A particular log can still be absent. -/
  logsEnabled : Bool
  /-- A restart handler is installed. It may decline a fresh request. -/
  restartEnabled : Bool

/-- Report the handlers mounted on this service, independently of jobset settings. -/
public def detailCapabilities (service : Service) : DetailCapabilities :=
  ⟨service.logsEnabled, service.restart.isSome⟩

/-- The result type of a successful observation. An absent detail applies to
the requested key. Any present detail identifies that exact key. A present jobset
advertises log and restart support. A present run advertises log support. -/
public abbrev Reply : Command → Type
  | .list => Array Summary
  | .operations => Operations
  | .steps => Array StepSummary
  | .catalog query => { r : CatalogResult // catalogMatches query r }
  | .log key => Option { log : LogObservation // logMatches key log }
  | .read project name =>
    Option ({ detail : Detail // detail.project = project ∧ detail.name = name } × DetailCapabilities)
  | .history p n => Option { h : History // h.project = p ∧ h.name = n }
  | .historyPage p n cursor limit => { r : HistoryResult // pageMatches p n cursor limit r }
  | .jobPage p n job cursor limit => { r : JobResult // jobPageMatches p n job cursor limit r }
  | .run p n epoch id => Option ({ d : RunDetail // d.project = p ∧ d.name = n ∧
      d.epoch = epoch ∧ d.run.id = id ∧ ¬epoch.trimAscii.isEmpty = true ∧ d.validParent } × Bool)
  | .trigger _ _ _ _ => TriggerResult
  | .lookupTrigger _ _ _ _ => Option TriggerResult
  | .restart .. => RestartResult
  | .parityQuery query => { r : ParityResponse // query.matchesResponse r }
  | .parityControl _ => ParityControlResult

/-- The observable result of a call when the authority sends a reply. -/
public inductive Result (command : Command) where
  /-- The authority returned an observation of the requested operation. -/
  | observed (reply : Reply command)
  /-- The authority could not return an observation of the operation. -/
  | unavailable

/-- Check a service read before exposing it. A wrong key is a service failure,
distinct from a successful lookup of an absent key. -/
public def checkedRead (capabilities : DetailCapabilities) (project name : String)
    (answer : Option Detail) : Result (.read project name) :=
  match answer with
  | none => .observed none
  | some detail =>
    if h : detail.project = project ∧ detail.name = name then .observed (some (⟨detail, h⟩, capabilities))
    else .unavailable

/-- A history is scoped by the two requested names. The service supplies
the order and retention of its entries. -/
public def checkedHistory (p n : String) (answer : Option History) : Result (.history p n) :=
  match answer with
  | none => .observed none
  | some history =>
    if h : history.project = p ∧ history.name = n then .observed (some ⟨history, h⟩)
    else .unavailable

/-- Reusing a numeric identifier in another history cannot satisfy a run lookup. -/
public def checkedRun (enabled : Bool) (p n epoch : String) (id : Nat) (answer : Option RunDetail) :
    Result (.run p n epoch id) :=
  match answer with
  | none => .observed none
  | some detail =>
    if h : detail.project = p ∧ detail.name = n ∧ detail.epoch = epoch ∧
        detail.run.id = id ∧ ¬epoch.trimAscii.isEmpty = true ∧ detail.validParent then
      .observed (some (⟨detail, h⟩, enabled))
    else .unavailable

/-- A durable registration or replay requires an explicit occurrence identity.
The service remains responsible for the actual durable binding. -/
public def checkedTrigger (project name : String) (force : Bool) (identity : Option String)
    (answer : TriggerResult) : Result (.trigger project name force identity) :=
  match answer with
  | .registered run replayed epoch =>
    if identity.any (fun id => !id.trimAscii.isEmpty) && epoch.all (fun e => !e.trimAscii.isEmpty) then
      .observed (.registered run replayed epoch)
    else .unavailable
  | other => .observed other

/-- A read-only trigger lookup preserves absence and accepts only a nonblank
identity, replay flag, and nonblank optional epoch. -/
public def checkedLookupTrigger (project name triggerId : String) (force : Option Bool)
    (answer : Option TriggerResult) : Result (.lookupTrigger project name triggerId force) :=
  match answer with
  | none => .observed none
  | some (.registered run replayed epoch) =>
    if !triggerId.trimAscii.isEmpty && replayed && epoch.all (fun e => !e.trimAscii.isEmpty) then
      .observed (some (.registered run replayed epoch))
    else .unavailable
  | some other => .observed (some other)

/-- Service response before correlating a detail with the requested key. -/
public abbrev ServiceReply : Command → Type
  | .list => Array Summary
  | .operations => Operations
  | .steps => Array StepSummary
  | .catalog .. => CatalogResult
  | .log .. => Option LogObservation
  | .read .. => Option Detail
  | .history .. => Option History
  | .historyPage .. => HistoryResult
  | .jobPage .. => JobResult
  | .run .. => Option RunDetail
  | .trigger .. => TriggerResult
  | .lookupTrigger .. => Option TriggerResult
  | .restart .. => RestartResult
  | .parityQuery .. => ParityResponse
  | .parityControl .. => ParityControlResult

/-- A restart can acknowledge only a durable, distinct invocation. -/
public def checkedRestart (project name token : String) (request : Restart)
    (answer : RestartResult) : Result (.restart project name token request) :=
  match answer with
  | .registered run epoch replayed =>
    if !token.trimAscii.isEmpty && request.valid && request.runId < run && run < UInt64.size &&
        !epoch.trimAscii.isEmpty && epoch != request.epoch then
      .observed (.registered run epoch replayed)
    else .unavailable
  | other => .observed other

/-- A registration checked at the original restart command. A replay
selects the same kind of follow-up as a fresh acceptance. -/
public structure RestartAcceptance (p n token : String) (parent : Restart) (answer : RestartResult) where
  /-- Run number of the registered child. -/
  id : Nat
  /-- History epoch of the registered child. -/
  epoch : String
  /-- Whether this reply recovered a prior registration. -/
  replayed : Bool
  /-- The gateway checked the answer at this parent and occurrence. -/
  accepted : checkedRestart p n token parent answer = .observed (.registered id epoch replayed)

/-- Only a successful registration supplies a child to follow. -/
public def restartAcceptance? (p n token : String) (parent : Restart) (answer : RestartResult) :
    Option (RestartAcceptance p n token parent answer) :=
  match h : checkedRestart p n token parent answer with
  | .observed (.registered id epoch replayed) => some ⟨id, epoch, replayed, h⟩
  | _ => none

namespace RestartAcceptance

variable {p n token : String} {parent : Restart} {answer : RestartResult}

/-- A run at the registered child key carrying the original parent link. -/
public abbrev Child (a : RestartAcceptance p n token parent answer) :=
  { d : RunDetail // d.project = p ∧ d.name = n ∧ d.epoch = a.epoch ∧ d.run.id = a.id ∧
    d.parent = some ⟨some parent.epoch, parent.runId⟩ }

/-- Check a subsequent run answer against the accepted restart. Preserve
absence and log availability. A mismatched key or link fails the read. -/
public def readChild (a : RestartAcceptance p n token parent answer) (logsEnabled : Bool)
    (detail : Option RunDetail) : Except Unit (Option (a.Child × Bool)) :=
  match checkedRun logsEnabled p n a.epoch a.id detail with
  | .unavailable => .error ()
  | .observed none => .ok none
  | .observed (some (⟨d, hp, hn, he, hi, _⟩, logs)) =>
    if h : d.parent = some ⟨some parent.epoch, parent.runId⟩ then
      .ok (some (⟨d, hp, hn, he, hi, h⟩, logs))
    else .error ()

end RestartAcceptance

/-- Interpret one service response at the original decoded command. -/
public def checkReply (capabilities : DetailCapabilities) :
    (request : Command) → ServiceReply request → Result request
  | .list, summaries => .observed summaries
  | .operations, status => .observed status
  | .steps, steps => .observed steps
  | .catalog query, raw =>
    if h : catalogMatches query raw then .observed ⟨raw, h⟩ else .unavailable
  | .log _, none => .observed none
  | .log key, some log =>
    if h : logMatches key log then .observed (some ⟨log, h⟩) else .unavailable
  | .read project name, detail => checkedRead capabilities project name detail
  | .history p n, history => checkedHistory p n history
  | .historyPage p n cursor limit, raw =>
    if h : pageMatches p n cursor limit raw then .observed ⟨raw, h⟩ else .unavailable
  | .jobPage p n job cursor limit, raw =>
    if h : jobPageMatches p n job cursor limit raw then .observed ⟨raw, h⟩ else .unavailable
  | .run p n epoch id, detail => checkedRun capabilities.logsEnabled p n epoch id detail
  | .trigger project name force identity, answer => checkedTrigger project name force identity answer
  | .lookupTrigger project name triggerId force, answer => checkedLookupTrigger project name triggerId force answer
  | .restart p n token r, answer => checkedRestart p n token r answer
  | .parityQuery query, answer =>
    if h : query.matchesResponse answer then .observed ⟨answer, h⟩ else .unavailable
  | .parityControl _, answer => .observed answer

/-- Select the service action with the complete decoded command. -/
public def invoke (service : Service) : (c : Command) → IO (ServiceReply c)
  | .list => service.list
  | .operations => service.operations
  | .steps => service.steps
  | .catalog query => service.catalog query
  | .log key => service.log key
  | .read p n => service.read p n
  | .history p n => service.history p n
  | .historyPage p n cursor limit => service.historyPage p n cursor limit
  | .jobPage p n job cursor limit => service.jobPage p n job cursor limit
  | .run p n epoch id => service.run p n epoch id
  | .trigger p n f k => service.trigger p n f k
  | .lookupTrigger p n k force => service.lookupTrigger p n k force
  | .restart p n token r => match service.restart with
    | none => pure .conflict
    | some submit => submit p n token r
  | .parityQuery query => service.parityQuery query
  | .parityControl control => service.parityControl control

/-- Format safe server-side command context for diagnostic logs without
emitting secrets, trigger tokens, request bodies, or raw SQL. -/
public def describeCommand : Command → String
  | .list => "list"
  | .operations => "operations"
  | .steps => "steps"
  | .catalog query => s!"catalog limit={query.limit}"
  | .log key => s!"log {key.project}/{key.name} epoch={key.epoch} id={key.id}"
  | .read p n => s!"read {p}/{n}"
  | .history p n => s!"history {p}/{n}"
  | .historyPage p n _ limit => s!"historyPage {p}/{n} limit={limit}"
  | .jobPage p n _ _ limit => s!"jobPage {p}/{n} limit={limit}"
  | .run p n epoch id => s!"run {p}/{n} epoch={epoch} id={id}"
  | .trigger p n force _ => s!"trigger {p}/{n} force={force}"
  | .lookupTrigger p n _ _ => s!"lookupTrigger {p}/{n}"
  | .restart p n _ r => s!"restart {p}/{n} parent={r.epoch}/{r.runId}"
  | .parityQuery _ => "parityQuery"
  | .parityControl _ => "parityControl"

/-- Check the service result before delivery. A reporting failure after a
service exception leaves the response unavailable. -/
public def handle (service : Service) (report : IO.Error → IO Unit) (c : Command) :
    IO (Result c) := do
  match ← (invoke service c).toBaseIO with
  | .ok reply => return checkReply (detailCapabilities service) c reply
  | .error cause =>
    discard (report cause).toBaseIO
    return .unavailable

end Hydra.Protocol.JobsetGateway
