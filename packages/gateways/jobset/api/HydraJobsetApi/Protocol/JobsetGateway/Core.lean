module

public import HydraJobsetApi.Service.Types
import all HydraJobsetApi.Service.Types.Catalog

/-! Command-indexed observations and the service invocation shared by the
HTTP gateway and its session semantics. -/

namespace Hydra.Protocol.JobsetGateway

open Hydra.Jobset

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

/-- The v1 gateway checks the decimal encoding in addition to the
provider-independent catalog comparison. -/
public def catalogMatches (query : CatalogQuery) (answer : CatalogResult) : Bool :=
  answer.v1Scopes query && answer.matchesQuery query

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

/-- Each decoded operation selects its action, service response, and the evidence
required to expose it. Only errors force diagnostic text; never print tokens. -/
public structure Operation where
  Raw : Type
  Checked : Type
  invoke : Service → IO Raw
  check : DetailCapabilities → Raw → Option Checked
  describe : Bool → String
  rejection : Raw → String := fun _ => "correlation_mismatch"

@[expose] public section

namespace Operation

@[reducible] def direct (describe : Bool → String) (invoke : Service → IO α)
    (accept : α → Bool := fun _ => true) (reason := "correlation_mismatch") : Operation :=
  ⟨α, α, invoke, fun _ x => if accept x then some x else none, describe, fun _ => reason⟩

@[reducible] def verified (describe : Bool → String) (invoke : Service → IO α) (accept : α → Bool) : Operation :=
  { Raw := α, Checked := { x // accept x }, invoke, describe
    check := fun _ x => if h : accept x then some ⟨x, h⟩ else none }

/-- Absence is a successful observation. Only a present, mismatched key fails. -/
@[reducible] def lookup (describe : Bool → String) (invoke : Service → IO (Option α))
    (valid : α → Prop) [DecidablePred valid]
    (decorate : DetailCapabilities → { x // valid x } → β)
    (reason : α → String := fun _ => "correlation_mismatch") : Operation :=
  ⟨Option α, Option β, invoke, fun caps => Option.mapM fun x =>
    if h : valid x then some (decorate caps ⟨x, h⟩) else none,
    describe, fun x => x.elim "correlation_mismatch" reason⟩

/-- Only a continuation may expire. A successful page preserves the scope,
upper bound, and (for a job) the exact attribute path, not just an output. -/
@[reducible] def page (describe : Bool → String) (invoke : Service → IO (PageResult α))
    (cursor : Option HistoryCursor) (valid : α → Bool) : Operation :=
  verified describe invoke fun | .unknown => true | .expired => cursor.isSome | .page x => valid x

def scope (p n : String) (verbose : Bool) : String :=
  if verbose then s!"project={p} jobset={n}" else s!"{p}/{n}"

def mismatch (p n project name : String) (fallback := "correlation_mismatch") : String :=
  if project != p then "project_mismatch" else if name != n then "jobset_mismatch" else fallback

end Operation

open Operation in
/-- One interpretation for HTTP, scoped forwarding and session traces. -/
@[reducible] def operation : Command → Operation
  | .list => direct (fun _ => "list") (·.list)
  | .operations => direct (fun _ => "operations") (·.operations)
  | .steps => direct (fun _ => "steps") (·.steps)
  | .catalog query => verified (fun v => if v then "catalog" else s!"catalog limit={query.limit}") (·.catalog query) (catalogMatches query)
  | .log k => lookup (fun v => s!"log {scope k.project k.name v} epoch={k.epoch} id={k.id}")
      (·.log k) (fun x => logMatches k x) (fun _ => id)
  | .read p n => lookup (fun v => s!"read {scope p n v}") (·.read p n)
      (fun d => d.project = p ∧ d.name = n) (fun caps d => (d, caps))
      (fun d => mismatch p n d.project d.name)
  | .history p n => lookup (fun v => s!"history {scope p n v}") (·.history p n)
      (fun h => h.project = p ∧ h.name = n) (fun _ => id) (fun h => mismatch p n h.project h.name)
  | .historyPage p n cursor limit => page (fun v => s!"historyPage {scope p n v} limit={limit}")
      (·.historyPage p n cursor limit) cursor fun h => h.project == p && h.name == n && h.valid cursor limit
  | .jobPage p n job cursor limit => page (fun v => s!"jobPage {scope p n v} limit={limit}")
      (·.jobPage p n job cursor limit) cursor fun j =>
        j.history.project == p && j.history.name == n && j.job == job && j.valid cursor limit
  | .run p n e i => lookup (fun v => s!"run {scope p n v} epoch={e} id={i}") (·.run p n e i)
      (RunDetail.corresponds p n e i) (fun caps d => (d, caps.logsEnabled))
      (fun d => mismatch p n d.project d.name <|
        if d.epoch != e then "epoch_mismatch" else if d.run.id != i then "run_id_mismatch"
        else if e.trimAscii.isEmpty then "blank_epoch" else if !d.validParent then "invalid_parent"
        else "correlation_mismatch")
  | .trigger p n f token =>
    direct (fun v => s!"trigger {scope p n v} force={f}" ++ if v then s!" hasTriggerId={token.isSome}" else "")
      (fun s => s.trigger p n f token) (fun
        | .registered _ _ epoch => token.any (fun k => !k.trimAscii.isEmpty) && epoch.all (fun e => !e.trimAscii.isEmpty)
        | _ => true) "missing_trigger_identity"
  | .lookupTrigger p n token force =>
    direct (fun v => s!"lookupTrigger {scope p n v}") (fun s => s.lookupTrigger p n token force) (fun
      | some (.registered _ replayed epoch) =>
        !token.trimAscii.isEmpty && replayed && epoch.all (fun e => !e.trimAscii.isEmpty)
      | _ => true) "invalid_lookup_trigger_reply"
  | .restart p n token r =>
    direct (fun v => s!"restart {scope p n v} " ++ if v then s!"parentEpoch={r.epoch} parentId={r.runId}"
        else s!"parent={r.epoch}/{r.runId}") (fun s => s.restart.elim (pure .conflict) (· p n token r)) (fun
      | .registered i e _ => !token.trimAscii.isEmpty && r.valid && r.runId < i && i < UInt64.size &&
          !e.trimAscii.isEmpty && e != r.epoch
      | _ => true) "invalid_restart_reply"
  | .parityQuery q => verified (fun _ => "parityQuery") (·.parityQuery q) q.matchesResponse
  | .parityControl ctrl => direct (fun _ => "parityControl") (·.parityControl ctrl)

end

/-- A reply stays indexed by the complete request even when payload types coincide. -/
public inductive Result (command : Command) where
  | observed (reply : (operation command).Checked)
  | unavailable

public def checkReply (caps : DetailCapabilities) (c : Command) (raw : (operation c).Raw) : Result c :=
  ((operation c).check caps raw).elim .unavailable .observed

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
  accepted : checkReply ⟨false, false⟩ (.restart p n token parent) answer = .observed (.registered id epoch replayed)

/-- Only a successful registration supplies a child to follow. -/
public def restartAcceptance? (p n token : String) (parent : Restart) (answer : RestartResult) :
    Option (RestartAcceptance p n token parent answer) :=
  match h : checkReply ⟨false, false⟩ (.restart p n token parent) answer with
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
  match checkReply ⟨logsEnabled, false⟩ (.run p n a.epoch a.id) detail with
  | .unavailable => .error ()
  | .observed none => .ok none
  | .observed (some (⟨d, hp, hn, he, hi, _⟩, logs)) =>
    if h : d.parent = some ⟨some parent.epoch, parent.runId⟩ then
      .ok (some (⟨d, hp, hn, he, hi, h⟩, logs))
    else .error ()

end RestartAcceptance

/-- Check the service result before delivery. A reporting failure after a
service exception leaves the response unavailable. -/
public def handle (service : Service) (report : IO.Error → IO Unit) (c : Command) :
    IO (Result c) := do
  match ← ((operation c).invoke service).toBaseIO with
  | .ok reply => return checkReply (detailCapabilities service) c reply
  | .error cause =>
    discard (report cause).toBaseIO
    return .unavailable

end Hydra.Protocol.JobsetGateway
