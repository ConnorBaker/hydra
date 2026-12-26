module

public import HydraJobsetApi.AttemptLogs
public import HydraJobsetApi.Protocol.JobsetGateway.Core
public import HydraJobsetApi.Service
public import Std.Http
import HydraFoundation.Config
import HydraFoundation.Config.Derive

/-! The local JSON API used by the Perl web application. -/

public section

namespace Hydra.Web.Http

open Lean Std.Async Std.Http
open Hydra.Protocol.JobsetGateway (Result handle)

/-- Both gateway executables serve this HTTP interface. Keep the cause on stderr. -/
def reportFailure (cause : IO.Error) : IO Unit :=
  IO.eprintln s!"Hydra jobset gateway: {cause}"

/-- Call the service once with the decoded command and check its reply before
serialization. Unavailability leaves a trigger's effect uncertain. The caller
is responsible for authorization before submitting a command. -/
def reportCommandFailure (command : Jobset.Command) (cause : IO.Error) : IO Unit :=
  IO.eprintln s!"Hydra jobset gateway [{Hydra.Protocol.JobsetGateway.describeCommand command}]: {cause}"

def dispatch (service : Jobset.Service) (command : Jobset.Command) : IO (Result command) :=
  handle service (reportCommandFailure command) command

def maxRequestBytes : Nat := 4096

def jsonResponse (status : Status) (payload : Json) (allow : Option String := none) :
    ContextAsync (Response Body.Full) := do
  let response := Response.new.status status
    |>.header (Header.Name.ofString! "content-type") (Header.Value.ofString! "application/json")
    |>.header (Header.Name.ofString! "cache-control") (Header.Value.ofString! "no-store")
  let response := match allow with
    | none => response
    | some method => response.header (Header.Name.ofString! "allow") (Header.Value.ofString! method)
  return response.body (← Body.Full.ofString payload.compress)

private def errorJson (message : String) (code : Option String := none) : Json :=
  let fields := [("error", toJson message)]
  let fields := code.elim fields fun value => ("code", toJson value) :: fields
  Json.mkObj fields

private def errorResponse (status : Status) (message : String) (allow : Option String := none)
    (code : Option String := none) : ContextAsync (Response Body.Full) :=
  jsonResponse status (errorJson message code) allow

private abbrev failedPair : Status × Json := (.internalServerError, errorJson "gateway request failed")
private abbrev unknownJobsetPair : Status × Json := (.notFound, errorJson "unknown jobset" (some "unknown_jobset"))
private def unknownJobset := jsonResponse unknownJobsetPair.1 unknownJobsetPair.2
private def unsupportedMediaType := errorResponse .unsupportedMediaType "expected an application/json body"

def unavailable : ContextAsync (Response Body.Full) :=
  errorResponse .internalServerError "gateway request failed"

def hasJsonBody (request : Request Body.Stream) : Bool :=
  match request.line.headers.get? (Header.Name.ofString! "content-type") with
  | none => false
  | some value =>
    let mediaType := (value.value.splitOn ";").headD ""
    mediaType.trimAscii.eqIgnoreAsciiCase "application/json".toSlice

private def runResponse (action : ExceptT (Response Body.Full) ContextAsync (Response Body.Full)) :
    ContextAsync (Response Body.Full) := do
  match ← action.run with
  | .ok response | .error response => pure response

private def restart (service : Jobset.Service) (project name : String) (identity : Option String)
    (payload : Json) : ContextAsync (Response Body.Full) := runResponse do
  let some token := identity
    | throw (← errorResponse .badRequest "a restart requires triggerId" (code := some "trigger_id_required"))
  let .ok parent := fromJson? (α := Jobset.Restart) payload
    | throw (← errorResponse .badRequest "expected a parent epoch and runId" (code := some "invalid_run"))
  unless parent.valid do
    throw (← errorResponse .badRequest "invalid restart parent" (code := some "invalid_run"))
  let .observed answer ← dispatch service (.restart project name token parent)
    | throw (← unavailable)
  match answer with
  | .unknown => unknownJobset
  | .disabled => errorResponse .conflict "jobset is disabled" (code := some "jobset_disabled")
  | .conflict =>
    errorResponse .conflict "restart conflicts with the retained request or available placements"
      (code := some "trigger_conflict")
  | .exhausted =>
    errorResponse .serviceUnavailable "run identity allocation is exhausted" (code := some "run_identity_exhausted")
  | .registered runId epoch replayed =>
    jsonResponse .accepted (Json.mkObj [("accepted", toJson true), ("runId", toJson runId),
      ("epoch", toJson epoch), ("durable", toJson true), ("replayed", toJson replayed)])

private structure ForceField where
  force : Bool
  deriving FromJson

private def decodeBody (bytes : ByteArray) :
    Except Json (Bool × Option String × Json × Std.TreeMap.Raw String Json compare) := do
  let some body := String.fromUTF8? bytes
    | throw (errorJson "expected UTF-8 JSON")
  let .ok payload := Json.parse body
    | throw (errorJson "expected valid JSON")
  let .ok fields := payload.getObj?
    | throw (errorJson "expected a JSON object with a Boolean force field")
  let .ok bodyFields := fromJson? (α := ForceField) payload
    | throw (errorJson "expected a JSON object with a Boolean force field")
  let identity : Except Unit (Option String) := match fields.get? "triggerId" with
    | none | some .null => .ok none
    | some (.str id) => if id.trimAscii.isEmpty then .error () else .ok (some id)
    | some _ => .error ()
  let .ok identity := identity
    | throw (errorJson "expected a nonblank triggerId string" (some "invalid_trigger_id"))
  return (bodyFields.force, identity, payload, fields)

namespace Trigger

/-- Decode the complete JSON body on the ordinary trigger route.
The restart route has a separate parent check. -/
def decode (bytes : ByteArray) : Except Json (Bool × Option String) := do
  let (force, identity, _, fields) ← decodeBody bytes
  if fields.contains "epoch" || fields.contains "runId" then
    throw (errorJson "use the restart route for a parent run" (some "invalid_run"))
  return (force, identity)

/-- HTTP status and JSON payload for the returned trigger result. -/
def reply : Jobset.TriggerResult → Status × Json
  | .unknown => unknownJobsetPair
  | .disabled => (.conflict, errorJson "jobset is disabled" (some "jobset_disabled"))
  | .identityRequired =>
    (.badRequest, errorJson "a triggerId is required for durable registration" (some "trigger_id_required"))
  | .triggerConflict =>
    (.conflict, errorJson "triggerId already identifies a different request" (some "trigger_conflict"))
  | .exhausted =>
    (.serviceUnavailable, errorJson "run identity allocation is exhausted" (some "run_identity_exhausted"))
  | .accepted runId reused =>
    (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson runId),
      ("reused", toJson reused)])
  | .registered runId replayed epoch =>
    let fields := [("accepted", toJson true), ("runId", toJson runId),
      ("durable", toJson true), ("replayed", toJson replayed)]
    let fields := fields ++ epoch.toList.map fun e => ("epoch", toJson e)
    (.accepted, Json.mkObj fields)

/-- Decode a read-only trigger lookup request body. Requires a nonblank
`triggerId`, accepts optional Boolean `force`, and rejects unknown fields
(including `epoch` and `runId`). -/
def decodeLookup (bytes : ByteArray) : Except Json (String × Option Bool) := do
  let some body := String.fromUTF8? bytes
    | throw (errorJson "expected UTF-8 JSON")
  let .ok payload := Json.parse body
    | throw (errorJson "expected valid JSON")
  let .ok fields := payload.getObj?
    | throw (errorJson "expected a JSON object with a nonblank triggerId string")
  if fields.contains "epoch" || fields.contains "runId" then
    throw (errorJson "unexpected run handle field in trigger lookup" (some "invalid_trigger_id"))
  for (key, _) in fields.toList do
    unless key == "triggerId" || key == "force" do
      throw (errorJson s!"unexpected field '{key}' in trigger lookup" (some "invalid_trigger_lookup"))
  let triggerId ← match fields.get? "triggerId" with
    | some (.str id) =>
      if id.trimAscii.isEmpty then
        throw (errorJson "expected a nonblank triggerId string" (some "invalid_trigger_id"))
      else pure id
    | _ => throw (errorJson "expected a nonblank triggerId string" (some "invalid_trigger_id"))
  let force ← match fields.get? "force" with
    | none => pure none
    | some (.bool b) => pure (some b)
    | some _ =>
      throw (errorJson "expected a Boolean force field in trigger lookup" (some "invalid_force"))
  return (triggerId, force)

/-- Serve a read-only lookup for a previously registered durable trigger identity.
Never creates a run and never falls back to `.latest`. -/
def lookup (service : Jobset.Service) (project name : String) (bytes : ByteArray) :
    IO (Status × Json) := do
  match decodeLookup bytes with
  | .error problem => return (.badRequest, problem)
  | .ok (triggerId, force) =>
    let .observed answer ← dispatch service (.lookupTrigger project name triggerId force)
      | return failedPair
    match answer with
    | none => return (.notFound, errorJson "unknown trigger" (some "unknown_trigger"))
    | some result =>
      let (replyStatus, payload) := reply result
      let status := match result with
        | .registered .. => .ok
        | _ => replyStatus
      return (status, payload)

/-- The POST continuation for read-only trigger lookup once the request body arrives. -/
def respondLookup (service : Jobset.Service) (project name : String) (body : ByteArray) :
    ContextAsync (Response Body.Full) := do
  let (status, payload) ← EAsync.lift (lookup service project name body)
  jsonResponse status payload

/-- Serve one complete JSON body after selecting POST /trigger and its jobset.
The outer HTTP handler still has to send the response. -/
def submit (service : Jobset.Service) (project name : String) (bytes : ByteArray) :
    IO (Status × Json) := do
  match decode bytes with
  | .error problem => return (.badRequest, problem)
  | .ok (force, identity) =>
    let .observed answer ← dispatch service (.trigger project name force identity)
      | return failedPair
    return reply answer

/-- The ordinary POST continuation once the complete request body arrives. -/
def respond (service : Jobset.Service) (project name : String) (body : ByteArray) :
    ContextAsync (Response Body.Full) := do
  let (status, payload) ← EAsync.lift (submit service project name body)
  jsonResponse status payload

end Trigger

private def trigger (service : Jobset.Service) (project name : String) (linked : Bool)
    (request : Request Body.Stream) : ContextAsync (Response Body.Full) := do
  unless hasJsonBody request do
    return ← unsupportedMediaType
  let body ← request.body.readAll (α := ByteArray)
  if linked then
    match decodeBody body with
    | .error problem => return ← jsonResponse .badRequest problem
    | .ok (_, identity, payload, _) => return ← restart service project name identity payload
  Trigger.respond service project name body

private def decimal? (segment : String) : Option Nat := do
  let value ← segment.toNat?
  guard (toString value == segment)
  return value

private def pageLimit? (width : String) : Option Nat := do
  let limit ← if width == "default" then some Jobset.maxHistoryPageSize else decimal? width
  guard (0 < limit && limit ≤ Jobset.maxHistoryPageSize)
  return limit

private def pageReply [ToJson α] : Option (Option α) → ContextAsync (Response Body.Full)
  | none => unknownJobset
  | some none => errorResponse .notFound "history cursor expired" (code := some "expired_history")
  | some (some page) => jsonResponse .ok (toJson page)

private def historyPage (service : Jobset.Service) (p n width : String)
    (resume : Option (String × String × Option String)) (encodedJob : Option String := none) :
    ContextAsync (Response Body.Full) := runResponse do
  let failInvalid {α : Type} : ExceptT (Response Body.Full) ContextAsync α := do
    throw (← errorResponse .badRequest "invalid history page request" (code := some "invalid_page"))
  let some limit := pageLimit? width | failInvalid
  let cursor ← match resume with
    | none => pure none
    | some (position, bound, epoch) =>
      let some after := decimal? position | failInvalid
      let some id := decimal? bound | failInvalid
      unless 0 < after && after < id && !epoch.any (·.trimAscii.isEmpty) do failInvalid
      pure (some (⟨after, ⟨epoch, id⟩⟩ : Jobset.HistoryCursor))
  if let some encoded := encodedJob then
    let invalidJob := errorResponse .badRequest "expected a nonempty array of nonempty job segments"
      (code := some "invalid_job")
    let .ok job := Hydra.Config.parseJson (α := List String) encoded | throw (← invalidJob)
    unless Jobset.validJob job do throw (← invalidJob)
    let .observed answer ← dispatch service (.jobPage p n job cursor limit) | throw (← unavailable)
    return ← pageReply (match answer.val with | .unknown => none | .expired => some none | .page page => some (some page))
  let .observed answer ← dispatch service (.historyPage p n cursor limit) | throw (← unavailable)
  pageReply (match answer.val with | .unknown => none | .expired => some none | .page page => some (some page))

def withLogFlag (enabled : Bool) (detail : Json) : Json :=
  if enabled then detail.setObjVal! "logsEnabled" true else detail

/-- Status and body for the checked detail, including mounted capabilities. -/
def detailReply {project name : String} : Result (.read project name) → Status × Json
  | .unavailable => failedPair
  | .observed none => unknownJobsetPair
  | .observed (some (jobset, caps)) =>
    let detail := withLogFlag caps.logsEnabled (toJson jobset.val)
    let detail := if caps.restartEnabled then detail.setObjVal! "restartEnabled" (toJson true) else detail
    (.ok, Json.mkObj [("jobset", detail)])

/-- Serve GET for one historical run after path selection. The caller
still has to serialize and deliver the response. -/
def Historical.read (service : Jobset.Service) (project name epoch id : String) :
    IO (Status × Json) := do
  let some runId := id.toNat?
    | return (.badRequest, errorJson "expected a decimal run ID" (some "invalid_run"))
  if epoch.trimAscii.isEmpty || toString runId != id then
    return (.badRequest, errorJson "expected a nonblank epoch and canonical run ID" (some "invalid_run"))
  let .observed answer ← dispatch service (.run project name epoch runId)
    | return failedPair
  match answer with
  | some detail => return (.ok, withLogFlag detail.2 (toJson detail.1.val))
  | none => return (.notFound, errorJson "unknown run" (some "unknown_run"))

-- An extra field could silently turn a request for a step into a request
-- for the enclosing build. Accept exactly the fields of the path token.
private def token? {α : Type} [FromJson α] [ToJson α] (segment : String) : Option α := do
  let json ← (Json.parse segment).toOption
  let value ← (fromJson? (α := α) json).toOption
  guard (toJson value == json)
  return value

/-- Parse a canonical invocation number and one complete selection token. -/
def Historical.inputKey? (project name epoch id encoded : String) : Option Jobset.InputKey := do
  let runId ← decimal? id
  let selection ← token? (α := Jobset.Selection) encoded
  guard (!epoch.trimAscii.isEmpty && Jobset.validJob selection.name &&
    Jobset.validOutput selection.output)
  return ⟨project, name, epoch, runId, selection⟩

/-- Observe declared direct inputs through one checked historical run read.
An unavailable observation has a null payload, distinct from empty arrays. -/
def Historical.inputs (service : Jobset.Service) (project name epoch id encoded : String) :
    IO (Status × Json) := do
  let some key := inputKey? project name epoch id encoded
    | return (.badRequest, errorJson "invalid input request" (some "invalid_inputs"))
  let .observed answer ← dispatch service (.run key.project key.name key.epoch key.id)
    | return failedPair
  let some (detail, _) := answer
    | return (.notFound, errorJson "unknown run" (some "unknown_run"))
  match detail.val.inputs key with
  | .missing => return (.notFound, errorJson "unknown build" (some "unknown_build"))
  | .unavailable => return (.ok, Json.mkObj [("inputs", .null)])
  | .observed inputs => return (.ok, Json.mkObj [("inputs", toJson inputs)])

/-- Use the historical build key and retain the entire optional activity.
A malformed step cannot select the enclosing build. -/
def Historical.logKey? (project name epoch id encoded : String) (activity : Option String) :
    Option Jobset.LogKey := do
  let key ← inputKey? project name epoch id encoded
  let step ← match activity with
    | none => pure none
    | some segment => do
      let item ← token? (α := Jobset.LogStep) segment
      guard (!item.subject.isEmpty)
      pure (some item)
  return ⟨key.project, key.name, key.epoch, key.id, key.selection, step⟩

/-- Only a checked derivation log can produce a successful v1 response. -/
def logReply {key : Jobset.LogKey} : Result (.log key) → Status × Json
  | .unavailable => failedPair
  | .observed none => (.notFound, errorJson "unknown log" (some "unknown_log"))
  | .observed (some log) => (.ok, toJson log.val)

private def logRequest (service : Jobset.Service) (project name epoch id encoded : String)
    (activity : Option String) : ContextAsync (Response Body.Full) :=
  match Historical.logKey? project name epoch id encoded activity with
  | none => errorResponse .badRequest "invalid log request" (code := some "invalid_log")
  | some key => do
    let answer ← EAsync.lift (dispatch service (.log key))
    let (status, payload) := logReply answer
    jsonResponse status payload

private def catalog (service : Jobset.Service) (width : String) (resume : Option (String × String)) :
    ContextAsync (Response Body.Full) := runResponse do
  let failInvalid {α : Type} : ExceptT (Response Body.Full) ContextAsync α := do
    throw (← errorResponse .badRequest "invalid catalog request" (code := some "invalid_catalog"))
  let some limit := pageLimit? width | failInvalid
  let before ← match resume with
    | none => pure none
    | some (position, scope) =>
      let some id := decimal? position | failInvalid
      pure (some (⟨scope, id⟩ : Jobset.CatalogCursor))
  let query : Jobset.CatalogQuery := ⟨before, limit⟩
  unless query.valid do failInvalid
  let .observed answer ← dispatch service (.catalog query) | throw (← unavailable)
  match answer.val with
  | .unsupported => errorResponse .notImplemented "catalog unavailable here" (code := some "unsupported_catalog")
  | .expired => errorResponse .notFound "catalog cursor expired" (code := some "expired_catalog")
  | .page page => jsonResponse .ok (toJson page)

namespace Attempt

open Jobset.AttemptLogs

/-- Require the complete recorded step and all three identity fields. -/
def decode (bytes : ByteArray) : Option Jobset.LogBinding := do
  let value ← (Json.parse (← String.fromUTF8? bytes)).toOption
  let binding ← (parseBinding value).toOption
  guard (validBinding binding)
  return binding

def reply : Observation → Status × Json
  | .unsupported => (.notImplemented, errorJson "attempt logs unavailable here" (some "unsupported_attempt_logs"))
  | .missing => (.notFound, errorJson "unknown attempt log" (some "unknown_attempt_log"))
  | .unavailable => failedPair
  | .found log => (.ok, toJson log)

/-- The continuation for a complete JSON request. No derivation lookup
can satisfy a missing or crossed attempt. -/
def submit (reader : Option Reader) (bytes : ByteArray) : IO (Status × Json) := do
  let some binding := decode bytes
    | return (.badRequest, errorJson "invalid attempt binding" (some "invalid_attempt_binding"))
  return reply (← observe reader binding)

def respond (reader : Option Reader) (bytes : ByteArray) : ContextAsync (Response Body.Full) := do
  let (status, payload) ← EAsync.lift (submit reader bytes)
  jsonResponse status payload

def request (reader : Option Reader) (req : Request Body.Stream) : ContextAsync (Response Body.Full) := do
  unless hasJsonBody req do
    return ← unsupportedMediaType
  respond reader (← req.body.readAll (α := ByteArray))

/-- Read the retained command result independently of any stream bytes. -/
def resultRequest (reader : Option Reader) (req : Request Body.Stream) :
    ContextAsync (Response Body.Full) := do
  unless hasJsonBody req do
    return ← unsupportedMediaType
  let some binding := decode (← req.body.readAll (α := ByteArray))
    | return ← errorResponse .badRequest "invalid attempt binding" (code := some "invalid_attempt_binding")
  let some lookup := reader.bind (·.result?)
    | return ← errorResponse .notImplemented "attempt results unavailable here"
        (code := some "unsupported_attempt_result")
  let fetch : IO (Except IO.Error (Option CommandResult)) := (readResult lookup binding).toBaseIO
  let .ok result ← EAsync.lift fetch | return ← unavailable
  let some found := result
    | return ← errorResponse .notFound "unknown attempt result" (code := some "unknown_attempt_result")
  jsonResponse .ok found.json

/-- Use precisely the historical run and explicit step from the path. -/
def stepKey? (project name epoch id selection step : String) : Option Discovery.StepKey := do
  let key ← Historical.logKey? project name epoch id selection (some step)
  if h : key.step.any (fun item => !item.subject.trimAscii.isEmpty) then some ⟨key, h⟩ else none

def bindingsReply {key : Discovery.StepKey} : Discovery.Result key → Status × Json
  | .unsupported => reply .unsupported
  | .unavailable => reply .unavailable
  | .found rows => (.ok, Json.mkObj [("attemptBindings", Json.mkObj [
    ("key", toJson key.val), ("bindings", .arr (rows.val.map bindingJson))])])

def respondBindings (reader : Option Reader) (key : Discovery.StepKey) : ContextAsync (Response Body.Full) := do
  let (status, payload) := bindingsReply (← EAsync.lift (Discovery.observe reader key))
  jsonResponse status payload

def bindingsRequest (reader : Option Reader) (project name epoch id selection step : String) :
    ContextAsync (Response Body.Full) :=
  match stepKey? project name epoch id selection step with
  | none => errorResponse .badRequest "invalid attempt step" (code := some "invalid_attempt_step")
  | some key => respondBindings reader key

end Attempt

/-- The HTTP adapter owns the probe deadline and shares unfinished
registration probes across requests. No completed result is cached. -/
structure Routes where
  private mk ::
  private lanes : Array (String × String × IO Jobset.Service × IO (Task Bool))
  private budgetMs : Nat

/-- Keep at most one outstanding readiness read per configured jobset.
A successful probe sees one registration summary at its exact scope. -/
def Routes.create (members : Array (String × String × IO Jobset.Service)) (budgetMs : Nat) : IO Routes := do
  unless budgetMs > 0 && !members.isEmpty do throw (IO.userError "expected routes and a positive readiness budget")
  let lanes ← members.mapM fun (p, n, acquire) => do
    let pending ← Std.Mutex.new (none : Option (Task Bool))
    let probe : IO (Task Bool) := pending.atomically do
      if let some task ← get then
        unless ← IO.hasFinished task do return task
      let task ← BaseIO.asTask (prio := .dedicated) do
        let ok ← OptionT.run do
          let service ← OptionT.mk (Except.toOption <$> acquire.toBaseIO)
          let #[row] ← OptionT.mk (Except.toOption <$> service.list.toBaseIO) | failure
          guard (row.project == p && row.name == n)
        return ok.isSome
      set (some task)
      return task
    return (p, n, acquire, probe)
  return ⟨lanes, budgetMs⟩

private def readiness (ready : Bool) : ContextAsync (Response Body.Full) :=
  jsonResponse (if ready then .ok else .serviceUnavailable) (Json.mkObj [("ready", toJson ready)])

private def probeAny (probes : Array (IO (Task Bool))) (budgetMs : Nat) :
    ContextAsync (Response Body.Full) := do
  let deadline := (← IO.monoMsNow) + budgetMs
  let tasks ← (probes.mapM id : IO (Array (Task Bool)))
  repeat
    let mut pending := false
    for task in tasks do
      if ← IO.hasFinished task then
        if task.get then return ← readiness true
      else pending := true
    let remaining := deadline - (← IO.monoMsNow)
    if !pending || remaining == 0 then return ← readiness false
    Std.Async.sleep (.ofNat (min 10 remaining))
  readiness false

private def dispatchField (service : Jobset.Service) (c : Jobset.Command) (field : String)
    [ToJson (Hydra.Protocol.JobsetGateway.Reply c)] : ContextAsync (Response Body.Full) := do
  let .observed value ← dispatch service c | unavailable
  jsonResponse .ok (Json.mkObj [(field, toJson value)])

private def decodeJsonField {α : Type} [FromJson α] (req : Request Body.Stream) :
    ContextAsync (Except (Response Body.Full) α) := do
  unless hasJsonBody req do
    return .error (← unsupportedMediaType)
  let bytes ← req.body.readAll (α := ByteArray)
  let some text := String.fromUTF8? bytes
    | return .error (← errorResponse .badRequest "expected UTF-8 JSON" (code := some "invalid_request"))
  let .ok json := Json.parse text
    | return .error (← errorResponse .badRequest "expected valid JSON" (code := some "invalid_request"))
  match fromJson? (α := α) json with
  | .ok value => return .ok value
  | .error msg => return .error (← errorResponse .badRequest msg (code := some "invalid_request"))

private def withDecodedJson {α : Type} [FromJson α] (req : Request Body.Stream)
    (k : α → ContextAsync (Response Body.Full)) : ContextAsync (Response Body.Full) := do
  match ← decodeJsonField (α := α) req with
  | .error resp => pure resp
  | .ok value => k value

private def parityQueryPayload : Jobset.ParityResponse → Option (Status × Json)
  | .unsupported => none
  | .notFound => none
  | .projects items => some (.ok, Json.mkObj [("projects", toJson items)])
  | .project item => some (.ok, Json.mkObj [("projectInfo", toJson item)])
  | .jobsetConfig item => some (.ok, Json.mkObj [("jobsetConfig", toJson item)])
  | .runDiagnostics item => some (.ok, Json.mkObj [("diagnostics", toJson item)])
  | .runComparison item => some (.ok, Json.mkObj [("comparison", toJson item)])
  | .evaluatedJobs items => some (.ok, Json.mkObj [("evaluatedJobs", toJson items)])
  | .aggregateConstituents item => some (.ok, Json.mkObj [("constituents", toJson item)])
  | .jobAnalytics item => some (.ok, Json.mkObj [("analytics", toJson item)])
  | .stepProgress item => some (.ok, Json.mkObj [("stepProgress", toJson item)])
  | .stepComparison item => some (.ok, Json.mkObj [("stepComparison", toJson item)])
  | .globalQueue item => some (.ok, Json.mkObj [("globalQueue", toJson item)])
  | .dependencies item => some (.ok, Json.mkObj [("dependencies", toJson item)])
  | .reproduction item => some (.ok, Json.mkObj [("reproduction", toJson item)])
  | .products items => some (.ok, Json.mkObj [("products", toJson items)])
  | .channels items => some (.ok, Json.mkObj [("channels", toJson items)])
  | .cacheInfo item => some (.ok, Json.mkObj [("cacheInfo", toJson item)])
  | .narInfo item => some (.ok, Json.mkObj [("narInfo", toJson item)])
  | .adminStatus item => some (.ok, Json.mkObj [("admin", toJson item)])
  | .subscribers item => some (.ok, Json.mkObj [("subscribers", toJson item)])

private def parityQueryResponse (service : Jobset.Service) (query : Jobset.ParityQuery) :
    ContextAsync (Response Body.Full) := do
  let .observed answer ← EAsync.lift (dispatch service (.parityQuery query)) | unavailable
  match answer.val with
  | .unsupported => errorResponse .notImplemented "parity query unsupported" (code := some "unsupported_parity")
  | .notFound => errorResponse .notFound "not found" (code := some "not_found")
  | other =>
    match parityQueryPayload other with
    | some (status, payload) => jsonResponse status payload
    | none => unavailable

private def parityControlResponse (service : Jobset.Service) (control : Jobset.ParityControl) :
    ContextAsync (Response Body.Full) := do
  let .observed answer ← EAsync.lift (dispatch service (.parityControl control)) | unavailable
  match answer with
  | .unsupported => errorResponse .notImplemented "parity control unsupported" (code := some "unsupported_parity")
  | .notFound => errorResponse .notFound "not found" (code := some "not_found")
  | .invalid reason => errorResponse .badRequest reason (code := some "invalid_request")
  | .conflict reason => errorResponse .conflict reason (code := some "conflict")
  | .ok message affected =>
    jsonResponse .ok (Json.mkObj [("control", Json.mkObj [
      ("message", toJson message), ("affected", toJson affected)])])

private def parseJobSegments? (encoded : String) : Option (List String) := do
  let segs ← (Hydra.Config.parseJson (α := List String) encoded).toOption
  guard (Jobset.validJob segs)
  return segs

private def parseSelection? (encoded : String) : Option Jobset.Selection := do
  let sel ← token? (α := Jobset.Selection) encoded
  guard (Jobset.validJob sel.name && Jobset.validOutput sel.output)
  return sel

private def validNarHash (hash : String) : Bool :=
  Jobset.validNixStoreHash hash

private structure PauseField where
  paused : Bool
  deriving FromJson, Hydra.Config.StrictFromJson

private structure SubscriberRegisterBody where
  subscriberId : String
  owner : String
  occurrence : String
  deriving FromJson, Hydra.Config.StrictFromJson

private structure SubscriberWithdrawBody where
  subscriberId : String
  owner : String
  deriving FromJson, Hydra.Config.StrictFromJson

private structure SubscriberAckBody where
  subscriberId : String
  occurrence : String
  receipt : String
  deriving FromJson, Hydra.Config.StrictFromJson

private def withDecodedStrictJson {α : Type} [Hydra.Config.StrictFromJson α]
    (req : Request Body.Stream) (k : α → ContextAsync (Response Body.Full)) :
    ContextAsync (Response Body.Full) := do
  unless hasJsonBody req do
    return ← unsupportedMediaType
  let bytes ← req.body.readAll (α := ByteArray)
  let some text := String.fromUTF8? bytes
    | return ← errorResponse .badRequest "expected UTF-8 JSON" (code := some "invalid_request")
  match Hydra.Config.parseStrict (α := α) text with
  | .ok value => k value
  | .error errs =>
    errorResponse .badRequest (String.intercalate "; " errs.toList) (code := some "invalid_request")

private def withRunId (id epoch : String) (invalidMsg : String) (code : String)
    (k : Nat → ContextAsync (Response Body.Full)) : ContextAsync (Response Body.Full) :=
  match decimal? id with
  | none => errorResponse .badRequest invalidMsg (code := some code)
  | some runId =>
    if epoch.trimAscii.isEmpty then
      errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
    else k runId

private def withRunSelection (id epoch encodedSel invalidMsg : String)
    (k : Nat → Jobset.Selection → ContextAsync (Response Body.Full)) :
    ContextAsync (Response Body.Full) :=
  match decimal? id, parseSelection? encodedSel with
  | some runId, some sel =>
    if epoch.trimAscii.isEmpty then
      errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
    else k runId sel
  | _, _ => errorResponse .badRequest invalidMsg (code := some "invalid_request")

/-- Reversible path-segment prism mapping URL segment lists to typed captures. -/
private structure PathPrism (α : Type) where
  decode : List String → Option α
  encode : α → List String

namespace PathPrism

private def exact (segs : List String) : PathPrism Unit where
  decode xs := if xs == segs then some () else none
  encode _ := segs

private def seg1 (pre : List String) (post : List String := []) : PathPrism String where
  decode xs :=
    if xs.length == pre.length + 1 + post.length &&
        xs.take pre.length == pre && xs.drop (pre.length + 1) == post then
      xs[pre.length]?
    else none
  encode a := pre ++ [a] ++ post

end PathPrism

/-- Single declarative specification for an HTTP route: allowed methods,
portfolio jobset scoping, and handler dispatch. -/
private structure RouteSpec where
  allow : String
  allows : Method → Bool
  scopedJobset : Option (String × String) := none
  handle : Method → Jobset.Service → Request Body.Stream →
    Option Jobset.AttemptLogs.Reader → ContextAsync (Response Body.Full)

/-- Declarative table entry binding a reversible `PathPrism` to a `RouteSpec` builder. -/
private structure EndpointSpec where
  tryMatch : List String → Option RouteSpec

private def endpoint {α : Type} (prism : PathPrism α) (mk : α → RouteSpec) : EndpointSpec where
  tryMatch parts := (prism.decode parts).map mk

private def dispatchEndpoints (table : List EndpointSpec) (parts : List String) : Option RouteSpec :=
  table.findSome? (·.tryMatch parts)

private def getSpec (scopedJobset : Option (String × String) := none)
    (h : Jobset.Service → Request Body.Stream → Option Jobset.AttemptLogs.Reader →
      ContextAsync (Response Body.Full)) : RouteSpec :=
  ⟨"GET", fun m => match m with | .get => true | _ => false, scopedJobset, fun _ => h⟩

private def postSpec (scopedJobset : Option (String × String) := none)
    (h : Jobset.Service → Request Body.Stream → Option Jobset.AttemptLogs.Reader →
      ContextAsync (Response Body.Full)) : RouteSpec :=
  ⟨"POST", fun m => match m with | .post => true | _ => false, scopedJobset, fun _ => h⟩

private def postJsonSpec {α : Type} [FromJson α]
    (scopedJobset : Option (String × String) := none)
    (h : Jobset.Service → α → ContextAsync (Response Body.Full)) : RouteSpec :=
  postSpec scopedJobset (h := fun s req _ => withDecodedJson req (h s))

private def postStrictJsonSpec {α : Type} [Hydra.Config.StrictFromJson α]
    (scopedJobset : Option (String × String) := none)
    (h : Jobset.Service → α → ContextAsync (Response Body.Full)) : RouteSpec :=
  postSpec scopedJobset (h := fun s req _ => withDecodedStrictJson req (h s))

private def getPostSpec (scopedJobset : Option (String × String) := none)
    (get : Jobset.Service → Request Body.Stream → Option Jobset.AttemptLogs.Reader →
      ContextAsync (Response Body.Full))
    (post : Jobset.Service → Request Body.Stream → Option Jobset.AttemptLogs.Reader →
      ContextAsync (Response Body.Full)) : RouteSpec :=
  ⟨"GET, POST", fun m => match m with | .get | .post => true | _ => false, scopedJobset, fun m =>
    match m with | .get => get | _ => post⟩

private def methodNotAllowed (allow : String) : ContextAsync (Response Body.Full) :=
  let msg := if allow == "GET, POST" then "expected GET or POST" else s!"expected {allow}"
  errorResponse .methodNotAllowed msg (some allow)

private def v2Endpoints : List EndpointSpec := [
  endpoint (PathPrism.exact ["jobsets", "attempt-logs"]) fun _ =>
    getPostSpec
      (get := fun _ _ attempts => jsonResponse .ok (Json.mkObj [("enabled", toJson attempts.isSome)]))
      (post := fun _ req attempts => Attempt.request attempts req),
  ⟨fun
    | ["jobsets", p, n, "attempt-logs", epoch, id, selection, step] =>
      some <| getSpec (h := fun _ _ attempts => Attempt.bindingsRequest attempts p n epoch id selection step)
    | _ => none⟩,
  endpoint (PathPrism.exact ["jobsets", "attempt-result"]) fun _ =>
    postSpec (h := fun _ req attempts => Attempt.resultRequest attempts req)]
private def matchV2 (parts : List String) : Option RouteSpec := dispatchEndpoints v2Endpoints parts

private def matchHistoryPageCursor :
    List String → Option (String × Option (String × String × Option String))
  | [width, "first"] => some (width, none)
  | [width, after, bound] => some (width, some (after, bound, none))
  | [width, after, bound, epoch] => some (width, some (after, bound, some epoch))
  | _ => none

private def v1JobsetEndpoints (p n : String) : List EndpointSpec :=
  let scope := some (p, n)
  let selGet (tag : String) (suffix : List String) (invalidMsg : String)
      (mk : String → Nat → Jobset.Selection → Jobset.ParityQuery) : EndpointSpec :=
    ⟨fun xs => match xs with
      | t :: epoch :: id :: encodedSel :: rest =>
        if t == tag && rest == suffix then
          some <| getSpec scope (h := fun s _ _ =>
            withRunSelection id epoch encodedSel invalidMsg fun runId sel =>
              parityQueryResponse s (mk epoch runId sel))
        else none
      | _ => none⟩
  let selPost {α : Type} (decode : Request Body.Stream → (α → ContextAsync (Response Body.Full)) → ContextAsync (Response Body.Full))
      (tag : String) (suffix : List String) (invalidMsg : String)
      (mk : String → Nat → Jobset.Selection → α → Jobset.ParityControl) : EndpointSpec :=
    ⟨fun xs => match xs with
      | t :: epoch :: id :: encodedSel :: rest =>
        if t == tag && rest == suffix then
          some <| postSpec scope (h := fun s req _ =>
            withRunSelection id epoch encodedSel invalidMsg fun runId sel =>
              decode req fun body => parityControlResponse s (mk epoch runId sel body))
        else none
      | _ => none⟩
  [
    endpoint (PathPrism.exact []) fun _ =>
      getSpec scope (h := fun s _ _ => do
        let answer ← EAsync.lift (dispatch s (.read p n))
        let (status, payload) := detailReply answer
        jsonResponse status payload),
    ⟨fun
      | ["runs", epoch, id] =>
        some <| getSpec scope (h := fun s _ _ => do
          let (status, payload) ← EAsync.lift (Historical.read s p n epoch id)
          jsonResponse status payload)
      | _ => none⟩,
    endpoint (PathPrism.exact ["runs"]) fun _ =>
      getSpec scope (h := fun s _ _ => do
        let .observed answer ← dispatch s (.history p n) | unavailable
        match answer with
        | some history => jsonResponse .ok (toJson history.val)
        | none => unknownJobset),
    ⟨fun
      | "jobs" :: job :: "page" :: rest =>
        (matchHistoryPageCursor rest).map fun (width, cursor) =>
          getSpec scope (h := fun s _ _ => historyPage s p n width cursor (some job))
      | "runs" :: "page" :: rest =>
        (matchHistoryPageCursor rest).map fun (width, cursor) =>
          getSpec scope (h := fun s _ _ => historyPage s p n width cursor)
      | ["inputs", epoch, id, selection] =>
        some <| getSpec scope (h := fun s _ _ => do
          let (status, payload) ← EAsync.lift (Historical.inputs s p n epoch id selection)
          jsonResponse status payload)
      | ["logs", epoch, id, selection] =>
        some <| getSpec scope (h := fun s _ _ => logRequest s p n epoch id selection none)
      | ["logs", epoch, id, selection, step] =>
        some <| getSpec scope (h := fun s _ _ => logRequest s p n epoch id selection (some step))
      | ["runs", epoch, id, "diagnostics"] =>
        some <| getSpec scope (h := fun s _ _ =>
          withRunId id epoch "invalid run ID" "invalid_run" fun runId =>
            parityQueryResponse s (.runDiagnostics p n epoch runId))
      | ["jobs", job, "constituents"] =>
        some <| getSpec scope (h := fun s _ _ =>
          match parseJobSegments? job with
          | some segs => parityQueryResponse s (.aggregateConstituents p n segs)
          | none => errorResponse .badRequest "invalid job name" (code := some "invalid_job"))
      | ["jobs", job, "analytics"] =>
        some <| getSpec scope (h := fun s _ _ =>
          match parseJobSegments? job with
          | some segs => parityQueryResponse s (.jobAnalytics p n segs)
          | none => errorResponse .badRequest "invalid job name" (code := some "invalid_job"))
      | _ => none⟩,
    selGet "steps" [] "invalid step progress request" (.stepProgress p n),
    selGet "dependencies" [] "invalid dependencies request" (.dependencies p n),
    selGet "reproduction" [] "invalid reproduction request" (.reproduction p n),
    selGet "products" [] "invalid products request" (.products p n),
    selGet "builds" ["subscribers"] "invalid subscribers request" (.readSubscribers p n),
    selPost withDecodedJson "builds" ["control"] "invalid build control request"
      (fun epoch runId sel action => .buildControl p n epoch runId sel action),
    selPost withDecodedStrictJson "builds" ["subscribers", "register"] "invalid subscriber registration"
      (fun epoch runId sel (b : SubscriberRegisterBody) => .registerSubscriber p n epoch runId sel b.subscriberId b.owner b.occurrence),
    selPost withDecodedStrictJson "builds" ["subscribers", "withdraw"] "invalid subscriber withdrawal"
      (fun epoch runId sel (b : SubscriberWithdrawBody) => .withdrawSubscriberReason p n epoch runId sel b.subscriberId b.owner),
    selPost withDecodedStrictJson "builds" ["subscribers", "acknowledge"] "invalid subscriber acknowledgement"
      (fun epoch runId sel (b : SubscriberAckBody) => .acknowledgeSubscriberDelivery p n epoch runId sel b.subscriberId b.occurrence b.receipt),
    endpoint (PathPrism.exact ["trigger"]) fun _ =>
      postSpec scope (h := fun s req _ => trigger s p n false req),
    endpoint (PathPrism.exact ["trigger", "lookup"]) fun _ =>
      postSpec scope (h := fun s req _ => do
        unless hasJsonBody req do return ← unsupportedMediaType
        let body ← req.body.readAll (α := ByteArray)
        Trigger.respondLookup s p n body),
    endpoint (PathPrism.exact ["restart"]) fun _ =>
      postSpec scope (h := fun s req _ => trigger s p n true req),
    endpoint (PathPrism.exact ["config"]) fun _ =>
      getPostSpec scope
        (get := fun s _ _ => parityQueryResponse s (.jobsetConfig p n))
        (post := fun s req _ => withDecodedJson req fun (cfg : Jobset.JobsetConfig) =>
          if cfg.project == p && cfg.name == n then parityControlResponse s (.updateJobset cfg)
          else errorResponse .badRequest "jobset config identity mismatch" (code := some "invalid_request")),
    endpoint (PathPrism.exact ["clone"]) fun _ =>
      postJsonSpec scope fun s (r : Jobset.JobsetCloneRequest) =>
        if r.project == p && r.sourceName == n then parityControlResponse s (.cloneJobset r)
        else errorResponse .badRequest "clone source identity mismatch" (code := some "invalid_request"),
    endpoint (PathPrism.exact ["delete"]) fun _ =>
      postSpec scope (h := fun s _ _ => parityControlResponse s (.deleteJobset p n)),
    endpoint (PathPrism.exact ["evaluated-jobs"]) fun _ =>
      getSpec scope (h := fun s _ _ => parityQueryResponse s (.evaluatedJobs p n)),
    endpoint (PathPrism.exact ["channels"]) fun _ =>
      getSpec scope (h := fun s _ _ => parityQueryResponse s (.channels p (some n)))
  ]

private def matchV1Jobset (p n : String) (parts : List String) : Option RouteSpec :=
  dispatchEndpoints (v1JobsetEndpoints p n) parts

private def v1GlobalEndpoints : List EndpointSpec := [
  endpoint (PathPrism.exact ["ready"]) fun _ =>
    getSpec (h := fun s _ _ => do
      let .observed _ ← dispatch s .list | readiness false
      readiness true),
  endpoint (PathPrism.exact ["operations"]) fun _ => getSpec (h := fun s _ _ => dispatchField s .operations "operations"),
  endpoint (PathPrism.exact ["steps"]) fun _ => getSpec (h := fun s _ _ => dispatchField s .steps "steps"),
  endpoint (PathPrism.exact ["jobsets"]) fun _ => getSpec (h := fun s _ _ => dispatchField s .list "jobsets"),
  endpoint (PathPrism.exact ["projects"]) fun _ => getSpec (h := fun s _ _ => parityQueryResponse s .projects),
  endpoint (PathPrism.seg1 ["projects"]) fun p =>
    getPostSpec
      (get := fun s _ _ => parityQueryResponse s (.project p))
      (post := fun s req _ => withDecodedJson req fun (body : Jobset.ProjectUpsert) =>
        if body.name == p then parityControlResponse s (.upsertProject body)
        else errorResponse .badRequest "project name mismatch" (code := some "invalid_request")),
  endpoint (PathPrism.seg1 ["projects"] ["delete"]) fun p =>
    postSpec (h := fun s _ _ => parityControlResponse s (.deleteProject p)),
  endpoint (PathPrism.seg1 ["projects"] ["channels"]) fun p =>
    getSpec (h := fun s _ _ => parityQueryResponse s (.channels p none)),
  endpoint (PathPrism.exact ["queue"]) fun _ => getSpec (h := fun s _ _ => parityQueryResponse s .globalQueue),
  endpoint (PathPrism.exact ["cache", "nix-cache-info"]) fun _ => getSpec (h := fun s _ _ => parityQueryResponse s .cacheInfo),
  endpoint (PathPrism.seg1 ["cache", "narinfo"]) fun hash =>
    getSpec (h := fun s _ _ =>
      if validNarHash hash then parityQueryResponse s (.narInfo hash)
      else errorResponse .badRequest "invalid store hash" (code := some "invalid_request")),
  endpoint (PathPrism.exact ["admin"]) fun _ => getSpec (h := fun s _ _ => parityQueryResponse s .adminStatus),
  endpoint (PathPrism.seg1 ["admin", "accounts"]) fun u =>
    postJsonSpec (h := fun s (acc : Jobset.AdminAccount) =>
      if acc.username == u then parityControlResponse s (.upsertAccount acc)
      else errorResponse .badRequest "account username mismatch" (code := some "invalid_request")),
  endpoint (PathPrism.seg1 ["admin", "accounts"] ["delete"]) fun u =>
    postSpec (h := fun s _ _ => parityControlResponse s (.deleteAccount u)),
  endpoint (PathPrism.exact ["admin", "pause"]) fun _ =>
    postStrictJsonSpec (h := fun s (field : PauseField) =>
      parityControlResponse s (.setEvaluationsPaused field.paused)),
  endpoint (PathPrism.exact ["admin", "clear-queue"]) fun _ =>
    postSpec (h := fun s _ _ => parityControlResponse s .clearNonCurrentQueue),
  ⟨fun
    | ["catalog", "page", width, "first"] =>
      some <| getSpec (h := fun s _ _ => catalog s width none)
    | ["catalog", "page", width, before, scope] =>
      some <| getSpec (h := fun s _ _ => catalog s width (some (before, scope)))
    | ["compare", "runs", bp, bn, be, bi, tp, tn, te, ti] =>
      some <| getSpec (h := fun s _ _ =>
        match decimal? bi, decimal? ti with
        | some bId, some tId =>
          if be.trimAscii.isEmpty || te.trimAscii.isEmpty then
            errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
          else parityQueryResponse s (.compareRuns bp bn be bId tp tn te tId)
        | _, _ => errorResponse .badRequest "invalid run ID" (code := some "invalid_run"))
    | ["compare", "steps", bp, bn, be, bi, bs, tp, tn, te, ti, ts] =>
      some <| getSpec (h := fun s _ _ =>
        match decimal? bi, decimal? ti, parseSelection? bs, parseSelection? ts with
        | some bId, some tId, some bSel, some tSel =>
          if be.trimAscii.isEmpty || te.trimAscii.isEmpty then
            errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
          else parityQueryResponse s (.compareSteps bp bn be bId bSel tp tn te tId tSel)
        | _, _, _, _ => errorResponse .badRequest "invalid step comparison request" (code := some "invalid_request"))
    | _ => none⟩
]

private def matchV1Global (parts : List String) : Option RouteSpec :=
  dispatchEndpoints v1GlobalEndpoints parts

private def matchRoute (parts : Array String) : Option RouteSpec :=
  match parts.toList with
  | "api" :: "v2" :: rest => matchV2 rest
  | "api" :: "v1" :: "jobsets" :: p :: n :: tail => matchV1Jobset p n tail
  | "api" :: "v1" :: rest => matchV1Global rest
  | _ => none

private def route (service : Jobset.Service) (request : Request Body.Stream)
    (attempts : Option Jobset.AttemptLogs.Reader := none) :
    ContextAsync (Response Body.Full) := do
  let .originForm path _ := request.line.uri
    | errorResponse .badRequest "expected an origin-form request target"
  let some parts := path.segments.mapM URI.EncodedSegment.decode
    | errorResponse .badRequest "expected UTF-8 path segments"
  match matchRoute parts with
  | some spec =>
    if spec.allows request.line.method then
      spec.handle request.line.method service request attempts
    else
      methodNotAllowed spec.allow
  | none => errorResponse .notFound "unknown route"

private def routePortfolio (service : Jobset.Service) (routes : Routes) (request : Request Body.Stream) :
    ContextAsync (Response Body.Full) := do
  let .originForm path _ := request.line.uri | return ← route service request
  let some parts := path.segments.mapM URI.EncodedSegment.decode | return ← route service request
  let method := request.line.method
  if parts == #["api", "v1", "ready"] && method == .get then
    return ← probeAny (routes.lanes.map (·.2.2.2)) routes.budgetMs
  let (p, n, tail?) ← match parts with
    | #["api", "v1", "jobsets", p, n, "ready"] => pure (p, n, some "ready")
    | #["api", "v1", "jobsets", p, n, "operations"] => pure (p, n, some "operations")
    | _ =>
      let some spec := matchRoute parts | return ← route service request
      let some (p, n) := spec.scopedJobset | return ← route service request
      unless spec.allows method do return ← methodNotAllowed spec.allow
      pure (p, n, none)
  if tail?.isSome && method != .get then return ← methodNotAllowed "GET"
  let some (_, _, acquire, probe) := routes.lanes.find? (fun lane => lane.1 == p && lane.2.1 == n)
    | return ← unknownJobset
  if tail? == some "ready" then return ← probeAny #[probe] routes.budgetMs
  let .ok lane ← acquire.toBaseIO
    | return ← errorResponse .serviceUnavailable "jobset unavailable"
  if tail? == some "operations" then
    let .observed status ← dispatch lane .operations
      | return ← errorResponse .serviceUnavailable "jobset unavailable"
    return ← jsonResponse .ok (Json.mkObj [("operations", toJson status)])
  route lane request

-- Keep a blocked opener or aggregate read off the shared HTTP task pool.
private def isolated (action : ContextAsync α) : ContextAsync α := fun ctx => do
  let task ← (action ctx).asTask (prio := .dedicated)
  EAsync.ofTask task

private inductive Gateway where
  | mk (service : Jobset.Service)
  | portfolio (service : Jobset.Service) (routes : Routes)
  | withAttempts (service : Jobset.Service) (reader : Jobset.AttemptLogs.Reader)

private instance : Server.Handler Gateway where
  ResponseBody := Body.Full
  onRequest gateway request := do
    try
      match gateway with
      | .mk service => route service request
      | .portfolio service routes => isolated (routePortfolio service routes request)
      | .withAttempts service reader => route service request (some reader)
    catch error =>
      discard (reportFailure error).toBaseIO
      unavailable

-- Isolate single-jobset listeners on dedicated tasks just like portfolio routes,
-- without changing the definitional behavior of `Gateway.mk` / `Gateway.withAttempts`
-- used by the HTTP law theorems.
private structure Isolated where
  inner : Gateway

private instance : Server.Handler Isolated where
  ResponseBody := Body.Full
  onRequest wrapped request := isolated (Server.Handler.onRequest wrapped.inner request)

/-- Listen for the lifetime of the callback. The web application supplies operator
authorization before invoking jobset actions on this loopback endpoint. -/
def withServer (service : Jobset.Service) (port : UInt16) (use : Server → IO α)
    (attempts : Option Jobset.AttemptLogs.Reader := none) (routes : Option Routes := none) : IO α := do
  let address := Std.Net.IPv4Addr.ofParts 127 0 0 1
  let server ← match routes, attempts with
    | none, _ =>
      let gateway := attempts.elim (Gateway.mk service) (Gateway.withAttempts service)
      (Server.serve (.v4 ⟨address, port⟩) (Isolated.mk gateway)
        { maxBodySize := maxRequestBytes }).block
    | some r, none =>
      (Server.serve (.v4 ⟨address, port⟩) (Gateway.portfolio service r)
        { maxBodySize := maxRequestBytes }).block
    | some _, some _ => throw (IO.userError "a portfolio cannot share an attempt log reader")
  try
    IO.println s!"Hydra jobset gateway listening on 127.0.0.1:{port}"
    (← IO.getStdout).flush
    use server
  finally
    server.shutdown.block

/-- Serve until the server shuts down. -/
def serve (service : Jobset.Service) (port : UInt16) : IO Unit :=
  withServer service port fun server => server.waitShutdown.block

end Hydra.Web.Http
