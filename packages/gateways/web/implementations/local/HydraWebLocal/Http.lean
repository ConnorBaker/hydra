module

public import HydraJobsetApi.AttemptLogs
public import HydraJobsetApi.Protocol.JobsetGateway.Core
public import HydraJobsetApi.Service
public import Std.Http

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
    mediaType.trimAscii.toString.toLower == "application/json"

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
    let .ok job := Json.parse encoded >>= fromJson? (α := List String) | throw (← invalidJob)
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

private def jobsetMethod? : List String → Option Method
  | ["trigger"] | ["trigger", "lookup"] | ["restart"] => some .post
  | [] | ["runs"] | ["runs", _, _]
  | ["inputs", _, _, _] | ["logs", _, _, _] | ["logs", _, _, _, _]
  | ["jobs", _, "page", _, "first"] | ["jobs", _, "page", _, _, _] | ["jobs", _, "page", _, _, _, _]
  | ["runs", "page", _, "first"] | ["runs", "page", _, _, _] | ["runs", "page", _, _, _, _] => some .get
  | _ => none

private def expectedAllow? (parts : Array String) : Option String :=
  match parts.toList with
  | ["api", "v2", "jobsets", "attempt-logs"] => some "GET, POST"
  | ["api", "v2", "jobsets", _, _, "attempt-logs", _, _, _, _] => some "GET"
  | ["api", "v2", "jobsets", "attempt-result"] => some "POST"
  | ["api", "v1", "ready"]
  | ["api", "v1", "catalog", "page", _, "first"]
  | ["api", "v1", "catalog", "page", _, _, _]
  | ["api", "v1", "operations"] | ["api", "v1", "steps"]
  | ["api", "v1", "jobsets"] => some "GET"
  | ["api", "v1", "projects"]
  | ["api", "v1", "projects", _, "channels"]
  | ["api", "v1", "compare", "runs", _, _, _, _, _, _, _, _]
  | ["api", "v1", "compare", "steps", _, _, _, _, _, _, _, _, _, _]
  | ["api", "v1", "queue"]
  | ["api", "v1", "cache", "nix-cache-info"]
  | ["api", "v1", "cache", "narinfo", _]
  | ["api", "v1", "admin"] => some "GET"
  | ["api", "v1", "projects", _] => some "GET, POST"
  | ["api", "v1", "projects", _, "delete"]
  | ["api", "v1", "admin", "accounts", _]
  | ["api", "v1", "admin", "accounts", _, "delete"]
  | ["api", "v1", "admin", "pause"]
  | ["api", "v1", "admin", "clear-queue"] => some "POST"
  | "api" :: "v1" :: "jobsets" :: _ :: _ :: tail =>
    match jobsetMethod? tail with
    | some .get => some "GET"
    | some .post => some "POST"
    | some _ => some ""
    | none =>
      match tail with
      | ["config"] => some "GET, POST"
      | ["clone"] | ["delete"] | ["builds", _, _, _, "control"] => some "POST"
      | ["evaluated-jobs"] | ["channels"]
      | ["runs", _, _, "diagnostics"]
      | ["jobs", _, "constituents"] | ["jobs", _, "analytics"]
      | ["steps", _, _, _]
      | ["dependencies", _, _, _]
      | ["reproduction", _, _, _]
      | ["products", _, _, _] => some "GET"
      | _ => none
  | _ => none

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

private def parityQueryResponse (service : Jobset.Service) (query : Jobset.ParityQuery) :
    ContextAsync (Response Body.Full) := do
  let .observed answer ← EAsync.lift (dispatch service (.parityQuery query)) | unavailable
  match answer.val with
  | .unsupported => errorResponse .notImplemented "parity query unsupported" (code := some "unsupported_parity")
  | .notFound => errorResponse .notFound "not found" (code := some "not_found")
  | .projects items => jsonResponse .ok (Json.mkObj [("projects", toJson items)])
  | .project item => jsonResponse .ok (Json.mkObj [("projectInfo", toJson item)])
  | .jobsetConfig item => jsonResponse .ok (Json.mkObj [("jobsetConfig", toJson item)])
  | .runDiagnostics item => jsonResponse .ok (Json.mkObj [("diagnostics", toJson item)])
  | .runComparison item => jsonResponse .ok (Json.mkObj [("comparison", toJson item)])
  | .evaluatedJobs items => jsonResponse .ok (Json.mkObj [("evaluatedJobs", toJson items)])
  | .aggregateConstituents item => jsonResponse .ok (Json.mkObj [("constituents", toJson item)])
  | .jobAnalytics item => jsonResponse .ok (Json.mkObj [("analytics", toJson item)])
  | .stepProgress item => jsonResponse .ok (Json.mkObj [("stepProgress", toJson item)])
  | .stepComparison item => jsonResponse .ok (Json.mkObj [("stepComparison", toJson item)])
  | .globalQueue item => jsonResponse .ok (Json.mkObj [("globalQueue", toJson item)])
  | .dependencies item => jsonResponse .ok (Json.mkObj [("dependencies", toJson item)])
  | .reproduction item => jsonResponse .ok (Json.mkObj [("reproduction", toJson item)])
  | .products items => jsonResponse .ok (Json.mkObj [("products", toJson items)])
  | .channels items => jsonResponse .ok (Json.mkObj [("channels", toJson items)])
  | .cacheInfo item => jsonResponse .ok (Json.mkObj [("cacheInfo", toJson item)])
  | .narInfo item => jsonResponse .ok (Json.mkObj [("narInfo", toJson item)])
  | .adminStatus item => jsonResponse .ok (Json.mkObj [("admin", toJson item)])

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
  let json ← (Json.parse encoded).toOption
  let segs ← (fromJson? (α := List String) json).toOption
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
  deriving FromJson

private def isParityReadTail : List String → Bool
  | ["evaluated-jobs"] | ["channels"]
  | ["runs", _, _, "diagnostics"]
  | ["jobs", _, "constituents"] | ["jobs", _, "analytics"]
  | ["steps", _, _, _] | ["dependencies", _, _, _]
  | ["reproduction", _, _, _] | ["products", _, _, _] => true
  | _ => false

private def parityTailAllowed? : List String → Option (String × (Method → Bool))
  | ["config"] => some ("GET, POST", fun m => m == .get || m == .post)
  | ["clone"] | ["delete"] | ["builds", _, _, _, "control"] => some ("POST", fun m => m == .post)
  | tail => if isParityReadTail tail then some ("GET", fun m => m == .get) else none

private def route (service : Jobset.Service) (request : Request Body.Stream)
    (attempts : Option Jobset.AttemptLogs.Reader := none) :
    ContextAsync (Response Body.Full) := do
  let .originForm path _ := request.line.uri
    | errorResponse .badRequest "expected an origin-form request target"
  let some parts := path.segments.mapM URI.EncodedSegment.decode
    | errorResponse .badRequest "expected UTF-8 path segments"
  match parts, request.line.method with
  | #["api", "v2", "jobsets", "attempt-logs"], .get =>
    jsonResponse .ok (Json.mkObj [("enabled", toJson attempts.isSome)])
  | #["api", "v2", "jobsets", "attempt-logs"], .post => Attempt.request attempts request
  | #["api", "v2", "jobsets", p, n, "attempt-logs", epoch, id, selection, step], .get =>
    Attempt.bindingsRequest attempts p n epoch id selection step
  | #["api", "v2", "jobsets", "attempt-result"], .post => Attempt.resultRequest attempts request
  | #["api", "v1", "catalog", "page", width, "first"], .get =>
    catalog service width none
  | #["api", "v1", "catalog", "page", width, before, scope], .get =>
    catalog service width (some (before, scope))
  | #["api", "v1", "ready"], .get =>
    let .observed _ ← dispatch service .list | readiness false
    readiness true
  | #["api", "v1", "operations"], .get => dispatchField service .operations "operations"
  | #["api", "v1", "steps"], .get => dispatchField service .steps "steps"
  | #["api", "v1", "jobsets"], .get => dispatchField service .list "jobsets"
  | #["api", "v1", "jobsets", project, name], .get =>
    let answer ← EAsync.lift (dispatch service (.read project name))
    let (status, payload) := detailReply answer
    jsonResponse status payload
  | #["api", "v1", "jobsets", project, name, "runs"], .get =>
    let .observed answer ← dispatch service (.history project name) | unavailable
    match answer with
    | some history => jsonResponse .ok (toJson history.val)
    | none => unknownJobset
  | #["api", "v1", "jobsets", p, n, "jobs", job, "page", width, "first"], .get =>
    historyPage service p n width none (some job)
  | #["api", "v1", "jobsets", p, n, "jobs", job, "page", width, after, bound], .get =>
    historyPage service p n width (some (after, bound, none)) (some job)
  | #["api", "v1", "jobsets", p, n, "jobs", job, "page", width, after, bound, epoch], .get =>
    historyPage service p n width (some (after, bound, some epoch)) (some job)
  | #["api", "v1", "jobsets", p, n, "runs", "page", width, "first"], .get =>
    historyPage service p n width none
  | #["api", "v1", "jobsets", p, n, "runs", "page", width, after, bound], .get =>
    historyPage service p n width (some (after, bound, none))
  | #["api", "v1", "jobsets", p, n, "runs", "page", width, after, bound, epoch], .get =>
    historyPage service p n width (some (after, bound, some epoch))
  | #["api", "v1", "jobsets", project, name, "runs", epoch, id], .get =>
    -- The IO read has already finished when its JSON body is built.
    -- Lift directly without scheduling another task for that value.
    let (status, payload) ← EAsync.lift (Historical.read service project name epoch id)
    jsonResponse status payload
  | #["api", "v1", "jobsets", p, n, "inputs", epoch, id, selection], .get =>
    let (status, payload) ← EAsync.lift (Historical.inputs service p n epoch id selection)
    jsonResponse status payload
  | #["api", "v1", "jobsets", p, n, "logs", epoch, id, selection], .get =>
    logRequest service p n epoch id selection none
  | #["api", "v1", "jobsets", p, n, "logs", epoch, id, selection, step], .get =>
    logRequest service p n epoch id selection (some step)
  | #["api", "v1", "jobsets", project, name, "trigger"], .post =>
    trigger service project name false request
  | #["api", "v1", "jobsets", project, name, "trigger", "lookup"], .post =>
    unless hasJsonBody request do
      return ← unsupportedMediaType
    let body ← request.body.readAll (α := ByteArray)
    Trigger.respondLookup service project name body
  | #["api", "v1", "jobsets", project, name, "restart"], .post =>
    trigger service project name true request
  | #["api", "v1", "projects"], .get =>
    parityQueryResponse service .projects
  | #["api", "v1", "projects", p], .get =>
    parityQueryResponse service (.project p)
  | #["api", "v1", "projects", p], .post => do
    match ← decodeJsonField (α := Jobset.ProjectUpsert) request with
    | .error resp => pure resp
    | .ok body =>
      if body.name == p then
        parityControlResponse service (.upsertProject body)
      else
        errorResponse .badRequest "project name mismatch" (code := some "invalid_request")
  | #["api", "v1", "projects", p, "delete"], .post =>
    parityControlResponse service (.deleteProject p)
  | #["api", "v1", "projects", p, "channels"], .get =>
    parityQueryResponse service (.channels p none)
  | #["api", "v1", "jobsets", p, n, "config"], .get =>
    parityQueryResponse service (.jobsetConfig p n)
  | #["api", "v1", "jobsets", p, n, "config"], .post => do
    match ← decodeJsonField (α := Jobset.JobsetConfig) request with
    | .error resp => pure resp
    | .ok cfg =>
      if cfg.project == p && cfg.name == n then
        parityControlResponse service (.updateJobset cfg)
      else
        errorResponse .badRequest "jobset config identity mismatch" (code := some "invalid_request")
  | #["api", "v1", "jobsets", p, n, "clone"], .post => do
    match ← decodeJsonField (α := Jobset.JobsetCloneRequest) request with
    | .error resp => pure resp
    | .ok req =>
      if req.project == p && req.sourceName == n then
        parityControlResponse service (.cloneJobset req)
      else
        errorResponse .badRequest "clone source identity mismatch" (code := some "invalid_request")
  | #["api", "v1", "jobsets", p, n, "delete"], .post =>
    parityControlResponse service (.deleteJobset p n)
  | #["api", "v1", "jobsets", p, n, "runs", epoch, id, "diagnostics"], .get =>
    match decimal? id with
    | some runId =>
      if epoch.trimAscii.isEmpty then
        errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
      else
        parityQueryResponse service (.runDiagnostics p n epoch runId)
    | none => errorResponse .badRequest "invalid run ID" (code := some "invalid_run")
  | #["api", "v1", "compare", "runs", bp, bn, be, bi, tp, tn, te, ti], .get =>
    match decimal? bi, decimal? ti with
    | some bId, some tId =>
      if be.trimAscii.isEmpty || te.trimAscii.isEmpty then
        errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
      else
        parityQueryResponse service (.compareRuns bp bn be bId tp tn te tId)
    | _, _ => errorResponse .badRequest "invalid run ID" (code := some "invalid_run")
  | #["api", "v1", "jobsets", p, n, "evaluated-jobs"], .get =>
    parityQueryResponse service (.evaluatedJobs p n)
  | #["api", "v1", "jobsets", p, n, "jobs", job, "constituents"], .get =>
    match parseJobSegments? job with
    | some segs => parityQueryResponse service (.aggregateConstituents p n segs)
    | none => errorResponse .badRequest "invalid job name" (code := some "invalid_job")
  | #["api", "v1", "jobsets", p, n, "jobs", job, "analytics"], .get =>
    match parseJobSegments? job with
    | some segs => parityQueryResponse service (.jobAnalytics p n segs)
    | none => errorResponse .badRequest "invalid job name" (code := some "invalid_job")
  | #["api", "v1", "jobsets", p, n, "steps", epoch, id, encodedSel], .get =>
    match decimal? id, parseSelection? encodedSel with
    | some runId, some sel =>
      if epoch.trimAscii.isEmpty then
        errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
      else
        parityQueryResponse service (.stepProgress p n epoch runId sel)
    | _, _ => errorResponse .badRequest "invalid step progress request" (code := some "invalid_request")
  | #["api", "v1", "compare", "steps", bp, bn, be, bi, bs, tp, tn, te, ti, ts], .get =>
    match decimal? bi, decimal? ti, parseSelection? bs, parseSelection? ts with
    | some bId, some tId, some bSel, some tSel =>
      if be.trimAscii.isEmpty || te.trimAscii.isEmpty then
        errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
      else
        parityQueryResponse service (.compareSteps bp bn be bId bSel tp tn te tId tSel)
    | _, _, _, _ => errorResponse .badRequest "invalid step comparison request" (code := some "invalid_request")
  | #["api", "v1", "queue"], .get =>
    parityQueryResponse service .globalQueue
  | #["api", "v1", "jobsets", p, n, "dependencies", epoch, id, encodedSel], .get =>
    match decimal? id, parseSelection? encodedSel with
    | some runId, some sel =>
      if epoch.trimAscii.isEmpty then
        errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
      else
        parityQueryResponse service (.dependencies p n epoch runId sel)
    | _, _ => errorResponse .badRequest "invalid dependencies request" (code := some "invalid_request")
  | #["api", "v1", "jobsets", p, n, "reproduction", epoch, id, encodedSel], .get =>
    match decimal? id, parseSelection? encodedSel with
    | some runId, some sel =>
      if epoch.trimAscii.isEmpty then
        errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
      else
        parityQueryResponse service (.reproduction p n epoch runId sel)
    | _, _ => errorResponse .badRequest "invalid reproduction request" (code := some "invalid_request")
  | #["api", "v1", "jobsets", p, n, "builds", epoch, id, encodedSel, "control"], .post =>
    match decimal? id, parseSelection? encodedSel with
    | some runId, some sel =>
      if epoch.trimAscii.isEmpty then
        errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
      else do
        match ← decodeJsonField (α := Jobset.BuildControlAction) request with
        | .error resp => pure resp
        | .ok action =>
          parityControlResponse service (.buildControl p n epoch runId sel action)
    | _, _ => errorResponse .badRequest "invalid build control request" (code := some "invalid_request")
  | #["api", "v1", "jobsets", p, n, "products", epoch, id, encodedSel], .get =>
    match decimal? id, parseSelection? encodedSel with
    | some runId, some sel =>
      if epoch.trimAscii.isEmpty then
        errorResponse .badRequest "invalid epoch" (code := some "invalid_run")
      else
        parityQueryResponse service (.products p n epoch runId sel)
    | _, _ => errorResponse .badRequest "invalid products request" (code := some "invalid_request")
  | #["api", "v1", "jobsets", p, n, "channels"], .get =>
    parityQueryResponse service (.channels p (some n))
  | #["api", "v1", "cache", "nix-cache-info"], .get =>
    parityQueryResponse service .cacheInfo
  | #["api", "v1", "cache", "narinfo", hash], .get =>
    if validNarHash hash then
      parityQueryResponse service (.narInfo hash)
    else
      errorResponse .badRequest "invalid store hash" (code := some "invalid_request")
  | #["api", "v1", "admin"], .get =>
    parityQueryResponse service .adminStatus
  | #["api", "v1", "admin", "accounts", u], .post => do
    match ← decodeJsonField (α := Jobset.AdminAccount) request with
    | .error resp => pure resp
    | .ok acc =>
      if acc.username == u then
        parityControlResponse service (.upsertAccount acc)
      else
        errorResponse .badRequest "account username mismatch" (code := some "invalid_request")
  | #["api", "v1", "admin", "accounts", u, "delete"], .post =>
    parityControlResponse service (.deleteAccount u)
  | #["api", "v1", "admin", "pause"], .post => do
    match ← decodeJsonField (α := PauseField) request with
    | .error resp => pure resp
    | .ok field => parityControlResponse service (.setEvaluationsPaused field.paused)
  | #["api", "v1", "admin", "clear-queue"], .post =>
    parityControlResponse service .clearNonCurrentQueue
  | parts, _ =>
    match expectedAllow? parts with
    | some allow =>
      let msg := if allow == "GET, POST" then "expected GET or POST" else s!"expected {allow}"
      errorResponse .methodNotAllowed msg (some allow)
    | none => errorResponse .notFound "unknown route"

private def routePortfolio (service : Jobset.Service) (routes : Routes) (request : Request Body.Stream) :
    ContextAsync (Response Body.Full) := do
  let .originForm path _ := request.line.uri | return ← route service request
  let some parts := path.segments.mapM URI.EncodedSegment.decode | return ← route service request
  let method := request.line.method
  if parts == #["api", "v1", "ready"] && method == .get then
    return ← probeAny (routes.lanes.map (·.2.2.2)) routes.budgetMs
  let "api" :: "v1" :: "jobsets" :: p :: n :: tail := parts.toList | return ← route service request
  let extra := tail == ["ready"] || tail == ["operations"]
  if extra && method != .get then return ← errorResponse .methodNotAllowed "expected GET" (some "GET")
  let parityAllowed := parityTailAllowed? tail
  if let some (allow, ok) := parityAllowed then
    unless ok method do
      return ← errorResponse .methodNotAllowed s!"expected {allow}" (some allow)
  let scopedMethod := extra || parityAllowed.isSome || jobsetMethod? tail == some method
  unless scopedMethod do return ← route service request
  let some (_, _, acquire, probe) := routes.lanes.find? (fun lane => lane.1 == p && lane.2.1 == n)
    | return ← unknownJobset
  if tail == ["ready"] then return ← probeAny #[probe] routes.budgetMs
  let .ok lane ← acquire.toBaseIO
    | return ← errorResponse .serviceUnavailable "jobset unavailable"
  if tail == ["operations"] then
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
