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
  IO.eprintln s!"Hydra jobset gateway [{(Hydra.Protocol.JobsetGateway.operation command).describe false}]: {cause}"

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
    jsonResponse .accepted (toJson (Jobset.TriggerResult.registered runId replayed (some epoch)))

private structure ForceField where
  force : Bool
  deriving FromJson

private def objectBody (bytes : ByteArray) (expected : String) :
    Except Json (Json × Std.TreeMap.Raw String Json compare) := do
  let some body := String.fromUTF8? bytes | throw (errorJson "expected UTF-8 JSON")
  let .ok payload := Json.parse body | throw (errorJson "expected valid JSON")
  let .ok fields := payload.getObj? | throw (errorJson expected)
  return (payload, fields)

private def decodeBody (bytes : ByteArray) :
    Except Json (Bool × Option String × Json × Std.TreeMap.Raw String Json compare) := do
  let (payload, fields) ← objectBody bytes "expected a JSON object with a Boolean force field"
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
  | answer@(.accepted ..) | answer@(.registered ..) => (.accepted, toJson answer)

/-- Decode a read-only trigger lookup request body. Requires a nonblank
`triggerId`, accepts optional Boolean `force`, and rejects unknown fields
(including `epoch` and `runId`). -/
def decodeLookup (bytes : ByteArray) : Except Json (String × Option Bool) := do
  let (_, fields) ← objectBody bytes "expected a JSON object with a nonblank triggerId string"
  if fields.contains "epoch" || fields.contains "runId" then
    throw (errorJson "unexpected run handle field in trigger lookup" (some "invalid_trigger_id"))
  for (key, _) in fields.toList do
    unless key == "triggerId" || key == "force" do
      throw (errorJson s!"unexpected field '{key}' in trigger lookup" (some "invalid_trigger_lookup"))
  let invalid := errorJson "expected a nonblank triggerId string" (some "invalid_trigger_id")
  let some (.str triggerId) := fields.get? "triggerId" | throw invalid
  if triggerId.trimAscii.isEmpty then throw invalid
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

end Trigger

private def respond (action : IO (Status × Json)) : ContextAsync (Response Body.Full) := do
  let (status, payload) ← EAsync.lift action
  jsonResponse status payload

private def withBytes (req : Request Body.Stream) (k : ByteArray → ContextAsync (Response Body.Full)) :
    ContextAsync (Response Body.Full) := do
  unless hasJsonBody req do return ← unsupportedMediaType
  k (← req.body.readAll (α := ByteArray))

private def decimal? (segment : String) : Option Nat := do
  let value ← segment.toNat?
  guard (toString value == segment)
  return value

private def pageLimit? (width : String) : Option Nat := do
  let limit ← if width == "default" then some Jobset.maxHistoryPageSize else decimal? width
  guard (0 < limit && limit ≤ Jobset.maxHistoryPageSize)
  return limit

private def pageReply [ToJson α] : Jobset.PageResult α → ContextAsync (Response Body.Full)
  | .unknown => unknownJobset
  | .expired => errorResponse .notFound "history cursor expired" (code := some "expired_history")
  | .page page => jsonResponse .ok (toJson page)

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
    return ← pageReply answer.val
  let .observed answer ← dispatch service (.historyPage p n cursor limit) | throw (← unavailable)
  pageReply answer.val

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
  private byScope : Std.HashMap (String × String) (IO Jobset.Service × IO (Task Bool))
  private probes : Array (IO (Task Bool))
  private budgetMs : Nat

/-- Keep at most one outstanding readiness read per configured jobset.
A successful probe sees one registration summary at its exact scope. -/
def Routes.create (members : Array (String × String × IO Jobset.Service)) (budgetMs : Nat) : IO Routes := do
  unless budgetMs > 0 && !members.isEmpty do throw (IO.userError "expected routes and a positive readiness budget")
  let mut byScope := ∅
  let mut probes := Array.emptyWithCapacity members.size
  for (p, n, acquire) in members do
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
    byScope := Std.HashMap.insertIfNew byScope (p, n) (acquire, probe)
    probes := probes.push probe
  return ⟨byScope, probes, budgetMs⟩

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
    [ToJson (Hydra.Protocol.JobsetGateway.operation c).Checked] : ContextAsync (Response Body.Full) := do
  let .observed value ← dispatch service c | unavailable
  jsonResponse .ok (Json.mkObj [(field, toJson value)])

private def decodeJsonWith (req : Request Body.Stream) {α : Type}
    (decode : String → Except String α) (k : α → ContextAsync (Response Body.Full)) :
    ContextAsync (Response Body.Full) := withBytes req fun bytes => do
  let some text := String.fromUTF8? bytes
    | return ← errorResponse .badRequest "expected UTF-8 JSON" (code := some "invalid_request")
  match decode text with
  | .ok value => k value
  | .error msg => errorResponse .badRequest msg (code := some "invalid_request")

private def withDecodedJson {α : Type} [FromJson α] (req : Request Body.Stream)
    (k : α → ContextAsync (Response Body.Full)) : ContextAsync (Response Body.Full) :=
  decodeJsonWith req (fun text => match Json.parse text with
    | .ok json => fromJson? (α := α) json
    | .error _ => .error "expected valid JSON") k

private def badReq (msg : String) (code : String := "invalid_request") : ContextAsync (Response Body.Full) :=
  errorResponse .badRequest msg (code := some code)

private def guardMatch (cond : Bool) (msg : String) (act : ContextAsync (Response Body.Full)) :
    ContextAsync (Response Body.Full) :=
  if cond then act else badReq msg

private abbrev Handler := Jobset.Service → ContextAsync (Response Body.Full)

private def query (q : Jobset.ParityQuery) (field : String) [ToJson q.projection.Payload] : Handler := fun service => do
  let .observed answer ← EAsync.lift (dispatch service (.parityQuery q)) | unavailable
  match answer.val with
  | .unsupported => errorResponse .notImplemented "parity query unsupported" (code := some "unsupported_parity")
  | .notFound => errorResponse .notFound "not found" (code := some "not_found")
  | .found value => jsonResponse .ok (Json.mkObj [(field, toJson value)])

private def control (control : Jobset.ParityControl) : Handler := fun service => do
  let .observed answer ← EAsync.lift (dispatch service (.parityControl control)) | unavailable
  match answer with
  | .unsupported => errorResponse .notImplemented "parity control unsupported" (code := some "unsupported_parity")
  | .notFound => errorResponse .notFound "not found" (code := some "not_found")
  | .invalid reason => badReq reason
  | .conflict reason => errorResponse .conflict reason (code := some "conflict")
  | .ok message affected => jsonResponse .ok (Json.mkObj [("control", Json.mkObj [
      ("message", toJson message), ("affected", toJson affected)])])

private def parseJobSegments? (encoded : String) : Option (List String) := do
  let segs ← (Hydra.Config.parseJson (α := List String) encoded).toOption
  guard (Jobset.validJob segs); return segs

private def parseSelection? (encoded : String) : Option Jobset.Selection := do
  let sel ← token? (α := Jobset.Selection) encoded
  guard (Jobset.validJob sel.name && Jobset.validOutput sel.output); return sel

private structure PauseField where
  paused : Bool
  deriving Hydra.Config.ClosedFromJson
private structure SubscriberRegisterBody where
  subscriberId : String
  owner : String
  occurrence : String
  deriving Hydra.Config.ClosedFromJson
private structure SubscriberWithdrawBody where
  subscriberId : String
  owner : String
  deriving Hydra.Config.ClosedFromJson
private structure SubscriberAckBody where
  subscriberId : String
  occurrence : String
  receipt : String
  deriving Hydra.Config.ClosedFromJson

private def withRunId (id epoch invalidMsg code : String)
    (k : Nat → ContextAsync (Response Body.Full)) : ContextAsync (Response Body.Full) :=
  match decimal? id with
  | none => badReq invalidMsg code
  | some runId => if epoch.trimAscii.isEmpty then badReq "invalid epoch" "invalid_run" else k runId

private def withRunPair (be bi te ti invalidMsg code : String)
    (k : Nat → Nat → ContextAsync (Response Body.Full)) : ContextAsync (Response Body.Full) :=
  match decimal? bi, decimal? ti with
  | some bId, some tId =>
    if be.trimAscii.isEmpty || te.trimAscii.isEmpty then badReq "invalid epoch" "invalid_run"
    else k bId tId
  | _, _ => badReq invalidMsg code

/-- Match the path first. Reject wrong methods before acquiring a lane,
reading a body or invoking any service. -/
private inductive Endpoint where
  | get (read : Handler)
  | post (write : Handler)
  | both (read write : Handler)

private def Endpoint.select : Endpoint → Method → Except String Handler
  | .get read, .get | .both read _, .get => .ok read
  | .post write, .post | .both _ write, .post => .ok write
  | .get _, _ => .error "GET"
  | .post _, _ => .error "POST"
  | .both .., _ => .error "GET, POST"

private def pageEndpoint (p n : String) (job : Option String) : List String → Option Endpoint
  | [w, "first"] => some (.get fun s => historyPage s p n w none job)
  | [w, after, bound] => some (.get fun s => historyPage s p n w (some (after, bound, none)) job)
  | [w, after, bound, epoch] => some (.get fun s => historyPage s p n w (some (after, bound, some epoch)) job)
  | _ => none

private def jobsetEndpoint (p n : String) (req : Request Body.Stream) (tail : List String) : Option Endpoint :=
  let selected (e i token msg : String) (k : Jobset.InputKey → Handler) : Handler := fun s =>
    match decimal? i, parseSelection? token with
    | some id, some sel => if e.trimAscii.isEmpty then badReq "invalid epoch" "invalid_run" else k ⟨p, n, e, id, sel⟩ s
    | _, _ => badReq msg
  let jobQuery (encoded : String) (k : List String → Handler) : Endpoint := .get fun s =>
    match parseJobSegments? encoded with
    | some job => k job s
    | none => badReq "invalid job name" "invalid_job"
  match tail with
  | [] => some <| .get fun s => do
    let (status, payload) := detailReply (← EAsync.lift (dispatch s (.read p n)))
    jsonResponse status payload
  | ["runs"] => some <| .get fun s => do
    let .observed answer ← dispatch s (.history p n) | unavailable
    match answer with | some history => jsonResponse .ok (toJson history.val) | none => unknownJobset
  | ["runs", epoch, id] => some <| .get fun s => respond (Historical.read s p n epoch id)
  | "jobs" :: job :: "page" :: rest => pageEndpoint p n (some job) rest
  | "runs" :: "page" :: rest => pageEndpoint p n none rest
  | ["inputs", epoch, id, sel] => some <| .get fun s => respond (Historical.inputs s p n epoch id sel)
  | ["logs", epoch, id, sel] => some <| .get fun s => logRequest s p n epoch id sel none
  | ["logs", epoch, id, sel, step] => some <| .get fun s => logRequest s p n epoch id sel (some step)
  | ["runs", epoch, id, "diagnostics"] => some <| .get fun s =>
    withRunId id epoch "invalid run ID" "invalid_run" fun runId => query (.runDiagnostics p n epoch runId) "diagnostics" s
  | ["jobs", job, "constituents"] => some <| jobQuery job fun j => query (.aggregateConstituents p n j) "constituents"
  | ["jobs", job, "analytics"] => some <| jobQuery job fun j => query (.jobAnalytics p n j) "analytics"
  | ["steps", e, i, sel] => some <| .get <| selected e i sel "invalid step progress request" fun k =>
    query (.stepProgress k) "stepProgress"
  | ["dependencies", e, i, sel] => some <| .get <| selected e i sel "invalid dependencies request" fun k =>
    query (.dependencies k) "dependencies"
  | ["reproduction", e, i, sel] => some <| .get <| selected e i sel "invalid reproduction request" fun k =>
    query (.reproduction k) "reproduction"
  | ["products", e, i, sel] => some <| .get <| selected e i sel "invalid products request" fun k =>
    query (.products k) "products"
  | ["builds", e, i, sel, "subscribers"] => some <| .get <| selected e i sel "invalid subscribers request" fun k =>
    query (.readSubscribers k) "subscribers"
  | ["builds", e, i, sel, "control"] => some <| .post <| selected e i sel "invalid build control request" fun k s =>
    withDecodedJson req fun action => control (.buildControl k action) s
  | ["builds", e, i, sel, "subscribers", "register"] => some <| .post <|
    selected e i sel "invalid subscriber registration" fun k s =>
      decodeJsonWith req Hydra.Config.parseJson fun (b : SubscriberRegisterBody) =>
        control (.registerSubscriber k b.subscriberId b.owner b.occurrence) s
  | ["builds", e, i, sel, "subscribers", "withdraw"] => some <| .post <|
    selected e i sel "invalid subscriber withdrawal" fun k s =>
      decodeJsonWith req Hydra.Config.parseJson fun (b : SubscriberWithdrawBody) =>
        control (.withdrawSubscriberReason k b.subscriberId b.owner) s
  | ["builds", e, i, sel, "subscribers", "acknowledge"] => some <| .post <|
    selected e i sel "invalid subscriber acknowledgement" fun k s =>
      decodeJsonWith req Hydra.Config.parseJson fun (b : SubscriberAckBody) =>
        control (.acknowledgeSubscriberDelivery k b.subscriberId b.occurrence b.receipt) s
  | ["trigger"] => some <| .post fun s => withBytes req fun bytes => respond (Trigger.submit s p n bytes)
  | ["trigger", "lookup"] => some <| .post fun s => withBytes req fun bytes => respond (Trigger.lookup s p n bytes)
  | ["restart"] => some <| .post fun s => withBytes req fun bytes =>
    match decodeBody bytes with
    | .error problem => jsonResponse .badRequest problem
    | .ok (_, identity, payload, _) => restart s p n identity payload
  | ["config"] => some <| .both (query (.jobsetConfig p n) "jobsetConfig") fun s =>
    withDecodedJson req fun (cfg : Jobset.JobsetConfig) =>
      guardMatch (cfg.project == p && cfg.name == n) "jobset config identity mismatch" (control (.updateJobset cfg) s)
  | ["clone"] => some <| .post fun s => withDecodedJson req fun (r : Jobset.JobsetCloneRequest) =>
    guardMatch (r.project == p && r.sourceName == n) "clone source identity mismatch" (control (.cloneJobset r) s)
  | ["delete"] => some <| .post (control (.deleteJobset p n))
  | ["evaluated-jobs"] => some <| .get (query (.evaluatedJobs p n) "evaluatedJobs")
  | ["channels"] => some <| .get (query (.channels p (some n)) "channels")
  | _ => none

private def globalEndpoint (req : Request Body.Stream) : List String → Option Endpoint
  | ["ready"] => some <| .get fun s => do
    let .observed _ ← dispatch s .list | readiness false
    readiness true
  | ["operations"] => some <| .get fun s => dispatchField s .operations "operations"
  | ["steps"] => some <| .get fun s => dispatchField s .steps "steps"
  | ["jobsets"] => some <| .get fun s => dispatchField s .list "jobsets"
  | ["projects"] => some <| .get (query .projects "projects")
  | ["projects", p] => some <| .both (query (.project p) "projectInfo") fun s =>
    withDecodedJson req fun (body : Jobset.ProjectUpsert) =>
      guardMatch (body.name == p) "project name mismatch" (control (.upsertProject body) s)
  | ["projects", p, "delete"] => some <| .post (control (.deleteProject p))
  | ["projects", p, "channels"] => some <| .get (query (.channels p none) "channels")
  | ["queue"] => some <| .get (query .globalQueue "globalQueue")
  | ["cache", "nix-cache-info"] => some <| .get (query .cacheInfo "cacheInfo")
  | ["cache", "narinfo", hash] => some <| .get fun s =>
    if Jobset.validNixStoreHash hash then query (.narInfo hash) "narInfo" s else badReq "invalid store hash"
  | ["admin"] => some <| .get (query .adminStatus "admin")
  | ["admin", "accounts", u] => some <| .post fun s => withDecodedJson req fun (acc : Jobset.AdminAccount) =>
    guardMatch (acc.username == u) "account username mismatch" (control (.upsertAccount acc) s)
  | ["admin", "accounts", u, "delete"] => some <| .post (control (.deleteAccount u))
  | ["admin", "pause"] => some <| .post fun s => decodeJsonWith req Hydra.Config.parseJson fun (field : PauseField) =>
    control (.setEvaluationsPaused field.paused) s
  | ["admin", "clear-queue"] => some <| .post (control .clearNonCurrentQueue)
  | ["catalog", "page", width, "first"] => some <| .get fun s => catalog s width none
  | ["catalog", "page", width, before, scope] => some <| .get fun s => catalog s width (some (before, scope))
  | ["compare", "runs", bp, bn, be, bi, tp, tn, te, ti] => some <| .get fun s =>
    withRunPair be bi te ti "invalid run ID" "invalid_run" fun bId tId =>
      query (.compareRuns bp bn be bId tp tn te tId) "comparison" s
  | ["compare", "steps", bp, bn, be, bi, bs, tp, tn, te, ti, ts] => some <| .get fun s =>
    match parseSelection? bs, parseSelection? ts with
    | some bSel, some tSel =>
      withRunPair be bi te ti "invalid step comparison request" "invalid_request" fun bId tId =>
        query (.compareSteps ⟨bp, bn, be, bId, bSel⟩ ⟨tp, tn, te, tId, tSel⟩) "stepComparison" s
    | _, _ => badReq "invalid step comparison request"
  | _ => none

private def attemptEndpoint (req : Request Body.Stream) (reader : Option Jobset.AttemptLogs.Reader) :
    List String → Option Endpoint
  | ["jobsets", p, n, "attempt-logs", epoch, id, selection, step] => some <| .get fun _ =>
    Attempt.bindingsRequest reader p n epoch id selection step
  | ["jobsets", "attempt-logs"] => some <| .both
    (fun _ => jsonResponse .ok (Json.mkObj [("enabled", toJson reader.isSome)])) (fun _ => Attempt.request reader req)
  | ["jobsets", "attempt-result"] => some <| .post fun _ => Attempt.resultRequest reader req
  | _ => none

private def serveEndpoint (method : Method) (endpoint : Option Endpoint)
    (serve : Handler → ContextAsync (Response Body.Full)) : ContextAsync (Response Body.Full) :=
  match endpoint with
  | none => errorResponse .notFound "unknown route"
  | some matched => match matched.select method with
    | .ok handler => serve handler
    | .error allow => errorResponse .methodNotAllowed
        (if allow == "GET, POST" then "expected GET or POST" else s!"expected {allow}") (some allow)

private def route (service : Jobset.Service) (request : Request Body.Stream)
    (attempts : Option Jobset.AttemptLogs.Reader := none) (routes : Option Routes := none) :
    ContextAsync (Response Body.Full) := do
  let .originForm path _ := request.line.uri
    | errorResponse .badRequest "expected an origin-form request target"
  let some parts := path.segments.mapM URI.EncodedSegment.decode
    | errorResponse .badRequest "expected UTF-8 path segments"
  let serve := serveEndpoint request.line.method
  match parts.toList with
  | "api" :: "v2" :: tail => serve (attemptEndpoint request attempts tail) (· service)
  | "api" :: "v1" :: "jobsets" :: p :: n :: tail =>
    let ordinary := jobsetEndpoint p n request tail
    let some r := routes | serve ordinary (· service)
    if tail == ["ready"] then
      return ← serve (some (.get fun _ => match r.byScope[(p, n)]? with
        | some (_, probe) => probeAny #[probe] r.budgetMs
        | none => unknownJobset)) (· service)
    let failed := errorResponse .serviceUnavailable "jobset unavailable"
    let selected := if tail == ["operations"] then
      some <| Endpoint.get fun s => do
        let .observed status ← dispatch s .operations | failed
        jsonResponse .ok (Json.mkObj [("operations", toJson status)])
      else ordinary
    serve selected fun handler => do
      let some (acquire, _) := r.byScope[(p, n)]? | return ← unknownJobset
      let .ok member ← acquire.toBaseIO | return ← failed
      handler member
  | "api" :: "v1" :: tail =>
    if let some r := routes then
      if tail == ["ready"] && request.line.method == .get then
        return ← probeAny r.probes r.budgetMs
    serve (globalEndpoint request tail) (· service)
  | _ => errorResponse .notFound "unknown route"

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
      | .portfolio service routes => isolated (route service request none (some routes))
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
