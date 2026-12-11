import Hydra.Web.Jobsets
import Std.Http

/-! The local JSON API used by the Perl web application. -/

namespace Hydra.Web.Http

open Lean Std.Async Std.Http

private def maxRequestBytes : Nat := 4096

private def jsonResponse (status : Status) (payload : Json) (allow : Option String := none) :
    ContextAsync (Response Body.Full) := do
  let response := Response.new.status status
    |>.header (Header.Name.ofString! "content-type") (Header.Value.ofString! "application/json")
    |>.header (Header.Name.ofString! "cache-control") (Header.Value.ofString! "no-store")
  let response := match allow with
    | none => response
    | some method => response.header (Header.Name.ofString! "allow") (Header.Value.ofString! method)
  return response.body (← Body.Full.ofString payload.compress)

private def errorResponse (status : Status) (message : String) (allow : Option String := none) :
    ContextAsync (Response Body.Full) :=
  jsonResponse status (Json.mkObj [("error", toJson message)]) allow

private def hasJsonBody (request : Request Body.Stream) : Bool :=
  match request.line.headers.get? (Header.Name.ofString! "content-type") with
  | none => false
  | some value =>
    let mediaType := (value.value.splitOn ";").headD ""
    mediaType.trimAscii.toString.toLower == "application/json"

private def trigger (service : Jobsets.Service) (project name : String)
    (request : Request Body.Stream) : ContextAsync (Response Body.Full) := do
  unless hasJsonBody request do
    return ← errorResponse .unsupportedMediaType "expected an application/json body"
  let body ← request.body.readAll (α := ByteArray)
  let some body := String.fromUTF8? body
    | errorResponse .badRequest "expected UTF-8 JSON"
  let .ok force := (Json.parse body).bind (·.getObjValAs? Bool "force")
    | errorResponse .badRequest "expected a JSON object with a Boolean force field"
  match ← service.trigger project name force with
  | .unknown => errorResponse .notFound "unknown jobset"
  | .disabled => errorResponse .conflict "jobset is disabled"
  | .accepted runId reused =>
    jsonResponse .accepted (Json.mkObj [("accepted", toJson true), ("runId", toJson runId),
      ("reused", toJson reused)])

private def route (service : Jobsets.Service) (request : Request Body.Stream) :
    ContextAsync (Response Body.Full) := do
  let .originForm path _ := request.line.uri
    | errorResponse .badRequest "expected an origin-form request target"
  let some parts := path.segments.mapM URI.EncodedSegment.decode
    | errorResponse .badRequest "expected UTF-8 path segments"
  match parts, request.line.method with
  | #["api", "v1", "jobsets"], .get =>
    jsonResponse .ok (Json.mkObj [("jobsets", toJson (← service.list))])
  | #["api", "v1", "jobsets", project, name], .get =>
    match ← service.read project name with
    | some jobset => jsonResponse .ok (Json.mkObj [("jobset", toJson jobset)])
    | none => errorResponse .notFound "unknown jobset"
  | #["api", "v1", "jobsets", project, name, "trigger"], .post =>
    trigger service project name request
  | #["api", "v1", "jobsets"], _ | #["api", "v1", "jobsets", _, _], _ =>
    errorResponse .methodNotAllowed "expected GET" (some "GET")
  | #["api", "v1", "jobsets", _, _, "trigger"], _ =>
    errorResponse .methodNotAllowed "expected POST" (some "POST")
  | _, _ => errorResponse .notFound "unknown route"

private structure Gateway where
  service : Jobsets.Service

private instance : Server.Handler Gateway where
  ResponseBody := Body.Full
  onRequest gateway request := do
    try route gateway.service request
    catch error =>
      IO.eprintln s!"hydra-web-gateway: {error}"
      errorResponse .internalServerError "gateway request failed"

/-- Serve the app-side API on IPv4 loopback. The web application supplies operator
authorization before invoking jobset actions. -/
def serve (service : Jobsets.Service) (port : UInt16) : IO Unit := do
  let address := Std.Net.IPv4Addr.ofParts 127 0 0 1
  let server ← (Server.serve (.v4 ⟨address, port⟩) (⟨service⟩ : Gateway)
    { maxBodySize := maxRequestBytes }).block
  IO.println s!"Hydra jobset gateway listening on 127.0.0.1:{port}"
  server.waitShutdown.block

end Hydra.Web.Http
