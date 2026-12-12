import Hydra.Web.Http

open Lean

-- Inject mismatched service replies and simulate a lost reply after
-- registration. Check the HTTP status and full JSON body over loopback.
private def checkCommands (curl : System.FilePath) : IO Unit := do
  let detail : Hydra.Jobset.Detail := ⟨"fixture", "publication", true, "private-source", #[], none⟩
  let calls ← IO.mkRef 0
  let service : Hydra.Jobset.Service := {
    list := pure #[]
    read := fun _ name => do
      match name with
      | "absent" => return none
      | "error" => throw (IO.userError "private diagnostic")
      | _ => return some detail
    trigger := fun project name force id => do
      if (project, name) != (detail.project, detail.name) then return .unknown
      if !force then return .accepted 8 false
      if id.isNone then return .registered 7 true
      if id != some "retry" then return .triggerConflict
      calls.modify (· + 1)
      if (← calls.get) == 1 then throw (IO.userError "private commit diagnostic")
      return .registered 7 true }
  Hydra.Web.Http.withServer service 0 fun server => do
    let some (.v4 address) := server.localAddr | throw (IO.userError "fixture HTTP address unavailable")
    let check := fun (path : String) (status : Nat) (expected : Json) (args : Array String) => do
      let raw ← IO.Process.run {
        cmd := curl.toString
        args := #["--disable", "--noproxy", "*", "--silent", "--show-error", "--max-time", "10",
          "--write-out", "%{http_code}", s!"http://127.0.0.1:{address.port}/api/v1/jobsets/{path}"] ++ args }
      let actual ← IO.ofExcept (Json.parse (raw.dropEnd 3).toString)
      unless raw.endsWith (toString status) && actual == expected do
        throw (IO.userError s!"unexpected gateway response for {path} (expected {status}): {raw}")
    let failure := Json.mkObj [("error", toJson "gateway request failed")]
    check "fixture/publication" 200 (Json.mkObj [("jobset", toJson detail)]) #[]
    check "fixture/absent" 404 (Json.mkObj [("error", toJson "unknown jobset")]) #[]
    check "fixture/error" 500 failure #[]
    check "other/publication" 500 failure #[]
    check "fixture/other" 500 failure #[]
    let trigger := check "fixture/publication/trigger"
    trigger 500 failure #["--json", "{\"force\":true}"]
    trigger 400 (Json.mkObj [("error", toJson "expected a nonblank triggerId string"),
      ("code", toJson "invalid_trigger_id")]) #["--json", "{\"force\":true,\"triggerId\":\" \"}"]
    let identified := #["--json", "{\"force\":true,\"triggerId\":\"retry\"}"]
    trigger 500 failure identified
    unless (← calls.get) == 1 do throw (IO.userError "missing or repeated trigger after reply loss")
    trigger 202 (Json.mkObj [("accepted", toJson true), ("runId", toJson 7),
      ("durable", toJson true), ("replayed", toJson true)]) identified
    unless (← calls.get) == 2 do throw (IO.userError "expected one caller retry")
    trigger 202 (Json.mkObj [("accepted", toJson true), ("runId", toJson 8), ("reused", toJson false)])
      #["--json", "{\"force\":false}"]

def main : List String → IO Unit
  | [curl] => checkCommands curl
  | _ => throw (IO.userError "expected CURL")
