import Hydra.Web.Jobsets.Gateway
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

open Hydra.Web.Jobsets Hydra.Web.Http

-- The configured handler must reject an inconsistent Ensure result before
-- waking recovery. A race can legitimately recover an older input binding.
private def checkDurable : IO Unit := do
  let job : Jobset := ⟨"fixture", "build", true, "current", #[], #[⟨["job"], "out"⟩]⟩
  let producer : ProducerBinding := {profile := "worker", journalSource := ByteArray.empty}
  let previous : LaunchBinding := ⟨"previous", #[], job.selections, producer⟩
  let old : Hydra.Controller.JobsetRunRegistry.Run ByteArray ByteArray :=
    ⟨"false".toUTF8, (toJson previous).compress.toUTF8, ⟨7,0⟩⟩
  let wakes ← IO.mkRef (#[] : Array DurableReceipt)
  let wake := fun (r : DurableReceipt) => do
    wakes.modify (·.push r)
    return false
  let saved ← IO.mkRef (none : Option (Hydra.Controller.JobsetRunRegistry.Run ByteArray ByteArray))
  let registry : Hydra.Controller.JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray := {
    lookup := fun scope key => do
      unless scope == (toJson ("fixture","build")).compress.toUTF8 && key == " key ".toUTF8 do
        throw (IO.userError "changed trigger address")
      saved.get
    ensure := fun _ _ _ _ => pure (.accepted old)
    latest := fun _ => pure none
    inventory := fun _ => pure #[] }
  let make := fun reg => do
    let durable ← openDurable #[job] reg (fun _ => pure producer)
    return durable.gateway (pure #[]) (fun _ _ => pure none) wake
  let wrongBinding ← make registry
  let wrongForce ← make { registry with
    ensure := fun _ _ _ binding =>
      pure (.accepted { old with binding }) }
  -- Decodes to the right force flag, but differs from the submitted bytes.
  let drift ← make { registry with
    ensure := fun _ _ _ binding =>
      pure (.accepted { old with binding, request := " true ".toUTF8 }) }
  let raceDrift ← make { registry with
    ensure := fun _ _ _ _ =>
      pure (.replayed { old with request := " true ".toUTF8 }) }
  let raced ← make { registry with ensure := fun _ _ _ _ => pure (.replayed old) }
  let request := fun flag => Hydra.Jobset.Command.trigger "fixture" "build" flag (some " key ")
  let .unavailable ← dispatch wrongForce (request true) | throw (IO.userError "accepted wrong request")
  let .unavailable ← dispatch wrongBinding (request false) | throw (IO.userError "accepted wrong binding")
  let .unavailable ← dispatch raced (request true) | throw (IO.userError "replayed wrong request")
  let .unavailable ← dispatch drift (request true) | throw (IO.userError "accepted changed bytes")
  let .unavailable ← dispatch raceDrift (request true) | throw (IO.userError "replayed changed bytes")
  unless (← wakes.get).isEmpty do throw (IO.userError "inconsistent reply reached recovery")
  let .observed (.registered 7 true) ← dispatch raced (request false)
    | throw (IO.userError "lost racing registration")
  let #[receipt] ← wakes.get | throw (IO.userError "missing race wake")
  unless (DurableService.check ("other", "build") " key " false receipt).isNone &&
      (DurableService.check ("fixture", "other") " key " false receipt).isNone &&
      (DurableService.check ("fixture", "build") "key" false receipt).isNone &&
      (DurableService.check ("fixture", "build") " key " true receipt).isNone do
    throw (IO.userError "a changed trigger matched the original receipt")
  unless receipt.binding == previous do throw (IO.userError "replay re-resolved the binding")

  -- Lose one handler reply, then separately lose the registry's reply
  -- after a write. Both retry through a gateway without this jobset.
  let reopened ← openDurable #[] registry fun _ => throw (IO.userError "replay resolved again")
  let retry := reopened.gateway (pure #[]) (fun _ _ => pure none) wake
  for cut in [false, true] do
    saved.set none
    wakes.set #[]
    let original ← make { registry with ensure := fun _ _ request binding => do
      let run := { old with request, binding, attempt := ⟨8, 0⟩ }
      saved.set (some run)
      if cut then throw (IO.userError "registry response lost after commit")
      return .accepted run }
    match cut, ← dispatch original (request true) with
    | false, .observed (.registered 8 false) | true, .unavailable => pure ()
    | _, _ => throw (IO.userError "unexpected first registration response")
    let .observed (.registered 8 true) ← dispatch retry (request true)
      | throw (IO.userError "did not recover the saved registration")
    let .observed .triggerConflict ← dispatch retry (request false)
      | throw (IO.userError "changed force replayed")
    let observed ← wakes.get
    unless observed.size == (if cut then 1 else 2) && observed.all (fun r =>
        some r == observed[0]? && r.scope == ("fixture","build") && r.triggerId == " key " &&
        r.force && r.binding.source == "current") do
      throw (IO.userError "wrong recovery receipt")

def main : List String → IO Unit
  | [curl] => checkCommands curl *> checkDurable
  | _ => throw (IO.userError "expected CURL")
