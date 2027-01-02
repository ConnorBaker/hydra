import Batteries.Tactic.OpenPrivate
import HydraJobsetApi.AttemptLogs
import HydraJobsetSQLite.AttemptLogs
import HydraNix.Nix.Log
import HydraWebLocal.Jobsets
import HydraWeb.Jobsets.NamedQueue
import HydraWeb.Jobsets.Remote
import HydraWeb.Jobsets.Durable
import HydraWebLocal.Http
import HydraWebGatewayLaws.Http.Pipeline
import HydraWebGatewayLaws.Jobsets.NamedQueue
import HydraWebGatewayLaws.Jobsets.Remote
import HydraWebLocalLaws.Jobsets

open Lean

-- The derivation can recur in the same trace. An attempt log must also
-- match the retained occurrence and its independent stream identity.
open Hydra.Jobset Hydra.Protocol.JobsetGateway in
#guard Id.run do
  let key : LogKey := ⟨"p", "n", "71", 9, ⟨["a.b"], "out"⟩, some ⟨0, "/step.drv"⟩⟩
  let log : BuildLog := ⟨key, "/step.drv", "tail", true, "fixture"⟩
  let id : LogAttempt := ⟨"worker", "attempt-1", "build"⟩
  let binding : LogBinding := ⟨key, log.derivationPath, id⟩
  let exactLog : LogObservation := ⟨log, .attempt id⟩
  let current : LogObservation := ⟨log, .derivation⟩
  unless logMatches key current && !logMatches key exactLog &&
      scopedLogMatches key (.attempt (some binding)) exactLog &&
      !scopedLogMatches key (.attempt none) exactLog &&
      !scopedLogMatches key (.attempt none) current &&
      !scopedLogMatches key (.attempt (some binding)) current do return false
  for other in [{ id with authority := "other" }, { id with attempt := "attempt-2" },
      { id with stream := "other" }] do
    if scopedLogMatches key (.attempt (some binding)) ⟨log, .attempt other⟩ then return false
  for blank in [{ id with authority := "" }, { id with attempt := " " }, { id with stream := "" }] do
    if scopedLogMatches key (.attempt (some { binding with identity := blank })) ⟨log, .attempt blank⟩ then return false
  for other in [{ key with epoch := "72" }, { key with step := some ⟨1, "/step.drv"⟩ }] do
    if scopedLogMatches other (.attempt (some binding)) ⟨{ log with key := other }, .attempt id⟩ then return false
  return !scopedLogMatches key (.attempt (some { binding with derivationPath := "/other.drv" })) exactLog

-- An ordinary lookup permits a root. A restart receipt also fixes the
-- exact parent of its child, even when replaying an earlier acceptance.
open Hydra.Protocol.JobsetGateway in
#guard Id.run do
  let root : Hydra.Jobset.RunDetail := {
    project := "p", name := "n", epoch := "456", selections := #[]
    run := { id := 9, source := "revision" } }
  let .observed (some _) := checkReply ⟨true, false⟩ (.run "p" "n" "456" 9) (some root) | return false
  let child := { root with parent := some ⟨some "123", 7⟩ }
  for replayed in [false, true] do
    let some a := restartAcceptance? "p" "n" "token" ⟨"123", 7, false⟩ (.registered 9 "456" replayed)
      | return false
    let .ok (some (_, true)) := a.readChild true (some child) | return false
    let .ok none := a.readChild true none | return false
    for bad in [root, { child with project := "q" }, { child with name := "m" },
        { child with epoch := "457" }, { child with run.id := 10 },
        { child with parent := some ⟨some "124", 7⟩ }, { child with parent := some ⟨some "123", 6⟩ }] do
      let .error _ := a.readChild true (some bad) | return false
  return true

private def sendHistoryAsync (socket : Std.Async.TCP.Socket.Client) (key : String) : Std.Async.Async Unit := do
  -- Split a percent escape across writes. TCP can coalesce or subdivide them.
  socket.send "GET /api/v1/jobsets/%66ixture/pub%6".toUTF8
  socket.send s!"Cication/runs/{key} HTTP/1.1\r\nHost: localhost\r\n\r\n".toUTF8

-- Read exactly one fixed-length JSON response, allowing arbitrary TCP splits.
private def readResponseAsync (socket : Std.Async.TCP.Socket.Client) (key : String)
    (status : Nat) (payload : Json) : Std.Async.Async ByteArray := do
  let expected := payload.compress
  let mut bytes := ByteArray.empty
  while bytes.size < 16384 do
    let some chunk ← Std.Async.Async.race (socket.recv? 8192) (do
        Std.Async.sleep 5000
        throw (IO.userError s!"timed out reading {key}"))
      | throw (IO.userError s!"connection closed during {key}")
    bytes := bytes ++ chunk
    let some text := String.fromUTF8? bytes | continue
    let [head, body] := text.splitOn "\r\n\r\n" | continue
    let headers := head.toLower.splitOn "\r\n"
    unless head.startsWith s!"HTTP/1.1 {status} " &&
        headers.contains "content-type: application/json" &&
        headers.contains s!"content-length: {expected.utf8ByteSize}" do
      throw (IO.userError s!"wrong historical response for {key}: {text}")
    if body.utf8ByteSize < expected.utf8ByteSize then continue
    unless body == expected do throw (IO.userError s!"wrong body for {key}: {body}")
    return bytes
  throw (IO.userError s!"oversize response for {key}")

private def expectHistoryAsync (socket : Std.Async.TCP.Socket.Client) (key : String)
    (status : Nat) (payload : Json) : Std.Async.Async Unit := do
  sendHistoryAsync socket key
  discard <| readResponseAsync socket key status payload

namespace Persistent

open Std Async Std.Http Hydra.Web.Http Hydra.Web.Http.Observation.Serial
open Hydra.Jobset Hydra.Jobset.AttemptLogs
open private Gateway Gateway.mk Gateway.withAttempts instHandlerGateway in withServer

-- Keep the socket's selector race. Record only successful reads, before
-- forwarding the winning value to the connection loop.
private structure Recording where
  peer : TCP.Socket.Client
  reads : IO.Ref (Array ByteArray)
  writes : IO.Ref (Array ByteArray)
  callbacks : IO.Ref (Array (Nat × Request.Head × Response Body.Full × Array ByteArray))

private def record (r : Recording) (data : Option ByteArray) : BaseIO Unit := do
  if let some bytes := data then r.reads.modify (·.push bytes)

private instance : Transport Recording where
  recv r size := do
    let data ← Transport.recv r.peer size
    record r data
    return data
  recvSelector r size :=
    let sel := Transport.recvSelector r.peer size
    { tryFn := do
        let result ← sel.tryFn
        if let some data := result then record r data
        return result
      registerFn := fun waiter => do
        let p ← IO.Promise.new (α := Except IO.Error (Option ByteArray))
        BaseIO.chainTask (sync := true) p.result? fun result => do
          if let some answer := result then
            if let .ok data := answer then record r data
            waiter.promise.resolve answer
        sel.registerFn (waiter.withPromise p)
      unregisterFn := sel.unregisterFn }
  sendAll r data := do
    Transport.sendAll r.peer data
    r.writes.modify (· ++ data)
  close r := Transport.close r.peer
  shutdown r := Transport.shutdown r.peer

private structure Logged where
  service : Hydra.Jobset.Service
  attempts : Option Reader
  recording : Recording
  count : IO.Ref Nat

private instance : Server.Handler Logged where
  ResponseBody := Body.Full
  onRequest h req := do
    let pos ← h.count.modifyGet fun i => (i, i+1)
    let reads ← h.recording.reads.swap #[]
    let gateway := h.attempts.elim (Gateway.mk h.service) (Gateway.withAttempts h.service)
    let response ← Server.Handler.onRequest gateway req
    unless (← h.recording.callbacks.get).size == pos do
      throw (IO.userError "overlapping callbacks on a serial connection")
    h.recording.callbacks.modify (·.push (pos, req.line, response, reads))
    return response

-- The TCP peer can read before the sender's continuation runs.
private def completed (r : Recording) (size : Nat) : IO (List ByteArray) := do
  for _ in [:500] do
    let writes ← r.writes.get
    if (join writes.toList).size >= size then return (← r.writes.swap #[]).toList
    IO.sleep 10
  throw (IO.userError "timed out waiting for completed writes")

private def observe (r : Recording) (client : TCP.Socket.Client) (path : String)
    (status : Nat) (payload : Json) : IO Capture := do
  let index := (← r.callbacks.get).size
  let observed ← (do
    client.send "GET /api/".toUTF8
    client.send s!"{path} HTTP/1.1\r\nHost: localhost\r\n\r\n".toUTF8
    readResponseAsync client path status payload : Async ByteArray).block
  let some (position, line, prepared, reads) := (← r.callbacks.get)[index]?
    | throw (IO.userError "missing gateway callback")
  let some text := String.fromUTF8? observed | throw (IO.userError "invalid HTTP response")
  let some value := (text.splitOn "\r\n").find? (·.startsWith "Date: ")
    | throw (IO.userError "missing HTTP date")
  let some date := Header.Value.ofString? (value.drop 6).toString
    | throw (IO.userError "invalid HTTP date")
  return {
    position, reads := reads.toList, line, prepared, date := some date
    written := ← completed r observed.size, observed := [observed] }

def checkConnection (attemptLogs : Bool) : IO Unit := do
  let calls ← IO.mkRef (#[] : Array String)
  let discoveries ← IO.mkRef (#[] : Array LogKey)
  let key : LogKey := ⟨"p", "n", "71", 7, ⟨["a.b"], "out"⟩, some ⟨1, "/repeat.drv"⟩⟩
  let emptyKey := { key with step := some ⟨0, "/repeat.drv"⟩ }
  let bindings : Array LogBinding :=
    #[⟨key, "/repeat.drv", ⟨"worker", "second", "build"⟩⟩,
      ⟨key, "/repeat.drv", ⟨"worker", "first", "build"⟩⟩]
  let reader : Reader := {
    bindings := fun wanted => do
      discoveries.modify (·.push wanted)
      return if wanted == key then bindings else #[]
    lookup := fun _ => throw (IO.userError "discovery must not read a stream") }
  let detail : Hydra.Jobset.Detail := ⟨"r", "n", true, "révision", #[], none, none⟩
  let service : Hydra.Jobset.Service := {
    list := pure #[]
    read := fun p n => do
      calls.modify (·.push s!"{p}/{n}")
      return if p == "r" then some detail else none
    run := fun p n epoch id => do calls.modify (·.push s!"{p}/{n}/{epoch}/{id}"); return none
    trigger := fun _ _ _ _ => pure .unknown }
  let listener ← TCP.Socket.Server.mk
  let client ← TCP.Socket.Client.mk
  try
    listener.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
    listener.listen 1
    let accepted ← (do
      client.connect (← listener.getSockName)
      listener.accept : Async TCP.Socket.Client).block
    let r : Recording := ⟨accepted, ← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef #[]⟩
    let h := Logged.mk service (if attemptLogs then some reader else none) r (← IO.mkRef 0)
    let task ← (Server.serveConnection r h { maxBodySize := maxRequestBytes }).run.toIO
    try
      let unknown := Json.mkObj [("code", toJson "unknown_jobset"), ("error", toJson "unknown jobset")]
      let bad := Json.mkObj [("code", toJson "invalid_run"),
        ("error", toJson "expected a nonblank epoch and canonical run ID")]
      let parts := #["api", "v1", "jobsets"]
      let a ← observe r client "v1/jobsets/%70/n" 404 unknown
      let some m := check start 0 (parts ++ #["p", "n"]) a
        | throw (IO.userError "failed first request replay")
      let b ← observe r client "v1/jobsets/p/n/runs/71/07" 400 bad
      let some m' := check m 1 (parts ++ #["p", "n", "runs", "71", "07"]) b
        | throw (IO.userError "failed malformed request replay")
      let c ← observe r client "v1/jobsets/q/n" 404 unknown
      let target := parts ++ #["q", "n"]
      let some last := check m' 2 target c
        | throw (IO.userError "failed second absence replay")
      let d ← observe r client "v1/jobsets/r/n" 200 (Json.mkObj [("jobset", toJson detail)])
      let some ready := check last 3 (parts ++ #["r", "n"]) d
        | throw (IO.userError "failed successful detail replay")
      unless (← calls.get) == #["p/n", "q/n", "r/n"] do
        throw (IO.userError "dispatched a malformed historical request")
      -- Identical absence bodies do not identify the caller. Lose a batch,
      -- truncate the received frame or cross the callback position.
      for wrong in [a, { c with position := a.position }, { c with line := a.line },
          { c with written := [] }, { c with observed := [(join c.observed).extract 0 8] }] do
        if (check m' 2 target wrong).isSome then
          throw (IO.userError "accepted crossed or incomplete exchange")
      unless attemptLogs do return
      let selection := "{\"name\":[\"a.b\"],\"output\":\"out\"}"
      let selected := "%7B%22name%22%3A%5B%22a.b%22%5D%2C%22output%22%3A%22out%22%7D"
      let step := fun ordinal : Nat => (toJson (LogStep.mk ordinal "/repeat.drv")).compress
      let encoded := fun ordinal : Nat =>
        s!"%7B%22ordinal%22%3A{ordinal}%2C%22subject%22%3A%22%2Frepeat.drv%22%7D"
      let address := fun epoch ordinal =>
        s!"v2/jobsets/p/n/attempt-logs/{epoch}/7/{selected}/{encoded ordinal}"
      let target := fun epoch ordinal =>
        #["api", "v2", "jobsets", "p", "n", "attempt-logs", epoch, "7", selection, step ordinal]
      let payload := fun (wanted : LogKey) (rows : Array LogBinding) =>
        Json.mkObj [("attemptBindings", Json.mkObj [("key", toJson wanted),
          ("bindings", .arr (rows.map bindingJson))])]
      let first ← observe r client (address "%37%31" 0) 200 (payload emptyKey #[])
      let some ready := check ready 4 (target "71" 0) first
        | throw (IO.userError "failed empty archive replay")
      let listed ← observe r client (address "71" 1) 200 (payload key bindings)
      let some ready := check ready 5 (target "71" 1) listed
        | throw (IO.userError "failed ordered archive replay")
      let second ← observe r client (address "71" 0) 200 (payload emptyKey #[])
      let some next := check ready 6 (target "71" 0) second
        | throw (IO.userError "failed repeated archive replay")
      for wrong in [first, { second with position := first.position }, { second with line := listed.line },
          { second with reads := listed.reads }, { second with prepared := listed.prepared }] do
        if (check ready 6 (target "71" 0) wrong).isSome then
          throw (IO.userError "accepted displaced or crossed-step archive response")
      let nextEpoch := { key with epoch := "72" }
      let changed ← observe r client (address "72" 1) 200 (payload nextEpoch #[])
      unless (check next 7 (target "72" 1) changed).isSome &&
          (← discoveries.get) == #[emptyKey, key, emptyKey, nextEpoch] &&
          (← calls.get) == #["p/n", "q/n", "r/n"] do
        throw (IO.userError "archive discovery crossed the selected occurrence or step")
    finally
      client.close
      task.block
  finally
    listener.close

end Persistent

private def awaitDispatchAsync (signal : IO.Promise Unit) : Std.Async.Async Unit := do
  for _ in [:500] do
    if ← signal.isResolved then return
    Std.Async.sleep 10
  throw (IO.userError "timed out waiting for gateway dispatch")

private def awaitDispatch (signal : IO.Promise Unit) : IO Unit :=
  (awaitDispatchAsync signal).block

-- Reuse run 7 in several epochs. Close one peer with a read still pending.
private def checkPersistentHistory : IO Unit := do
  let row (epoch : String) : Hydra.Jobset.RunDetail := {
    project := "fixture", name := "publication", epoch, selections := #[]
    run := { id := 7, source := s!"révision {epoch}", status := .succeeded } }
  let body := fun epoch => toJson (row epoch)
  let changed := { row "73" with selections := #[⟨["changed"], "dev"⟩] }
  let entered ← IO.Promise.new
  let release ← IO.Promise.new (α := Unit)
  let finished ← IO.Promise.new
  let calls ← IO.mkRef (#[] : Array (String × String × String × Nat))
  let service : Hydra.Jobset.Service := {
    list := pure #[]
    read := fun _ _ => pure none
    trigger := fun _ _ _ _ => pure .unknown
    run := fun p n epoch id => do
      let repeated ← calls.modifyGet fun prior =>
        (prior.contains (p, n, epoch, id), prior.push (p, n, epoch, id))
      if repeated && epoch == "73" then return some changed
      if epoch == "72" then
        entered.resolve ()
        discard <| IO.wait release.result?
        finished.resolve ()
      return some (row (if epoch == "stale" then "72" else epoch)) }
  Hydra.Web.Http.withServer service 0 fun server => do
    let some address := server.localAddr | throw (IO.userError "fixture HTTP address unavailable")
    let peer ← Std.Async.TCP.Socket.Client.mk
    let live ← Std.Async.TCP.Socket.Client.mk
    try
      try
        (do
          peer.connect address
          live.connect address
          expectHistoryAsync peer "%37%31/7" 200 (body "71")
          sendHistoryAsync peer "%37%32/7"
          awaitDispatchAsync entered
          expectHistoryAsync live "73/7" 200 (body "73") : Std.Async.Async Unit).block
      finally
        try peer.close finally release.resolve ()
      awaitDispatch finished
      -- The handle matches despite the provider changing its selections.
      -- Recovering the original array needs independent registration evidence.
      (do
        expectHistoryAsync live "73/7" 200 (toJson changed)
        expectHistoryAsync live "stale/7" 500 (Json.mkObj [("error", toJson "gateway request failed")])
        expectHistoryAsync live "73/07" 400 (Json.mkObj [("code", toJson "invalid_run"),
          ("error", toJson "expected a nonblank epoch and canonical run ID")])
        expectHistoryAsync live "74/7" 200 (body "74") : Std.Async.Async Unit).block
      unless (← calls.get) == #["71", "72", "73", "73", "stale", "74"].map
          (fun epoch => ("fixture", "publication", epoch, 7)) do
        throw (IO.userError "historical request dispatched under the wrong identity or count")
    finally
      live.close

private structure Redirect where
  origin : String

open Std.Http in
private instance : Server.Handler Redirect where
  ResponseBody := Body.Full
  onRequest redirect request := do
    discard <| request.body.readAll (α := ByteArray)
    let suffix := if request.line.method == .post then "/trigger" else ""
    let target := redirect.origin ++ "/api/v1/jobsets/project%20%2B/job%20%231" ++ suffix
    let response := Response.new.status .temporaryRedirect
      |>.header (Header.Name.ofString! "location") (Header.Value.ofString! target)
    return response.body (← Body.Full.ofString "")

-- Drop the first connection before the handler can answer. The real web
-- helper retries the same command and checks changing reads on that gateway.
private def checkClient (perl library script : String) : IO Unit := do
  let entered ← IO.Promise.new
  let release ← IO.Promise.new (α := Unit)
  let finished ← IO.Promise.new
  let reads ← IO.mkRef (#[] : Array (String × String))
  let calls ← IO.mkRef (#[] : Array (String × String × Bool × Option String))
  let key := ("project +", "job #1")
  let service : Hydra.Jobset.Service := {
    list := pure #[]
    logReader := some fun _ => pure none
    restart := some fun _ _ _ _ => throw (IO.userError "unexpected restart")
    read := fun p n => do
      reads.modify (·.push (p, n))
      if (p, n) != key then return none
      let source := if (← reads.get).size == 1 then "first" else "second"
      return some ⟨p, n, true, source, #[], none, none⟩
    trigger := fun p n force token => do
      calls.modify (·.push (p, n, force, token))
      if (p, n) != key then return .unknown
      if (← calls.get).size == 1 then
        entered.resolve ()
        discard <| IO.wait release.result?
        finished.resolve ()
        return .registered 7 false none
      return .registered 7 true none }
  Hydra.Web.Http.withServer service 0 fun server => do
    let some address := server.localAddr | throw (IO.userError "fixture HTTP address unavailable")
    let peer ← Std.Async.TCP.Socket.Client.mk
    try
      (do
        peer.connect address
        let path := "/api/v1/jobsets/project%20%2B/job%20%231/trigger"
        let body := r#"{"triggerId":" key ","force":false}"#
        let head := s!"POST {path} HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\n"
        peer.send (head ++ s!"Content-Length: {body.utf8ByteSize}\r\n\r\n{body}").toUTF8
        awaitDispatchAsync entered : Std.Async.Async Unit).block
    finally
      try peer.close finally release.resolve ()
    awaitDispatch finished
    let origin := s!"http://127.0.0.1:{address.port}"
    (do
      let redirect ← Std.Http.Server.serve (.v4 ⟨.ofParts 127 0 0 1, 0⟩) (Redirect.mk origin)
      try
        let some other := redirect.localAddr | throw (IO.userError "redirect address unavailable")
        discard <| IO.Process.run {
          cmd := perl
          args := #["-I", library, script, origin, s!"http://127.0.0.1:{other.port}"] }
      finally
        redirect.shutdown : Std.Async.Async Unit).block
    let command := (key.1, key.2, false, some " key ")
    unless (← calls.get) == #[command, command, ("other", key.2, false, some " key ")] &&
        (← reads.get) == #[key, key, ("other", key.2)] do
      throw (IO.userError "wrong project, jobset, trigger, retry or redirect dispatch")

-- Keep the first handler open until a retry on another connection has
-- received its response. Arrival order cannot identify the caller.
private def checkOverlappingRetry (curl : System.FilePath) : IO Unit := do
  let entered ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let calls ← IO.mkRef (#[] : Array (String × String × Bool × Option String))
  let service : Hydra.Jobset.Service := {
    list := pure #[]
    read := fun _ _ => pure none
    trigger := fun project name force id => do
      let replayed ← calls.modifyGet fun prior =>
        (!prior.isEmpty, prior.push (project, name, force, id))
      unless replayed do
        entered.resolve ()
        discard <| IO.wait release.result?
      return .registered 7 replayed none }
  Hydra.Web.Http.withServer service 0 fun server => do
    let some (.v4 address) := server.localAddr | throw (IO.userError "fixture HTTP address unavailable")
    let post := fun (path : String) (args : Array String) (replayed : Bool) => do
      let raw ← IO.Process.run {
        cmd := curl.toString
        args := #["--disable", "--noproxy", "*", "--silent", "--show-error", "--max-time", "10",
          "--http1.1", "--write-out", "\n%{http_code} %{content_type}",
          s!"http://127.0.0.1:{address.port}/api/v1/jobsets/{path}/trigger"] ++ args }
      let expected := Json.mkObj [("accepted", toJson true), ("runId", toJson 7),
        ("durable", toJson true), ("replayed", toJson replayed)]
      unless raw == expected.compress ++ "\n202 application/json" do
        throw (IO.userError s!"unexpected trigger response for {path}: {raw}")
    let first ← IO.asTask (prio := .dedicated) <| post "%66ixture/pub%6Cication"
      #["--header", "Transfer-Encoding: chunked", "--json", r#"{"force":true,"triggerId":"retry"}"#] false
    let retry ← (show IO Unit from do
      let some () ← IO.waitAny [entered.result?, first.map (fun _ => none)]
        | throw (IO.userError "initial request finished before trigger dispatch")
      post "fixture/publication" #["--json", r#"{"triggerId":"retry","force":true}"#] true).toBaseIO
    release.resolve ()
    let result ← IO.wait first
    IO.ofExcept retry
    IO.ofExcept result
    let command := ("fixture", "publication", true, some "retry")
    unless (← calls.get) == #[command, command] do
      throw (IO.userError "overlapping trigger requests changed the command or dispatch count")

-- Revisit a retained declaration after two newer builds of the same path.
open Hydra.Web.Jobsets in
private def checkInputs : IO Unit := do
  let selection : Hydra.Jobset.Selection := ⟨["a.b"], "out"⟩
  let job : Jobset := ⟨"demo", "inputs", true, "source", #[], #[selection]⟩
  let drv := "/nix/store/test.drv"
  let report := r#"[{"drvPath":"/nix/store/test.drv","outputs":{"out":"/nix/store/result"}}]"#
  let interpret := fun (inputs : String) => Hydra.Agent.interpretRealization
    ⟨"unused", "local"⟩ "/nix/store" ⟨drv, #[("out", none)]⟩ "out"
    (r#"{"version":4,"derivations":{"test.drv":{"version":4,"system":"test","outputs":{"out":{}},"inputs":"#
      ++ inputs ++ "}}}") report
  let direct ← IO.ofExcept (interpret
    r#"{"drvs":{"tool.drv":{"outputs":["out","dev"],"dynamicOutputs":{}}},"srcs":["data"]}"#)
  let empty ← IO.ofExcept (interpret r#"{"drvs":{},"srcs":[]}"#)
  let dynamic ← IO.ofExcept (interpret
    r#"{"drvs":{"tool.drv":{"outputs":[],"dynamicOutputs":{"out":{"outputs":["dev"],"dynamicOutputs":{}}}}},"srcs":[]}"#)
  if (interpret r#"{"drvs":{}}"#).isOk then throw (IO.userError "accepted omitted sources")
  let runtime : Runtime := {
    retainInputs := true
    evaluate := fun _ => {
      interpret := fun (r, _) => (r.name, r.result)
      run := fun emit => do
        emit (⟨selection.name, .ok ⟨drv, #[("out", none)]⟩⟩, "")
        return .ok () }
    dispatch := fun _ a => pure (.ok (match a.source.id with
      | 1 => direct | 2 => empty | _ => dynamic)) }
  let service ← openWith #[job] runtime
  let trigger := do
    let .accepted id false ← service.trigger job.project job.name false none
      | throw (IO.userError "expected fresh invocation")
    for _ in [:200] do
      if let some detail ← service.read job.project job.name then
        if let some run := detail.latest then
          if run.id == id && run.status == .succeeded then return
      IO.sleep 10
    throw (IO.userError "missing input run")
  for _ in [:3] do trigger
  let some detail ← service.read job.project job.name | throw (IO.userError "missing jobset")
  let some epoch := detail.epoch | throw (IO.userError "missing epoch")
  let key := fun id => (⟨job.project, job.name, epoch, id, selection⟩ : Hydra.Jobset.InputKey)
  let first : Hydra.Jobset.DeclaredInputs := ⟨key 1, drv, "/nix/store/result",
    #["/nix/store/data"], #[⟨"/nix/store/tool.drv", #["out", "dev"]⟩]⟩
  let second := { first with key := key 2, sources := #[], derivations := #[] }
  for (id, expected) in [(1, toJson first), (2, toJson second), (3, Json.null)] do
    let (.ok, body) ← Hydra.Web.Http.Historical.inputs service job.project job.name epoch
      (toString id) (toJson selection).compress | throw (IO.userError "inputs unavailable")
    unless body == Json.mkObj [("inputs", expected)] do throw (IO.userError s!"wrong inputs: {body}")
  let some row ← service.run job.project job.name epoch 1 | throw (IO.userError "missing input history")
  let #[b] := row.run.builds | throw (IO.userError "missing input build")
  let expected ← IO.ofExcept (Json.parse r#"{
    "selection":{"name":["a.b"],"output":"out"},"status":"succeeded",
    "derivationPath":"/nix/store/test.drv","outputPath":"/nix/store/result",
    "activities":null,"message":null,"publication":null,"reportedPath":null,"timing":null,"worker":null}"#)
  unless (toJson { b with timing := none }).compress == expected.compress do
    throw (IO.userError "changed the ordinary build payload")
  unless (toJson b).compress == (toJson { b with declaredInputs := none }).compress do
    throw (IO.userError "input disclosure changed the historical build JSON")
  let read := fun builds => ({ row with run := { row.run with builds } }).inputs (key 1)
  for changed in [{ first with key := key 2 }, { first with derivationPath := "/other.drv" },
      { first with outputPath := "/other" }, { first with key := { key 1 with epoch := "other" } },
      { first with key := { key 1 with selection := ⟨["a", "b"], "out"⟩ } }] do
    let .unavailable := read #[{ b with declaredInputs := some changed }]
      | throw (IO.userError "crossed input provenance")
  let .missing := read #[b, b] | throw (IO.userError "ambiguous input selection")

-- Inject mismatched service replies and simulate a lost reply after
-- registration. Check the HTTP status and full JSON body over loopback.
open Hydra.Jobset Hydra.Jobset.AttemptLogs in
private def checkAttemptEndpoint (curl : System.FilePath) : IO Unit := do
  let key : LogKey := ⟨"p", "n", "71", 9007199254740993, ⟨["a.b", "c/d"], "out"⟩, some ⟨1, "/step.drv"⟩⟩
  let a : LogBinding := ⟨key, "/step.drv", ⟨"local", "first", "9007199254740993"⟩⟩
  let b := { a with identity := { a.identity with attempt := "second" } }
  let log : BuildLog := ⟨key, a.derivationPath, "same text\n", false, "fixture"⟩
  let answer : LogObservation := ⟨log, .attempt a.identity⟩
  let other := { answer with logScope := .attempt b.identity }
  let current := { answer with logScope := .derivation }
  let service : Service := {
    list := pure #[]
    read := fun _ _ => pure none
    trigger := fun _ _ _ _ => pure .unknown
    logReader := some fun _ => pure (some current) }
  let rows ← IO.mkRef (some (a, answer))
  let calls ← IO.mkRef (#[] : Array LogBinding)
  let offered ← IO.mkRef (some #[a, b])
  let assessment : CommandResult := ⟨a, 0, .unconfirmed⟩
  let retained ← IO.mkRef (some assessment)
  let queries ← IO.mkRef (#[] : Array LogBinding)
  let discoveries ← IO.mkRef (#[] : Array LogKey)
  let port : Reader := {
    bindings := fun wanted => do
      discoveries.modify (·.push wanted)
      let some bindings ← offered.get | throw (IO.userError "private archive diagnostics")
      return bindings
    lookup := fun wanted => do
      calls.modify (·.push wanted)
      rows.get
    result? := some fun wanted => do
      queries.modify (·.push wanted)
      retained.get }
  for active in [false, true] do
    Hydra.Web.Http.withServer service 0 (attempts := if active then some port else none) fun server => do
      let some (.v4 address) := server.localAddr | throw (IO.userError "missing HTTP address")
      let request := fun (path : String) (args : Array String) (status : Nat) (expected : Json) => do
        let raw ← IO.Process.run {
          cmd := curl.toString
          args := #["--disable", "--noproxy", "*", "--silent", "--show-error", "--max-time", "10",
            "--write-out", "%{http_code}", s!"http://127.0.0.1:{address.port}/api/{path}"] ++ args }
        unless raw == expected.compress ++ toString status do throw (IO.userError raw)
      let v2 := request "v2/jobsets/attempt-logs"
      let selection := "%7B%22name%22%3A%5B%22a.b%22%2C%22c%2Fd%22%5D%2C%22output%22%3A%22out%22%7D"
      let step := "%7B%22ordinal%22%3A1%2C%22subject%22%3A%22%2Fstep.drv%22%7D"
      let discover := fun (epoch id step : String) =>
        request s!"v2/jobsets/p/n/attempt-logs/{epoch}/{id}/{selection}/{step}"
      let find := discover key.epoch (toString key.id) step
      let bindings := fun expected : Array LogBinding => Json.mkObj [("attemptBindings", Json.mkObj [
        ("key", toJson key), ("bindings", .arr (expected.map bindingJson))])]
      let read := fun b => v2 #["--json", (bindingJson b).compress]
      let failure := Json.mkObj [("error", toJson "gateway request failed")]
      let unsupported := Json.mkObj [("error", toJson "attempt logs unavailable here"),
        ("code", toJson "unsupported_attempt_logs")]
      let endpoint := request "v2/jobsets/attempt-result"
      let result := fun b => endpoint #["--json", (bindingJson b).compress]
      endpoint #[] 405 (Json.mkObj [("error", toJson "expected POST")])
      endpoint #["--data", "{}"] 415 (Json.mkObj [("error", toJson "expected an application/json body")])
      result { a with key := { key with step := none } } 400 (Json.mkObj [
        ("error", toJson "invalid attempt binding"), ("code", toJson "invalid_attempt_binding")])
      if active then
        result a 200 (Json.mkObj [("binding", bindingJson a), ("exitCode", toJson 0),
          ("status", toJson "unconfirmed")])
        result b 500 failure
        for status in [Status.running, .pending] do
          retained.set (some { assessment with status })
          result a 500 failure
        retained.set none
        result a 404 (Json.mkObj [("error", toJson "unknown attempt result"),
          ("code", toJson "unknown_attempt_result")])
      else
        result a 501 (Json.mkObj [("error", toJson "attempt results unavailable here"),
          ("code", toJson "unsupported_attempt_result")])
      v2 #[] 200 (Json.mkObj [("enabled", toJson active)])
      v2 #["--request", "DELETE"] 405 (Json.mkObj [("error", toJson "expected GET or POST")])
      request s!"v1/jobsets/p/n/logs/71/{key.id}/{selection}/{step}" #[] 200 (toJson current)
      v2 #["--data", "{}"] 415 (Json.mkObj [("error", toJson "expected an application/json body")])
      let invalid := Json.mkObj [("error", toJson "invalid attempt binding"),
        ("code", toJson "invalid_attempt_binding")]
      v2 #["--json", (toJson key).compress] 400 invalid
      read { a with key := { key with step := none } } 400 invalid
      read { a with identity := { a.identity with stream := "" } } 400 invalid
      let invalidStep := Json.mkObj [("error", toJson "invalid attempt step"),
        ("code", toJson "invalid_attempt_step")]
      discover key.epoch ("0" ++ toString key.id) step #[] 400 invalidStep
      discover key.epoch (toString key.id) "%7B%22ordinal%22%3A1%2C%22subject%22%3A%22%20%22%7D" #[] 400 invalidStep
      find #["--request", "POST"] 405 (Json.mkObj [("error", toJson "expected GET")])
      if !active then
        find #[] 501 unsupported
        read a 501 unsupported
      else
        unless (← discoveries.get).isEmpty do throw (IO.userError "premature discovery")
        find #[] 200 (bindings #[a, b])
        discover "72" (toString key.id) step #[] 500 failure
        for crossed in [{ a with key := { key with step := some ⟨0, "/step.drv"⟩ } },
            { a with key := { key with selection := ⟨["a", "b", "c/d"], "out"⟩ } },
            { a with derivationPath := "/other.drv" }, { a with identity := { a.identity with stream := " " } }] do
          offered.set (some #[b, crossed])
          find #[] 500 failure
        offered.set (some #[a, a])
        find #[] 500 failure
        offered.set (some #[])
        find #[] 200 (bindings #[])
        offered.set none
        find #[] 500 failure
        unless (← calls.get).isEmpty do throw (IO.userError "discovery performed a stream lookup")
        read a 200 (toJson answer)
        read b 500 failure
        rows.set (some (a, other))
        read a 500 failure
        rows.set (some (a, current))
        read a 500 failure
        rows.set none
        read a 404 (Json.mkObj [("error", toJson "unknown attempt log"), ("code", toJson "unknown_attempt_log")])
        rows.set (some (b, other))
        read b 200 (toJson other)
  unless (← queries.get) = #[a, b, a, a, a] do throw (IO.userError "unexpected result lookup sequence")
  unless (← calls.get) = #[a, b, a, a, a, b] do throw (IO.userError "unexpected attempt lookup sequence")
  unless (← discoveries.get) = #[key, { key with epoch := "72" }] ++ Array.replicate 7 key do
    throw (IO.userError "unexpected attempt discovery sequence")

private def checkCommands (curl : System.FilePath) : IO Unit := do
  let detail : Hydra.Jobset.Detail := ⟨"fixture", "publication", true, "private-source", #[], none, none⟩
  let selection : Hydra.Jobset.Selection := ⟨["build"], "out"⟩
  let declared : Hydra.Jobset.DeclaredInputs := ⟨⟨"fixture", "publication", "71", 7, selection⟩,
    "/old.drv", "/old", #["/src"], #[⟨"/input.drv", #["dev"]⟩]⟩
  let retained : Hydra.Jobset.RunDetail := {
    project := detail.project, name := detail.name, epoch := "71", selections := #[selection]
    run := { id := 7, source := "old revision", status := .succeeded
             builds := #[{ selection, status := .succeeded, derivationPath := "/old.drv"
                           declaredInputs := some declared, outputPath := some "/old"
                           publication := some ⟨"receiver", true, none⟩ }] } }
  let pending := { retained with run := { id := 11, source := "pending revision" } }
  let uncertain := { retained with run := {
    id := 12, source := "uncertain revision", status := .unconfirmed
    builds := #[{ selection, status := .unconfirmed, derivationPath := "/retry.drv"
                  publication := some ⟨"receiver", false, some "recheck pending"⟩ }] } }
  let cancelled := { retained with run := {
    id := 13, source := "cancelled revision", status := .cancelled
    evaluation := ⟨.succeeded, none⟩
    builds := #[{ selection, status := .cancelled, derivationPath := "/cancelled.drv" }] } }
  let calls ← IO.mkRef 0
  let submissions ← IO.mkRef (#[] : Array (String × String × Bool × Option String))
  let service : Hydra.Jobset.Service := {
    list := pure #[]
    read := fun _ name => do
      match name with
      | "absent" => return none
      | "error" => throw (IO.userError "private diagnostic")
      | _ => return some detail
    -- Return the old record even on another epoch or ID to test the gateway checks.
    run := fun _ _ _ id => do
      if id == 9 then return none
      if id == 10 then throw (IO.userError "private history diagnostic")
      if id == 11 then return some pending
      if id == 12 then return some uncertain
      if id == 13 then return some cancelled
      return some retained
    trigger := fun project name force id => do
      submissions.modify (·.push (project, name, force, id))
      if (project, name, force, id) == ("other", "publication", false, some "foreign") then
        return .registered 7 true none
      if (project, name) != (detail.project, detail.name) then return .unknown
      if !force then return .accepted 8 false
      if id.isNone then return .registered 7 true none
      if id != some "retry" then return .triggerConflict
      calls.modify (· + 1)
      if (← calls.get) == 1 then throw (IO.userError "private commit diagnostic")
      return .registered 7 true none }
  let diagnostics ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  IO.withStderr (.ofBuffer diagnostics) do
    let .unavailable ← Hydra.Web.Http.dispatch service .steps
      | throw (IO.userError "unsupported steps looked like an empty scope")
    let .observed #[] ← Hydra.Web.Http.dispatch { service with steps := pure #[] } .steps
      | throw (IO.userError "empty steps scope treated as unavailable")
  unless (← diagnostics.get).data == "Hydra jobset gateway [steps]: step observations unavailable\n".toUTF8 do
    throw (IO.userError "expected one shared jobset gateway diagnostic for the failed command")
  let status : Hydra.Jobset.Operations := {
    mode := .scheduled
    jobsets := #[]
    machines := #[{ role := .evaluation, name := "host" }, { role := .realization, name := "host" }] }
  let first ← IO.mkRef true
  let bound : Hydra.Jobset.RunHandle := ⟨some "71", 9⟩
  -- Wall timestamps can move backwards. A zero duration still differs
  -- from a missing sample or a regressing monotonic clock.
  let began : Hydra.Web.Jobsets.Stamp := ⟨some 110, 10⟩
  let timing := began.finish ⟨some 95, 17⟩
  unless timing == some (.finished 110 95 (some 7)) &&
      began.finish ⟨some 110, 10⟩ == some (.finished 110 110 (some 0)) &&
      began.finish ⟨some 115, 9⟩ == some (.finished 110 115 none) &&
      began.finish ⟨none, 11⟩ == began.start do
    throw (IO.userError "incorrect gateway timing observation")
  let page : Hydra.Jobset.JobPage := {
    job := ["a.b"]
    configured := #["dev"]
    history := ⟨"fixture", "publication", #[bound], 0, some bound, none⟩
    rows := #[⟨bound, #["out", "dev"], some {
      status := .running, evaluation := .succeeded, timing := some (.started 100),
      builds := #[{ output := "out", status := .succeeded, timing }]
    }⟩] }
  let names := (Array.range 20).map fun i => s!"out{i}"
  let accepts := fun (selected built : Array String) =>
    let builds := built.map fun output => (⟨output, .running, none⟩ : Hydra.Jobset.JobBuild)
    let row : Hydra.Jobset.JobRun := ⟨bound, selected, some ⟨.running,.succeeded,builds,none,none⟩⟩
    ({page with rows := #[row]}).valid none 1
  unless accepts names names.reverse && accepts names #[] && !accepts names (names.push "out0") &&
      !accepts (names.push "out0") #[] && !accepts names (names.pop.push "absent") do
    throw (IO.userError "wrong displayed job membership or duplicate check")
  let key : Hydra.Jobset.LogKey := ⟨"fixture", "publication", "71", 9, ⟨["a.b"], "out"⟩, none⟩
  let step := { key with step := some ⟨0, "/step.drv"⟩ }
  let log : Hydra.Jobset.BuildLog := ⟨step, "/step.drv", "", false, "fixture"⟩
  let requestAt := fun (port : UInt16) (path : String) (status : Nat) (expected : Json)
      (args : Array String) => do
    let raw ← IO.Process.run {
      cmd := curl.toString
      args := #["--disable", "--noproxy", "*", "--silent", "--show-error", "--max-time", "10",
        "--write-out", "%{http_code}", s!"http://127.0.0.1:{port}/api/v1/{path}"] ++ args }
    let actual ← IO.ofExcept (Json.parse (raw.dropEnd 3).toString)
    unless raw.endsWith (toString status) && actual == expected do
      throw (IO.userError s!"unexpected gateway response for {path} (expected {status}): {raw}")
  -- A mounted handler can still return no log or decline every restart.
  -- Check the advertised capabilities on a jobset with no latest run.
  for logs in [false, true] do
    for restarts in [false, true] do
      let gateway := { service with
        logReader := if logs then some (fun _ => pure none) else none
        restart := if restarts then some (fun _ _ _ _ => pure .conflict) else none }
      let .observed none ← Hydra.Web.Http.dispatch gateway (.log key)
        | throw (IO.userError "missing log treated as evidence")
      let .observed (some (_, flags)) ← Hydra.Web.Http.dispatch gateway (.read key.project key.name)
        | throw (IO.userError "missing detail")
      unless flags.logsEnabled == logs && flags.restartEnabled == restarts do
        throw (IO.userError "incorrect jobset capabilities")
      Hydra.Web.Http.withServer gateway 0 fun server => do
        let some (.v4 address) := server.localAddr | throw (IO.userError "fixture HTTP address unavailable")
        let request := requestAt address.port
        let row := if logs then (toJson detail).setObjVal! "logsEnabled" true else toJson detail
        let row := if restarts then row.setObjVal! "restartEnabled" true else row
        request "jobsets/fixture/publication" 200 (Json.mkObj [("jobset", row)]) #[]
        request "jobsets/fixture/publication/restart" 409
          (Json.mkObj [("error", toJson "restart conflicts with the retained request or available placements"),
            ("code", toJson "trigger_conflict")])
          #["--json", r#"{"triggerId":"retry","force":false,"epoch":"71","runId":9}"#]
  let service := { service with
    logReader := some fun request => pure <| request.step.map fun activity : Hydra.Jobset.LogStep =>
      if activity.ordinal == 2 then
        ⟨{ log with key := request }, .attempt ⟨"worker", "attempt-1", "build"⟩⟩
      else ⟨log, .derivation⟩
    jobPage := fun _ _ _ cursor limit => do
      unless limit == 1 do throw (IO.userError "changed page width")
      if cursor.isSome then return .expired
      return .page page
    operations := pure status
    steps := do
      unless ← first.swap false do throw (IO.userError "private steps diagnostic")
      return #[] }
  let catalog : Hydra.Jobset.Catalog := {
    source := .registry, scope := "17"
    runs := #[{ project := "fixture", name := "publication", handle := bound,
                attempt := some 0, evaluation := {}, builds := #[] }]
    next := some ⟨"17", 9⟩ }
  let tailPage := { catalog with runs := #[], next := none }
  -- The logical comparison treats scopes as exact opaque identities.
  -- The gateway additionally requires canonical v1 decimal tokens.
  let opaquePage := { catalog with scope := "east", next := some ⟨"east", 9⟩ }
  let compare := fun value query => (Hydra.Jobset.CatalogResult.page value).matchesQuery query
  let resume : Hydra.Jobset.CatalogQuery := ⟨some ⟨"east", 10⟩, 1⟩
  unless compare opaquePage resume && !opaquePage.valid resume &&
      !compare opaquePage ⟨some ⟨"East", 10⟩, 1⟩ &&
      !compare opaquePage ⟨some ⟨"east", 9⟩, 1⟩ &&
      !compare { opaquePage with next := some ⟨"East", 9⟩ } resume &&
      !compare { opaquePage with next := some ⟨"east", 8⟩ } resume &&
      !compare opaquePage ⟨none, 2⟩ do
    throw (IO.userError "catalog comparison changed the lifetime, order or continuation")
  let longest := "1111111111111111111111111111111111111111"
  let reads ← IO.mkRef 0
  let service := { service with catalog := fun query => do
    reads.modify (· + 1)
    match query.before with
    | none =>
      if query.limit == 1 then return .page catalog
      if query.limit == 2 then return .expired
      if query.limit == 3 then return .page { tailPage with scope := "east" }
      if query.limit == 4 then return .page { tailPage with scope := longest ++ "1" }
      if query.limit == 5 then return .page { tailPage with scope := longest }
      return .unsupported
    | some cursor =>
      if cursor.scope == "16" then return .expired
      if cursor.id == 10 || query.limit == 1 then return .page catalog
      if cursor.id == 9 then return .page tailPage
      throw (IO.userError "private catalog diagnostic") }
  Hydra.Web.Http.withServer service 0 fun server => do
    let some (.v4 address) := server.localAddr | throw (IO.userError "fixture HTTP address unavailable")
    let request := requestAt address.port
    let failure := Json.mkObj [("error", toJson "gateway request failed")]
    for path in ["operations", "steps"] do
      request path 405 (Json.mkObj [("error", toJson "expected GET")]) #["--request", "POST"]
    let fetch := fun (path : String) => request ("catalog/page/" ++ path)
    fetch "1/first" 200 (toJson catalog) #[]
    fetch "5/first" 200 (toJson { tailPage with scope := longest }) #[]
    fetch "default/9/17" 200 (toJson tailPage) #[]
    fetch "1/9/16" 404 (Json.mkObj [("error", toJson "catalog cursor expired"),
      ("code", toJson "expired_catalog")]) #[]
    fetch "default/first" 501 (Json.mkObj [("error", toJson "catalog unavailable here"),
      ("code", toJson "unsupported_catalog")]) #[]
    -- Expiring a first request, crossing scopes or repeating the boundary
    -- cannot be reported as an empty page or an expired continuation.
    for path in ["2/first", "3/first", "4/first", "1/10/18", "1/9/17", "2/8/17"] do fetch path 500 failure #[]
    let before ← reads.get
    for path in ["0/first", "257/first", "1/09/17", "1/9/017", "1/9/%65ast",
        "1/9/0", "1/9/" ++ longest ++ "1"] do
      fetch path 400 (Json.mkObj [("error", toJson "invalid catalog request"),
        ("code", toJson "invalid_catalog")]) #[]
    fetch "1/first" 405 (Json.mkObj [("error", toJson "expected GET")]) #["--request", "POST"]
    unless before == 11 && (← reads.get) == before do
      throw (IO.userError "unexpected catalog request count")
    request "operations" 200 (Json.mkObj [("operations", toJson status)]) #[]
    request "steps" 200 (Json.mkObj [("steps", Json.arr #[])]) #[]
    request "steps" 500 failure #[]
    let check := fun (path : String) => request s!"jobsets/{path}"
    check "fixture/publication" 200
      (Json.mkObj [("jobset", (toJson detail).setObjVal! "logsEnabled" true)]) #[]
    let logs := "fixture/publication/logs/71/9/%7B%22name%22%3A%5B%22a.b%22%5D%2C%22output%22%3A%22out%22"
    let activity := fun (i : Nat) => logs ++ "%7D/%7B%22ordinal%22%3A" ++ toString i ++
      "%2C%22subject%22%3A%22%2Fstep.drv%22%7D"
    check (logs ++ "%7D") 404
      (Json.mkObj [("error", toJson "unknown log"), ("code", toJson "unknown_log")]) #[]
    check (activity 0) 200 (Json.mkObj [("log", toJson log), ("logScope", toJson "derivation")]) #[]
    check (activity 1) 500 failure #[]
    check (activity 2) 500 failure #[]
    check (activity 0) 405 (Json.mkObj [("error", toJson "expected GET")]) #["--request", "POST"]
    check (logs ++ "%2C%22step%22%3A0%7D") 400
      (Json.mkObj [("error", toJson "invalid log request"), ("code", toJson "invalid_log")]) #[]
    let jobs := "fixture/publication/jobs/"
    let dotted := jobs ++ "%5B%22a.b%22%5D/page/1/"
    check (dotted ++ "first") 200 (toJson page) #[]
    -- A response for ["a.b"] cannot answer ["a", "b"].
    check (jobs ++ "%5B%22a%22%2C%22b%22%5D/page/1/first") 500 failure #[]
    check (dotted ++ "8/9/71") 404 (Json.mkObj [("error", toJson "history cursor expired"),
      ("code", toJson "expired_history")]) #[]
    let missing := Json.mkObj [("error", toJson "unknown jobset"), ("code", toJson "unknown_jobset")]
    check "fixture/absent" 404 missing #[]
    check "fixture/absent/trigger" 404 missing #["--json", "{\"force\":false}"]
    check "fixture/error" 500 failure #[]
    check "other/publication" 500 failure #[]
    check "fixture/other" 500 failure #[]
    let trigger := check "fixture/publication/trigger"
    trigger 500 failure #["--json", "{\"force\":true}"]
    submissions.set #[]
    trigger 400 (Json.mkObj [("error", toJson "expected a nonblank triggerId string"),
      ("code", toJson "invalid_trigger_id")]) #["--json", "{\"force\":true,\"triggerId\":\" \"}"]
    trigger 400 (Json.mkObj [("error", toJson "use the restart route for a parent run"),
      ("code", toJson "invalid_run")]) #["--json", r#"{"triggerId":"retry","force":true,"runId":null}"#]
    unless (← submissions.get).isEmpty do throw (IO.userError "invalid body reached the service")
    let identified := #["--json", "{\"force\":true,\"triggerId\":\"retry\"}"]
    trigger 500 failure identified
    unless (← calls.get) == 1 do throw (IO.userError "missing or repeated trigger after reply loss")
    let replay := Json.mkObj [("accepted", toJson true), ("runId", toJson 7),
      ("durable", toJson true), ("replayed", toJson true)]
    -- The retry uses the other JSON member order. The same response can
    -- also follow a different scope, token and force.
    trigger 202 replay #["--json", r#"{"triggerId":"retry","force":true}"#]
    let encoded := "%7B%22name%22%3A%5B%22build%22%5D%2C%22output%22%3A%22out%22"
    let inputs := fun path => check ("fixture/publication/inputs/" ++ path)
    let get := fun path => inputs (path ++ "/" ++ encoded ++ "%7D")
    get "71/7" 200 (Json.mkObj [("inputs", toJson declared)]) #[]
    get "71/12" 200 (Json.mkObj [("inputs", .null)]) #[]
    get "71/11" 404 (Json.mkObj [("error", toJson "unknown build"), ("code", toJson "unknown_build")]) #[]
    get "71/9" 404 (Json.mkObj [("error", toJson "unknown run"), ("code", toJson "unknown_run")]) #[]
    get "72/7" 500 failure #[]
    get "71/8" 500 failure #[]
    get "71/7" 405 (Json.mkObj [("error", toJson "expected GET")]) #["--request", "POST"]
    let invalid := Json.mkObj [("error", toJson "invalid input request"), ("code", toJson "invalid_inputs")]
    get "71/07" 400 invalid #[]
    inputs ("71/7/" ++ encoded ++ "%2C%22step%22%3A0%7D") 400 invalid #[]
    let history := fun suffix => check ("fixture/publication/runs/" ++ suffix)
    for row in [retained, pending, uncertain, cancelled] do
      history s!"71/{row.run.id}" 200 ((toJson row).setObjVal! "logsEnabled" true) #[]
    for suffix in ["72/7", "71/8", "71/10"] do history suffix 500 failure #[]
    history "71/9" 404 (Json.mkObj [("error", toJson "unknown run"), ("code", toJson "unknown_run")]) #[]
    history "71/07" 400 (Json.mkObj [("error", toJson "expected a nonblank epoch and canonical run ID"),
      ("code", toJson "invalid_run")]) #[]
    history "71/bad" 400 (Json.mkObj [("error", toJson "expected a decimal run ID"),
      ("code", toJson "invalid_run")]) #[]
    check "other/publication/trigger" 202 replay #["--json", r#"{"force":false,"triggerId":"foreign"}"#]
    check "other/publication/runs/71/7" 500 failure #[]
    let original := ("fixture", "publication", true, some "retry")
    unless (← submissions.get) == #[original, original, ("other", "publication", false, some "foreign")] do
      throw (IO.userError "trigger reply lost its originating request")
    unless (← calls.get) == 2 do throw (IO.userError "expected one caller retry")
    trigger 202 (Json.mkObj [("accepted", toJson true), ("runId", toJson 8), ("reused", toJson false)])
      #["--json", "{\"force\":false}"]

open Hydra.Web.Jobsets Hydra.Web.Http

-- Merely configuring a machine gives no evidence that the tools can run.
-- Only calls from this direct pool contribute to its live counter.
private def checkOperations : IO Unit := do
  let config : Hydra.Web.Jobsets.Config := {
    tools := ⟨"/missing/iets", "/missing/nix", "/missing/nix-store", "private", "/nix/store"⟩
    jobsets := #[⟨"fixture", "build", true, "private", #[], #[⟨["job"], "out"⟩]⟩] }
  let plain ← (← openService config).operations
  unless plain.mode == .local && plain.topology == some ⟨.tool, .store, .direct⟩ &&
      plain.machines.isEmpty && !(toJson plain).compress.contains "private" do
    throw (IO.userError "configured tools became executors")
  let custom ← (← openWith config.jobsets config.tools.runtime).operations
  unless custom.topology.isNone && custom.machines.isEmpty do
    throw (IO.userError "inferred execution paths for an unreported runtime")
  let roster := { config with workers := some #[⟨"builder", "private", #["linux"], 2⟩] }
  if (← config.runtime).retainInputs || !(← ({ config with localBuildInputs := true }).runtime).retainInputs ||
      (← ({ roster with localBuildInputs := true }).runtime).retainInputs then
    throw (IO.userError "input retention escaped its configured scope")
  if config.progressDispatch.isSome || ({ config with localBuildProgress := true }).progressDispatch.isNone ||
      ({ roster with localBuildProgress := true }).progressDispatch.isSome then
    throw (IO.userError "live observations escaped the opted-in direct store")
  let direct ← openService roster
  let pool ← direct.operations
  unless pool.topology == some ⟨.tool, .pool, .reference⟩ && pool.machines ==
      #[{ role := .realization, name := "builder", systems := #["linux"], slots := some 2, inUse := some 0 }] &&
      pool.evaluationSlots.isNone && pool.realizationSlots.isNone &&
      toJson pool.jobsets == toJson (← direct.list) && !(toJson pool).compress.contains "private" do
    throw (IO.userError "misreported direct worker configuration or activity")
  let supplied ← roster.runtime (planner := some fun _ => throw (IO.userError "unexpected advice request"))
  let observed ← (← openWith roster.jobsets supplied).operations
  unless observed.topology == some ⟨.tool, .pool, .advisory⟩ && observed.machines == pool.machines do
    throw (IO.userError "confused supplied placement advice with worker inventory")

-- The split controller must reject an implicit writer or an omitted admission
-- authority before opening either pool. Parse the actual gateway settings.
private def checkHeadless (durable : DurableService) : IO Unit := do
  let settings ← IO.ofExcept (Json.parse r#"{
    "registry":{"backend":"postgres","postgres":{"service":"writer","serviceFile":"/service"}},
    "evaluator":{"authority":"journal","host":"127.0.0.1","port":1,"iets":"/iets"},
    "evaluationAdmission":{"pool":"evaluation","slots":1},
    "reservations":{"pool":"realization","slots":1},
    "realizationWorker":{"name":"worker","host":"127.0.0.1","port":2,"profiles":[
      {"key":"job","derivationPath":"/drv","outputName":"out","outputPath":"/out"}]}
  }"#)
  let parse := fromJson? (α := RemoteConfig)
  let legacy ← IO.ofExcept (parse settings)
  let flag := "headlessReconciliation"
  let active ← IO.ofExcept (parse (settings.setObjVal! flag (toJson true)))
  IO.ofExcept active.checkHeadless
  let policy := "plannedRealization"
  let planned ← IO.ofExcept (parse ((settings.setObjVal! flag (toJson true)).setObjVal! policy (toJson true)))
  IO.ofExcept planned.checkHeadless
  unless planned.plannedRealization && !active.plannedRealization do
    throw (IO.userError "lost the explicit realization policy")
  for bad in [Json.null, toJson "true"] do
    if (parse (settings.setObjVal! policy bad)).isOk then
      throw (IO.userError "accepted a malformed realization policy")
  let config : Hydra.Web.Jobsets.Config := {
    tools := ⟨"/iets", "/nix", "/nix-store", "daemon", "/nix/store"⟩
    jobsets := #[⟨"fixture", "build", true, "current", #[], #[⟨["job"], "out"⟩]⟩] }
  let endpoint ← IO.ofExcept (fromJson? (α := Hydra.Scheduler.RemotePlanner)
    (Json.mkObj [("host", toJson "127.0.0.1"), ("port", toJson 3)]))
  let controller := { config with realizationPlanner := some endpoint }
  let advisor : NativeAdmission.Planner := fun _ => pure (.error "unexpected planner call")
  let reject := fun (reason : String) (start : IO Unit) => do
    let .error cause ← start.toBaseIO | throw (IO.userError "accepted mismatched role")
    unless cause.toString.contains reason do throw cause
  reject "requires headlessReconciliation" <|
    IO.ofExcept (parse (settings.setObjVal! policy (toJson true)) *> .ok ())
  reject "only on the planned --reconcile" <|
    withRemoteService controller planned (fun _ => pure ())
  for (mode, file, callback) in [(planned, config, none), (planned, controller, none),
      (planned, config, some advisor), (active, controller, some advisor)] do
    reject "enabled together" (withReconciliation file mode (pure ()) callback)
  if (parse (settings.setObjVal! flag (toJson "true"))).isOk then
    throw (IO.userError "accepted a malformed reconciliation mode")
  let registry ← IO.ofExcept (Json.parse r#"{
    "backend":"postgres","postgresRoute":{"scope":"scope",
      "postgres":{"service":"routes","serviceFile":"/service","systemId":11,"database":"routes","dataSystemId":12},
      "writers":[{"writer":"primary","service":"data","serviceFile":"/service"}]}}"#)
  let split ← IO.ofExcept (parse ((settings.setObjVal! flag (toJson true)).setObjVal! "registry" registry))
  IO.ofExcept split.checkHeadless
  let .postgres _ (.routed route) := split.registry
    | throw (IO.userError "lost the routed headless registry")
  let some authority := route.postgres | throw (IO.userError "lost the route authority")
  let resolve := fun external => { route with postgres := some external }.resolve "/psql" "unused"
  let pin := NativeWorker.Policy.postgresBinding .headless "worker".toUTF8
  let target ← resolve authority
  let original := pin (some target)
  unless pin none == NativeWorker.Policy.binding .headless "worker".toUTF8 &&
      NativeWorker.Policy.postgresBinding .direct "worker".toUTF8 (some target) == "worker".toUTF8 do
    throw (IO.userError "changed the previous PostgreSQL policy bytes")
  for changed in [{ authority with systemId := 13 }, { authority with database := "other" },
      { authority with dataSystemId := 13 }] do
    if pin (some (← resolve changed)) == original then
      throw (IO.userError "routed headless policy ignored a changed authority")
  reject "independent of the data writer" (discard <| resolve { authority with dataSystemId := 11 })
  let (true, some fixed) := (split.headlessReconciliation, split.realizationWorker)
    | throw (IO.userError "lost the split headless mode")
  unless active.headlessReconciliation do throw (IO.userError "lost the active headless mode")
  let dynamic : NativeWorker.Config := { fixed with scope := .dynamic ⟨"key", "local", "local", #["linux"]⟩ none }
  let retained : NativeWorker.Config :=
    { fixed with scope := .dynamic ⟨"key", "local", "local", #["linux"]⟩ (some ⟨"local", "receiver", "local", "/roots", 81⟩) }
  let replaceWorker := fun (c : RemoteConfig) worker =>
    IO.ofExcept <| RemoteConfig.check { c.toRemoteOptions with realizationWorker := some worker }
  let published ← replaceWorker split retained
  IO.ofExcept published.checkHeadless
  IO.ofExcept (← replaceWorker active dynamic).checkHeadless
  -- Invalid NativeWorker.Config combinations are now rejected at JSON decode time (unrepresentable in Lean types).
  let fixedJson := toJson fixed
  let retJson := toJson retained
  let retPub ← IO.ofExcept (retJson.getObjVal? "publication")
  for badWorker in [
      retJson.setObjVal! "profiles" (toJson fixed.profiles),
      fixedJson.setObjVal! "publication" retPub,
      retJson.setObjVal! "movableEndpoint" (toJson true),
      retJson.setObjVal! "previousEndpoint" (Json.mkObj [("host", toJson "127.0.0.1"), ("port", toJson 4)])] do
    if (fromJson? (α := NativeWorker.Config) badWorker).isOk then
      throw (IO.userError "accepted an invalid NativeWorker.Config JSON combination")
  let useRegistry := fun (c : RemoteConfig) registry => IO.ofExcept (RemoteConfig.check { c.toRemoteOptions with registry })
  for invalid in [
      ← IO.ofExcept (RemoteConfig.check { published.toRemoteOptions with plannedRealization := true }),
      ← IO.ofExcept (RemoteConfig.check { published.toRemoteOptions with
        headlessReconciliation := false, evaluationAdmission := none }),
      ← useRegistry published (.postgres none (.routed { route with postgres := none, database := some "/route" })),
      ← IO.ofExcept (RemoteConfig.check { split.toRemoteOptions with plannedRealization := true }),
      ← replaceWorker split dynamic,
      ← useRegistry split (.postgres none (.routed { route with database := some "/route" })),
      ← useRegistry split (.postgres none (.routed { route with postgres := none, database := some "/route" }))] do
    if invalid.checkHeadless.isOk then throw (IO.userError "accepted an unsupported split route")
  let routed : Hydra.Agent.RecoveryPostgres.Routing.Config :=
    { database := some "/route", scope := "scope", writers := #[] }
  IO.ofExcept (← useRegistry planned (.sqlite "/local" none)).checkHeadless
  for config in [legacy, ← useRegistry active (.postgres none .unspecified),
      ← useRegistry active (.postgres none (.routed routed))] do
    if config.checkHeadless.isOk then
      throw (IO.userError "accepted an incomplete split controller")

  for (mode, expected) in [(active, #[]), (split, #[]), (published, #[]),
      (planned, #[]), (legacy, #["poll", "wake"])] do
    let events ← IO.mkRef (#[] : Array String)
    let wake := fun (_ : DurableReceipt) => do
      events.modify (·.push "wake")
      return true
    let poll := fun (use : IO Unit) => events.modify (·.push "poll") *> use
    mode.withGateway durable (pure #[]) (fun _ _ => pure none) wake poll fun gateway => do
      let .registered 8 true _ ← gateway.trigger "fixture" "build" true (some " key ")
        | throw (IO.userError "reconciliation mode changed registration replay")
    unless (← events.get) == expected do
      throw (IO.userError "gateway used the wrong reconciliation callbacks")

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
  let .error narrow ← (make { registry with pageCeiling := some ⟨1, by decide⟩ }).toBaseIO
    | throw (IO.userError "opened a gateway over a one-row registry")
  unless narrow.toString.contains "history page width" do throw narrow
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
  let .observed (.registered 7 true _) ← dispatch raced (request false)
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
    | false, .observed (.registered 8 false _) | true, .unavailable => pure ()
    | _, _ => throw (IO.userError "unexpected first registration response")
    let .observed (.registered 8 true _) ← dispatch retry (request true)
      | throw (IO.userError "did not recover the saved registration")
    let .observed .triggerConflict ← dispatch retry (request false)
      | throw (IO.userError "changed force replayed")
    let observed ← wakes.get
    unless observed.size == (if cut then 1 else 2) && observed.all (fun r =>
        some r == observed[0]? && r.scope == ("fixture","build") && r.triggerId == " key " &&
        r.force && r.binding.source == "current") do
      throw (IO.userError "wrong recovery receipt")
    if cut then
      checkHeadless reopened
      -- The same unavailable response can lead to a different retry if
      -- the error reporter forgets the in-memory registry row.
      saved.set none
      wakes.set #[]
      let .unavailable ← Hydra.Protocol.JobsetGateway.handle original (fun _ => saved.set none) (request true)
        | throw (IO.userError "expected the same unavailable response")
      let .observed .unknown ← dispatch retry (request true)
        | throw (IO.userError "replayed a forgotten registration")
      unless (← wakes.get).isEmpty do throw (IO.userError "unexpected recovery wake")
  -- Equal decoded force does not suffice when the stored bytes differ.
  saved.set (some { old with request := " true ".toUTF8 })
  wakes.set #[]
  let some decoded ← reopened.lookup ("fixture","build") " key "
    | throw (IO.userError "expected decodable row")
  let .observed .triggerConflict ← dispatch retry (request true)
    | throw (IO.userError "stored byte mismatch did not conflict")
  unless decoded.force && (← wakes.get).isEmpty do throw (IO.userError "wrong conflict or wake")

-- Preserve named enrollment across a changed placement and a racing Ensure.
private def checkEnrollment : IO Unit := do
  let placement : Hydra.Controller.EvaluationEnrollment.Placement := ⟨"owner", 17, 7, #[⟨"eval", 1⟩]⟩
  let config : NamedQueue.Config := {
    ledger := "/unused", pool := "queue", resourceLimits := #[⟨"eval", 1⟩]
    evaluation := .single placement }
  let producer : ProducerBinding := {
    profile := "jobs", journalSource := "{}".toUTF8, authority := some "evaluator"
    historyEpoch := some "213"
    operation := some "12345678901234567890123456789012".toUTF8 }
  let job : Jobset := ⟨"demo", "one", true, "source", #[], #[⟨["job"], "out"⟩]⟩
  let saved ← IO.mkRef (none : Option (Hydra.Controller.JobsetRunRegistry.Run ByteArray ByteArray))
  let registry : Hydra.Controller.JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray := {
    ensure := fun _ _ req candidate => do
      let run := ⟨req, candidate, ⟨4, 0⟩⟩
      saved.set (some run)
      return .accepted run
    lookup := fun _ _ => saved.get
    latest := fun _ => pure none
    inventory := fun _ => pure #[] }
  let base ← openDurable #[job] registry fun _ => pure producer
  let register := fun (service : DurableService) => service.register ("demo", "one") "x" false
  let .error _ ← (register (base.withField "source" .null fun _ => pure ())).toBaseIO
    | throw (IO.userError "allowed replacement of original source")
  let .none ← saved.get | throw (IO.userError "conflicting field reached Ensure")
  let .accepted receipt false ← register (NamedQueue.enroll config base)
    | throw (IO.userError "fresh enrollment rejected")
  let some row ← saved.get | throw (IO.userError "no committed enrollment")
  let expected := (toJson receipt.binding).setObjVal! "evaluationPlacement" (toJson placement)
  unless row.binding == expected.compress.toUTF8 do throw (IO.userError "enrollment bytes differ")
  -- Reopen after changing the configured source and outputs. A seek at a
  -- gap also returns row 4, but only its exact handle may observe it.
  let updated := { job with source := "new", selections := #[⟨["other"], "dev"⟩] }
  let old := { receipt.binding with producer := { producer with historyEpoch := none } }
  let legacy := { row with attempt := ⟨2,0⟩, binding := (toJson old).compress.toUTF8 }
  let reopened ← openDurable #[updated] {
    ensure := registry.ensure, lookup := registry.lookup
    latest := fun _ => pure (some ("x".toUTF8, row))
    inventory := fun _ => pure #[("x".toUTF8, row), ("legacy".toUTF8, legacy)] }
    fun _ => throw (IO.userError "historical read resolved current inputs")
  let some history ← reopened.history #[updated] "demo" "one"
    | throw (IO.userError "missing history")
  unless history.runs == #[⟨none, 2⟩, ⟨some "213", 4⟩] do throw (IO.userError "wrong run handles")
  let .page start ← reopened.historyPage #[updated] "demo" "one" none 1
    | throw (IO.userError "missing first page")
  let some cursor := start.next | throw (IO.userError "missing history continuation")
  -- The next query can see newer rows. Only the original cut is eligible.
  let newProducer := { producer with historyEpoch := some "215", operation := some (← IO.getRandomBytes 32) }
  let late := { row with attempt := ⟨5,0⟩, binding := (toJson { old with producer := newProducer }).compress.toUTF8 }
  let extended ← openDurable #[updated] { registry with
    inventory := fun _ => throw (IO.userError "paged through full inventory")
    page := fun _ after limit => do
      let rows := #[("legacy".toUTF8, legacy), ("x".toUTF8, row), ("y".toUTF8, late)]
      return (rows.filter (·.2.attempt.invocation > after)).take limit }
    fun _ => throw (IO.userError "paged through current inputs")
  let .page last ← extended.historyPage #[updated] "demo" "one" (some cursor) 2
    | throw (IO.userError "lost history continuation")
  unless start.runs ++ last.runs == history.runs && last.next.isNone do
    throw (IO.userError "history moved after a fresh registration")
  let stale := { cursor with through := { cursor.through with epoch := some "214" } }
  let .expired ← extended.historyPage #[updated] "demo" "one" (some stale) 2
    | throw (IO.userError "accepted replacement history")
  let .page prior ← extended.jobPage #[updated] "demo" "one" ["job"] (some cursor) 2
    | throw (IO.userError "lost retained job page")
  unless prior.valid (some cursor) 2 && prior.configured.isEmpty &&
      prior.rows == #[⟨⟨some "213", 4⟩, #["out"], none⟩] do
    throw (IO.userError "job history used current selections or inferred a build from registration")
  let .expired ← extended.jobPage #[updated] "demo" "one" ["job"] (some stale) 2
    | throw (IO.userError "resumed a job page across a replaced bound")
  let read := reopened.readHistory #[updated] (fun r =>
    pure ⟨{ id := r.attempt.invocation.toNat, source := r.binding.source }, rfl, rfl⟩)
  for (epoch, id) in [("213", 2), ("213", 3), ("214", 4), ("213", UInt64.size + 4)] do
    unless (← read "demo" "one" epoch id).isNone do throw (IO.userError "resolved stale handle")
  let some shown ← read "demo" "one" "213" 4 | throw (IO.userError "lost registered run")
  unless shown.run.source == job.source && shown.selections == job.selections do
    throw (IO.userError "changed registered inputs")
  let changed := { config with evaluation := .single { placement with operation := 999 } }
  let raced ← openDurable #[job] { registry with
      lookup := fun _ _ => pure none
      ensure := fun _ _ _ _ => pure (.replayed row) } fun _ => pure producer
  for service in [base, raced] do
    let .accepted replay true ← register (NamedQueue.enroll changed service)
      | throw (IO.userError "lost original placement")
    unless replay == receipt do throw (IO.userError "changed enrollment receipt")
  let wrong ← openDurable #[job] { registry with
      lookup := fun _ _ => pure none
      ensure := fun _ _ _ _ => pure (.accepted row) } fun _ => pure producer
  let .error _ ← (register (NamedQueue.enroll changed wrong)).toBaseIO
    | throw (IO.userError "fresh acceptance replaced submitted placement")

-- A worker can report a path even when the evaluator's declaration is
-- missing or ambiguous. Such a reply leaves the selected work unconfirmed.
private def checkDirect : IO Unit := do
  let base := "00000000000000000000000000000000-job.drv"
  let drv := "/nix/store/" ++ base
  let path := "/nix/store/11111111111111111111111111111111-job"
  let doc : Hydra.Evaluator.DerivationJson.Document :=
    ⟨#[(base, ⟨"x86_64-linux", #[("out", .deferred)], #[], #[]⟩)]⟩
  let report := Json.arr #[Json.mkObj [("drvPath", .str drv), ("outputs", Json.mkObj [("out", .str path)])]]
  let bundle ← IO.ofExcept (Hydra.Store.Realization.observeBuild ⟨"nix-store", "worker"⟩
    "/nix/store" doc drv report.compress)
  let runtime : Runtime := {
    evaluate := fun _ => ⟨fun (r, _) => (r.name, r.result), fun _ => pure (.ok ())⟩
    dispatch := fun _ _ => pure (.ok bundle)
    workerName := fun b => some b.client.store }
  let admit := fun outputs => (⟨⟨1, "source", #[]⟩, ⟨["job"], "out"⟩, ⟨drv, outputs⟩⟩ : Admission)
  let known := ("out", some path)
  let stale := ("out", some "/nix/store/22222222222222222222222222222222-other")
  let other : String × Option String := ("dev", none)
  for outputs in [#[known], #[("out", none)], #[other, known]] do
    let .ok r ← runtime.observeBundle (admit outputs) | throw (IO.userError "matching output rejected")
    let read := fun history source => directBuild ⟨["job"], "out"⟩ ⟨drv, outputs⟩ history false
      (some (.ok r.result)) source
    let success := read (.terminal .succeeded)
    for source in [DirectResult.ordinary, .shared (some r.result)] do
      let stopped := read (.terminal .cancelled) source
      let failed := read (.terminal .failed) source
      unless stopped.status == .cancelled && (toJson stopped.status) == .str "cancelled" &&
          stopped.outputPath.isNone && stopped.worker.isNone && stopped.publication.isNone &&
          failed.status == .failed && failed.outputPath.isNone && (read .unknown source).status == .pending do
        throw (IO.userError "direct history confused cancellation, failure or uncertainty")
      let other := { stopped.selection with name := ["other"] }
      let overall := fun status => (verdict #[stopped.selection, other] ⟨.succeeded, none⟩
        #[stopped, {stopped with selection := other, status}] .accounted).1
      unless overall .succeeded == .cancelled && overall .cancelled == .cancelled &&
          overall .failed == .failed && overall .unconfirmed == .pending &&
          overall .pending == .pending && overall .running == .pending do
        throw (IO.userError "cancellation obscured a sibling outcome")
    let ordinary := success .ordinary
    let noLocal := directBuild ⟨["job"], "out"⟩ ⟨drv, outputs⟩ (.terminal .succeeded) false none .ordinary
    let missing := success (.shared none)
    let winner := success (.shared (some ⟨path, some "other"⟩))
    unless ordinary.outputPath == some path && ordinary.worker == some "worker" &&
        noLocal.outputPath.isNone && noLocal.worker.isNone &&
        missing.status == .succeeded && missing.outputPath.isNone && missing.worker.isNone &&
        winner.outputPath == some path && winner.worker == some "other" &&
        (read .pending .ordinary).outputPath.isNone &&
        (read .pending (.shared (some r.result))).outputPath.isNone do
      throw (IO.userError "incorrect source for direct history")
    let unavailable : Hydra.Jobset.Publication × Option String := (⟨"prod", false, none⟩, none)
    let absent := success (.native none none)
    let observed := success (.native (some ⟨path, some "native"⟩) none)
    unless absent.outputPath.isNone && absent.worker.isNone &&
        (success (.native (some r.result) (some unavailable))).outputPath.isNone &&
        observed.outputPath == some path && observed.worker == some "native" do
      throw (IO.userError "native history used a cached result")
    let retained := success (.retained (some (⟨"prod", true, none⟩, some path)))
    unless (success (.retained none)).outputPath.isNone &&
        (success (.retained (some unavailable))).outputPath.isNone &&
        retained.outputPath == some path do
      throw (IO.userError "retained path did not follow the publication observation")
  let conflict := directBuild ⟨["job"], "out"⟩ ⟨drv, #[known]⟩ (.terminal .succeeded) false
    (some (.ok ⟨path, some "worker"⟩)) (.shared (some ⟨path ++ "-other", some "other"⟩))
  unless conflict.outputPath.isNone && conflict.worker.isNone do
    throw (IO.userError "replaced a conflicting winner with a local result")
  for outputs in [#[], #[other], #[stale], #[known, known], #[known, stale]] do
    let .error (.unconfirmed _) ← runtime.observeBundle (admit outputs)
      | throw (IO.userError s!"wrong outcome for declarations {repr outputs}")
    let result : Realized := ⟨path, some "worker"⟩
    for source in [DirectResult.ordinary, .shared (some result)] do
      let shown := directBuild ⟨["job"], "out"⟩ ⟨drv, outputs⟩ (.terminal .succeeded) false
        (some (.ok result)) source
      unless shown.outputPath.isNone && shown.worker.isNone do
        throw (IO.userError "displayed a conflicting historical output")

-- Seed this test's private log directory. Only nix-store reads it.
private def checkLogs (nixStore root : System.FilePath) : IO Unit := do
  let store := root / "store"
  let folder := root / "log" / "drvs" / "00"
  IO.FS.createDirAll folder
  let name := "000000000000000000000000000000-fixture.drv"
  let drv := (store / ("00" ++ name)).toString
  let read ← Hydra.Store.Nix.openLogReader nixStore "local" store
  unless !(← (Hydra.Store.Nix.openLogReader nixStore "ssh://invalid" store).toBaseIO).isOk &&
      (← read drv).isNone do
    throw (IO.userError "accepted remote store or absent log")
  let file := folder / name
  for value in ["", "first\n", "replacement\n"] do
    IO.FS.writeFile file value
    let some log ← read drv | throw (IO.userError "missing local Nix log")
    unless log.text == value && !log.truncated do throw (IO.userError "wrong local Nix log")
  unless (← read ((store / "." / ("00" ++ name)).toString)).isNone do
    throw (IO.userError "accepted a noncanonical log path")
  -- Cut inside the first scalar and preserve the last line.
  let tail := String.ofList (List.replicate 65530 'x') ++ "end\n"
  IO.FS.writeFile file ("€" ++ tail)
  unless (← read drv).any (fun log => log.truncated && log.text == tail) do
    throw (IO.userError "wrong UTF-8 log tail")
  IO.FS.writeBinFile file ⟨#[65, 255, 66]⟩
  unless (← read drv).isNone do throw (IO.userError "invalid UTF-8 log appeared as text")

-- Even a second selected output of the same derivation has its own trace.
open Hydra.Jobset in
#guard Id.run do
  let b : Build := { selection := ⟨["child"], "out"⟩, derivationPath := "same", status := .running }
  let run : Run := { id := 1, source := "source", builds := #[b,
    { b with selection.output := "dev" }, { b with status := .succeeded }] }
  let next := stepSnapshot 1 b.selection "same" (some #[]) run
  return next.builds.map (·.activities) == #[some #[], none, none]

-- Hold the pipe open across both reads. Invalidate the second run's trace
-- after its timed stop by reusing an activity ID.
private def checkLiveSteps (job : Jobset) (runtime : Runtime) (drv start noise : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let calls ← IO.mkRef (0 : Nat)
    let events ← IO.mkRef (#[] : Array (Option (Array Bool)))
    let stale ← IO.mkRef (none : Option Hydra.Store.Realization.Progress)
    let outputs ← IO.mkRef (#[] : Array (UInt32 × String × String))
    let reads ← IO.mkRef false
    let dispatch : ProgressDispatch := fun publish observer _ => do
      let some observe := observer | throw (IO.userError "missing final observer")
      let n ← calls.modifyGet fun n => (n, n + 1)
      if n == 0 then stale.set (some publish)
      let script := r#"
        printf '%s\n' "$2" "$7" "$3" "$4" >&2
        count=0
        while ! test -f "$1"; do
          count=$((count+1))
          test "$count" -lt 1000 || exit 4
          sleep 0.01
        done
        printf '%s\n' "$5" "$5" >&2
        if test "$6" = 1; then printf '%s\n' "$3" >&2; fi
        printf report
        exit 3
      "#
      let command : IO.Process.SpawnArgs := { cmd := "sh", args := #["-c", script, "progress",
        (dir / toString n).toString, r#"@nix {"action":"start","id":2,"type":102}"#, start, noise,
        r#"@nix {"action":"stop","id":9007199254740992}"#, toString n,
        r#"@nix {"action":"start","id":3,"type":102}"#] }
      let result ← Hydra.Agent.NixActivities.output command "/nix/store" observe (some fun rows => do
        publish rows
        events.modify (·.push (rows.map fun trace => trace.map (·.closed))))
      outputs.modify (·.push (result.exitCode, result.stdout, result.stderr))
      throw (IO.userError "lost dispatch reply")
    let service ← openWith #[job] runtime (some fun _ => do reads.set true; return some ⟨"", false⟩)
      (some dispatch)
    for n in [:2] do
      events.set #[]
      let .accepted id false ← service.trigger job.project job.name false none
        | throw (IO.userError "expected fresh local invocation")
      let #[entry] ← service.list | throw (IO.userError "missing local summary")
      let some epoch := entry.epoch | throw (IO.userError "missing invocation scope")
      let lookup := service.run job.project job.name epoch id
      try
        for _ in [:500] do
          if (← events.get).size ≥ 2 then break
          IO.sleep 10
        if n == 1 then
          let some old ← stale.get | throw (IO.userError "missing old sink")
          old none
        let some detail ← lookup | throw (IO.userError "missing active run")
        let #[b] := detail.run.builds | throw (IO.userError "missing active build")
        let #[step] ← service.steps | throw (IO.userError "missing active steps")
        let some #[row] := step.builds | throw (IO.userError "missing active steps row")
        let some #[a] := b.activities | throw (IO.userError "missing provisional activity")
        unless b.status == .running && a.subject == drv && !a.closed && a.observedElapsedMs.isNone &&
            step.runId == some id && step.epoch == some epoch && row.selection == b.selection &&
            row.activities == b.activities && (← outputs.get).size == n do
          throw (IO.userError "wrong provisional activity or premature completion")
        let key : Hydra.Jobset.LogKey := ⟨job.project, job.name, epoch, id, b.selection, some ⟨0, drv⟩⟩
        unless (← service.log key).isNone && !(← reads.get) do
          throw (IO.userError "provisional activity authorized a log read")
      finally
        IO.FS.writeFile (dir / toString n) ""
      for _ in [:500] do
        if let some detail ← lookup then
          if detail.run.status != .running then break
        IO.sleep 10
      if let some old ← stale.get then old none
      let some detail ← lookup | throw (IO.userError "missing settled run")
      let #[b] := detail.run.builds | throw (IO.userError "missing settled build")
      let expected := #[some #[], some #[false], some #[true]]
      unless detail.run.status == .unconfirmed && b.status == .unconfirmed &&
          (← events.get) == (if n == 0 then expected else expected.push none) &&
          (← outputs.get)[n]? == some (3, "report", "") do
        throw (IO.userError "wrong event sequence, client result or settlement")
      if n == 0 then
        let some #[a] := b.activities | throw (IO.userError "lost final observation")
        unless a.closed && a.observedElapsedMs.isSome do throw (IO.userError "missing timed stop")
      else if b.activities.isSome then throw (IO.userError "invalid suffix retained a prefix")

-- Exercise a private sink on the same stderr stream as the ordinary activity
-- observer. The selected output belongs to this request. The builder text
-- describes the derivation as a whole.
open Hydra.Agent.NixActivities in
private def checkTranscripts : IO Unit := do
  let drv := "/nix/store/00000000000000000000000000000000-parent.drv"
  let dependency := "/nix/store/11111111111111111111111111111111-dependency.drv"
  let target : Target := ⟨"first", drv, "out"⟩
  let id := 9007199254740993
  let start := fun (n : Nat) path => "@nix " ++ (Json.mkObj [("action", toJson "start"),
    ("type", toJson 105), ("id", toJson n), ("fields", toJson #[path, "private"])]).compress
  let stop := fun (n : Nat) => "@nix " ++
    (Json.mkObj [("action", toJson "stop"), ("id", toJson n)]).compress
  let line := fun (n : Nat) (text : String) => "@nix " ++
    (Json.mkObj [("action", toJson "result"), ("type", toJson 101), ("id", toJson n),
      ("fields", toJson #[text])]).compress
  let replay := fun (events : Array String) => do
    let receipts ← IO.mkRef (#[] : Array (UInt32 × Option Transcript))
    let rows ← IO.mkRef (#[] : Array Hydra.Store.Realization.Activity)
    let save : Record := fun code item => receipts.modify (·.push (code, item))
    let result ← output
      { cmd := "sh", args := #["-c", r#"printf '%s\n' "$@" >&2; exit 1"#, "trace"] ++ events }
      "/nix/store" rows.set none (some (target, save))
    let #[(1, captured)] ← receipts.get | throw (IO.userError "expected one failed process observation")
    unless result.exitCode == 1 && result.stderr.isEmpty && !(toJson (← rows.get)).compress.contains "private" do
      throw (IO.userError "log collection changed the outcome or exposed text")
    return captured
  let parent := start id drv
  let child := start (id - 1) dependency
  let body := line id "private"
  let done := stop id
  let some log ← replay #[child, parent, body, line (id - 1) "dependency", stop (id - 1), line id "end", done]
    | throw (IO.userError "missing selected build transcript")
  unless log.read? target id 1 == some "private\nend\n" && (log.read? target id 0).isNone &&
      (log.read? target (id - 1) 1).isNone &&
      (log.read? {target with invocation := "second"} id 1).isNone &&
      (log.read? {target with output := "dev"} id 1).isNone &&
      (log.read? {target with derivationPath := dependency} id 1).isNone do
    throw (IO.userError "misaddressed transcript")
  let edge := String.ofList (List.replicate 65532 'x') ++ "€"
  let some exact ← replay #[parent, line id edge, done] | throw (IO.userError "lost 64 KiB transcript")
  unless exact.text.utf8ByteSize == 65536 do throw (IO.userError "wrong byte bound")
  for events in [#[parent, line id (edge ++ "x"), done], #[parent, done], #[parent, body],
      #[parent, body, done, body], #[parent, body, done, parent], #[parent, body, done, start 2 drv, stop 2],
      #[parent, body, line 2 "unknown", done], #[parent, body, done, "@nix {"]] do
    if (← replay events).isSome then throw (IO.userError "accepted ambiguous or incomplete transcript")

-- IDs above the JavaScript integer range remain distinct inside the adapter.
-- A failed child also emits a stop. No status follows from closure.
private def checkActivities : IO Unit := do
  checkTranscripts
  let drv := "/nix/store/00000000000000000000000000000000-child.drv"
  let path := "/nix/store/11111111111111111111111111111111-input"
  let start := fun (id code : Nat) (subject : String) =>
    "@nix " ++ (Json.mkObj [("action", toJson "start"), ("id", toJson id),
      ("type", toJson code), ("fields", toJson #[subject, "private-endpoint"])]).compress
  let a := start 9007199254740992 105 drv
  let b := start 9007199254740993 108 path
  let c := start 4 100 path
  let stop := r#"@nix {"action":"stop","id":9007199254740993}"#
  let line := r#"@nix {"action":"result","id":9007199254740992,"type":101,"fields":["private-log"]}"#
  let parse := Hydra.Agent.NixActivities.parse "/nix/store"
  let some rows := parse (String.intercalate "\n" [a, b, line, c, stop, start 7 105 drv])
    | throw (IO.userError "missing activity evidence")
  unless rows.map (·.subject) == #[drv, path, path, drv] &&
      rows.map (·.kind) == #[.build, .substitute, .copy, .build] &&
      rows.map (·.closed) == #[false, true, false, false] &&
      rows.all (fun r => r.status.isNone && r.provider.isNone && r.elapsedMs.isNone && r.observedElapsedMs.isNone) &&
      !(toJson rows).compress.contains "private" do
    throw (IO.userError "misattributed activity or exposed private Nix fields")
  let empty := parse r#"@nix {"action":"start","id":1,"type":102}"#
  unless empty.any (·.isEmpty) && (parse line).isNone && (parse (a ++ "\n" ++ a)).isNone &&
      (parse (start 1 105 path)).isNone && (parse (start 1 108 "/private/other")).isNone do
    throw (IO.userError "invented or ambiguous activity evidence")
  -- Only the live reader can time receipt, even with identical lines.
  let capture ← IO.mkRef none
  let result ← Hydra.Agent.NixActivities.output
    { cmd := "sh", args := #["-c", r#"printf '%s\n' "$@" >&2; exit 1"#,
      "trace", a, b, line, c, stop, start 7 105 drv] }
    "/nix/store" (fun trace => capture.set (some trace))
  let some live ← capture.get | throw (IO.userError "lost live Nix trace")
  unless result.exitCode == 1 && live.map (·.observedElapsedMs.isSome) == rows.map (·.closed) &&
      toJson (live.map fun row => { row with observedElapsedMs := none }) == toJson rows do
    throw (IO.userError "misattributed Nix receipt time or inferred a verdict")
  let parentDrv := "/nix/store/22222222222222222222222222222222-parent.drv"
  let job : Jobset := ⟨"demo", "steps", true, "source", #[], #[⟨["child"], "out"⟩]⟩
  let calls ← IO.mkRef (0 : Nat)
  let endEvaluation ← IO.Promise.new (α := Unit)
  let endDispatch ← IO.Promise.new (α := Unit)
  -- Replacing a configured dispatcher must also replace its observed path.
  let tools : Tools := ⟨"/unused", "/unused", "/unused", "fixture", "/nix/store"⟩
  let runtime : Runtime := { tools.runtime with
    evaluate := fun _ => {
      interpret := fun (report, _) => (report.name, report.result)
      run := fun emit => do
        emit (⟨["child"], .ok ⟨parentDrv, #[("out", none)]⟩⟩, "")
        IO.wait endEvaluation.result!
        return .ok () }
    dispatch := fun observer _ => do
      calls.modify (· + 1)
      if let some observe := observer then observe rows
      IO.wait endDispatch.result!
      throw (IO.userError "client failure") }
  let reads ← IO.mkRef (#[] : Array String)
  let service ← openWith #[job] runtime (some fun derivation => do
    reads.modify (·.push derivation)
    return some ⟨"", false⟩)
  let #[never] ← service.list | throw (IO.userError "missing untriggered summary")
  let registered := { never with latest := some (.registered 1 none) }
  unless never.latest.isNone && registered.runId == some 1 && registered.epoch.isNone &&
      registered.activity.isNone && toJson never != toJson registered do
    throw (IO.userError "confused absence and registration without progress")
  let #[before] ← service.steps | throw (IO.userError "missing configured steps row")
  let retained := registered.registrationSteps
  let empty := Hydra.Jobset.StepSummary.ofLatest job.project job.name true "12"
    (some { id := 1, source := "source" })
  unless before.runId.isNone && before.builds.isNone && retained.runId == some 1 &&
      retained.builds.isNone && empty.builds.any (·.isEmpty) do
    throw (IO.userError "steps folded absence, registration and observed empty inventory together")
  let .accepted id false ← service.trigger job.project job.name false none
    | throw (IO.userError "activity test did not start")
  -- The evaluation and the build overlap. End evaluation first and
  -- check that only its interval closes before the lost dispatch reply.
  let waitFor := fun (status : Hydra.Jobset.Status) => do
    for _ in [:200] do
      if let some detail ← service.read job.project job.name then
        if let some run := detail.latest then
          if run.evaluation.status == status && !run.builds.isEmpty then return run
      IO.sleep 10
    throw (IO.userError "missing streamed build")
  try
    let opened ← waitFor .running
    let some (.started _) := opened.timing | throw (IO.userError "run did not open")
    let some (.started start) := opened.evaluationTiming | throw (IO.userError "evaluation did not open")
    let #[attempt] := opened.builds | throw (IO.userError "missing attempt")
    let some (.started _) := attempt.timing | throw (IO.userError "build did not open")
    endEvaluation.resolve ()
    let joined ← waitFor .succeeded
    let some (.finished original _ (some _)) := joined.evaluationTiming
      | throw (IO.userError "missing completed evaluation timing")
    unless start == original && joined.timing == opened.timing &&
        joined.builds.map (·.timing) == #[attempt.timing] do
      throw (IO.userError "crossed observation intervals")
  finally
    endEvaluation.resolve ()
    endDispatch.resolve ()
  for _ in [:200] do
    if let some detail ← service.read job.project job.name then
      if let some run := detail.latest then
        if run.id == id && run.status != .running then
          let #[build] := run.builds | throw (IO.userError "missing traced build")
          let some (.finished _ _ (some total)) := run.timing | throw (IO.userError "missing total")
          let some (.finished _ _ (some evaluation)) := run.evaluationTiming
            | throw (IO.userError "missing evaluation timing")
          let some (.finished _ _ (some dispatch)) := build.timing
            | throw (IO.userError "missing unconfirmed dispatch timing")
          unless evaluation ≤ total && dispatch ≤ total do throw (IO.userError "duration outside run")
          unless (← calls.get) == 1 && build.status == .unconfirmed && build.outputPath.isNone &&
              toJson build.activities == toJson rows do
            throw (IO.userError "lost activities or inferred a terminal outcome")
          let #[summary] ← service.list | throw (IO.userError "missing activity summary")
          let expected ← IO.ofExcept (Json.parse r#"{
            "status":"unconfirmed","evaluation":"succeeded","builds":[
              {"selection":{"name":["child"],"output":"out"},"status":"unconfirmed","worker":null}]
          }"#)
          let body := toJson summary
          unless (← IO.ofExcept (body.getObjVal? "runId")) == toJson id &&
              (← IO.ofExcept (body.getObjVal? "epoch")) == toJson detail.epoch && detail.epoch.isSome &&
              (← IO.ofExcept (body.getObjVal? "activity")) == expected do
            throw (IO.userError "summary changed progress or disclosed build details")
          let #[steps] ← service.steps | throw (IO.userError "missing latest steps")
          let some #[trace] := steps.builds | throw (IO.userError "missing latest build")
          unless steps.project == job.project && steps.name == job.name && steps.runId == some id &&
              steps.epoch == detail.epoch && trace.selection == build.selection &&
              toJson trace.activities == toJson rows && (← calls.get) == 1 do
            throw (IO.userError "steps changed identity, evidence or repeated dispatch")
          let some epoch := detail.epoch | throw (IO.userError "no retained epoch")
          let key : Hydra.Jobset.LogKey := ⟨job.project, job.name, epoch, id, build.selection, none⟩
          let disabled := { service with logReader := none }
          unless service.logsEnabled && !disabled.logsEnabled && (← disabled.log key).isNone do
            throw (IO.userError "log capability disagrees with configured reader")
          let step := fun ordinal subject => { key with step := some ⟨ordinal, subject⟩ }
          let some retained ← service.run job.project job.name epoch id
            | throw (IO.userError "no retained build")
          unless (key.resolve { retained with selections := #[build.selection, build.selection] }).isNone &&
              (key.resolve { retained with run := { run with builds := #[build, build] } }).isNone do
            throw (IO.userError "ambiguous log selection")
          for wrong in [{ key with epoch := epoch ++ "0" }, { key with name := "other" },
              { key with id := id + 1 }, { key with selection := ⟨["child"], "dev"⟩ },
              step 0 parentDrv, step 1 path, step 2 path, step 4 drv] do
            unless (← service.log wrong).isNone do throw (IO.userError "unscoped log")
          for (query, expected) in [(key, parentDrv), (step 0 drv, drv), (step 3 drv, drv)] do
            let some ⟨log, .derivation⟩ ← service.log query
              | throw (IO.userError "missing or falsely attributed derivation log")
            unless decide (log.key = query) && log.source == "local-store" &&
                log.derivationPath == expected && log.text.isEmpty && !log.truncated do
              throw (IO.userError "lost log provenance or empty text")
          unless (← reads.get) == #[parentDrv, drv, drv] && (← calls.get) == 1 do
            throw (IO.userError "invalid log read or repeated dispatch")
          return ← checkLiveSteps job runtime drv a line
    IO.sleep 10
  throw (IO.userError "activity test timed out")

-- The same diagnostic must not make a missing reply look like a refusal.
-- Reusing the form token after local observation ends is a fresh trigger.
private def checkLocal : IO Unit := do
  let job : Jobset := ⟨"demo", "one", true, "source", #[], #[⟨["job"], "out"⟩]⟩
  let effects ← IO.mkRef (0 : Nat)
  let runtime : Runtime := {
    evaluate := fun _ => {
      interpret := fun (report, _) => (report.name, report.result)
      run := fun emit => do
        emit (⟨["job"], .ok ⟨"job.drv", #[("out", none)]⟩⟩, "")
        return .ok () }
    dispatch := fun _ _ => do
      let n ← effects.modifyGet fun n => (n, n + 1)
      match n with
      | 0 => return .error (.unconfirmed "no result")
      | 1 => return .error (.failed "no result")
      | _ => throw (IO.userError "lost worker reply") }
  let partialJob := { job with name := "two", selections := job.selections.push ⟨["missing"], "out"⟩ }
  let service ← openWith #[job, partialJob] runtime
  let finished := fun (name : String) (id : Nat) => do
    for _ in [:200] do
      if let some detail ← service.read "demo" name then
        if let some run := detail.latest then
          if run.id == id && run.status != .running then return run
      IO.sleep 10
    throw (IO.userError "local run did not finish")
  for (expected, n) in #["unconfirmed", "failed", "unconfirmed"].zipIdx do
    let .accepted id false ← service.trigger "demo" "one" false (some "same-token")
      | throw (IO.userError "a finished local trigger was coalesced")
    let run ← finished job.name id
    let #[build] := run.builds | throw (IO.userError "missing local build")
    unless id == n + 1 && (← effects.get) == id && run.evaluation.status == .succeeded &&
        toJson run.status == toJson expected && toJson build.status == toJson expected &&
        build.outputPath.isNone && build.publication.isNone && build.message.isSome do
      throw (IO.userError s!"unexpected local outcome: {(toJson run).compress}")

  let some detail ← service.read "demo" "one" | throw (IO.userError "missing local detail")
  let some epoch := detail.epoch | throw (IO.userError "missing local epoch")
  let some history ← service.history "demo" "one" | throw (IO.userError "missing local history")
  unless history.runs == #[1, 2, 3].map (fun id => ⟨some epoch, id⟩) do
    throw (IO.userError "wrong local history")
  let .page start ← service.historyPage "demo" "one" none 2 | throw (IO.userError "lost local page")
  let some cursor := start.next | throw (IO.userError "lost local continuation")
  let .page last ← service.historyPage "demo" "one" (some cursor) 1 | throw (IO.userError "lost local end")
  unless start.runs ++ last.runs == history.runs && last.next.isNone do
    throw (IO.userError "wrong local page boundary")
  let some first ← service.run "demo" "one" epoch 1 | throw (IO.userError "lost first invocation")
  unless first.run.id == 1 && first.run.status == .unconfirmed &&
      (← service.run "demo" "two" epoch 1).isNone &&
      (← service.run "demo" "one" (epoch ++ "0") 1).isNone do
    throw (IO.userError "mixed local invocations")

  -- Query again after an admission in another jobset. The continuation
  -- must still name the older invocation omitted from the latest listing.
  let .page recent ← service.catalog ⟨none, 2⟩ | throw (IO.userError "no work catalog")
  let some boundary := recent.next | throw (IO.userError "lost catalog continuation")
  unless recent.valid ⟨none, 2⟩ && recent.runs.map (·.handle.id) == #[3, 2] &&
      boundary.scope == epoch && boundary.id == 2 do
    throw (IO.userError "catalog omitted prior work or used the wrong order")

  -- An omitted selection fails the run even when evaluation succeeded
  -- and the only dispatched build still has an uncertain outcome.
  let .accepted id false ← service.trigger "demo" partialJob.name false none
    | throw (IO.userError "missing selection fixture did not start")
  let run ← finished partialJob.name id
  let #[build] := run.builds | throw (IO.userError "expected one admitted selection")
  unless run.status == .failed && run.evaluation.status == .succeeded &&
      build.status == .unconfirmed && build.selection.name == ["job"] && (← effects.get) == 4 do
    throw (IO.userError s!"unexpected missing selection outcome: {(toJson run).compress}")
  for (name, builds) in [("job", (#[⟨"out", .unconfirmed, build.timing⟩] : Array Hydra.Jobset.JobBuild)), ("missing", #[])] do
    let .page jobs ← service.jobPage "demo" partialJob.name [name] none 1
      | throw (IO.userError "missing local job page")
    let #[item] := jobs.rows | throw (IO.userError "missing local job row")
    unless jobs.valid none 1 && item.handle.id == id && item.outputs == #["out"] &&
        item.observation == some ⟨.failed, .succeeded, builds, run.timing, run.evaluationTiming⟩ do
      throw (IO.userError "job page confused an omitted build with an unconfirmed result")
  let #[one, two] ← service.list | throw (IO.userError "missing jobset summaries")
  unless one.runId == some 3 && one.epoch == some epoch && two.runId == some id &&
      one.activity.any (·.status == .unconfirmed) && two.activity.any (fun a =>
        a.status == .failed && a.builds.size == 1 &&
        a.builds[0]?.any (fun b => b.status == .unconfirmed && b.selection.name == ["job"])) do
    throw (IO.userError "summary mixed runs, synthesized omitted work or replaced a build status")
  let .page older ← service.catalog ⟨some boundary, 2⟩ | throw (IO.userError "lost catalog page")
  let .page fresh ← service.catalog ⟨none, 4⟩ | throw (IO.userError "lost new admission")
  unless older.valid ⟨some boundary, 2⟩ && older.next.isNone && fresh.valid ⟨none, 4⟩ &&
      older.runs.map (·.handle.id) == #[1] &&
      fresh.runs.map (·.name) == #["two", "one", "one", "one"] &&
      fresh.runs.all (·.evaluation.status == some .succeeded) &&
      fresh.runs.map (fun row => row.builds.map (·.work.status)) ==
        #[#[some .unconfirmed], #[some .unconfirmed], #[some .failed], #[some .unconfirmed]] &&
      (← effects.get) == 4 do
    throw (IO.userError "catalog conflated admission, evaluation or realization outcomes")
  let stale := { boundary with scope := if epoch == "1" then "2" else "1" }
  let .expired ← service.catalog ⟨some stale, 2⟩ | throw (IO.userError "accepted foreign cursor")

-- Start the controller on an empty authority. Only listeners run when
-- registering work and recovering the same receipt after database restart.
private def checkRoutedPublication (phase file : String) : IO Unit := do
  let settings ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let config : Hydra.Web.Jobsets.Config ← IO.ofExcept (fromJson? settings)
  let remote ← IO.ofExcept (settings.getObjValAs? RemoteConfig "remote")
  let some worker := remote.realizationWorker | throw (IO.userError "missing worker")
  if phase == "controller" then
    return ← withReconciliation config remote (pure ())
  unless phase == "register" || phase == "replay" do
    throw (IO.userError "expected controller, register or replay")
  let reject := fun (reason : String) (changed : NativeWorker.Config) => do
    let updated ← IO.ofExcept (RemoteConfig.check { remote.toRemoteOptions with realizationWorker := some changed })
    let .error cause ← (withReconciliation config updated
      (pure ())).toBaseIO | throw (IO.userError "accepted a different routed controller")
    unless cause.toString.contains reason do throw cause
  let withScope := fun (fn : NativeWorker.WorkerScope → NativeWorker.WorkerScope) =>
    { worker with scope := fn worker.scope }
  reject "requires local stores" <| withScope fun
    | .dynamic scope pub => .dynamic { scope with targetStore := "other" } pub
    | other => other
  reject "local retention requires" <| withScope fun
    | .dynamic scope pub => .dynamic scope (pub.map fun p => { p with store := "daemon" })
    | other => other
  reject "native-worker: different" <| withScope fun
    | .dynamic scope pub => .dynamic scope (pub.map fun p => { p with authority := 82 })
    | other => other
  withRemoteService config remote fun service => do
    let .registered id replay _ ← service.trigger "fixture" "build" true (some "key")
      | throw (IO.userError "missing routed trigger receipt")
    let some history ← service.history "fixture" "build" | throw (IO.userError "missing routed history")
    unless replay == (phase == "replay") && history.runs.map (·.id) == #[id] do
      throw (IO.userError "routed registration and history disagree")
    IO.println id

open Hydra.Jobset Hydra.Jobset.AttemptLogs in
private def checkAttemptLogs (sqlite database : System.FilePath) : IO Unit := do
  let c ← SQLite.AttemptLogs.provision sqlite database
  let store ← SQLite.AttemptLogs.sink c
  let key : LogKey := ⟨"p", "n", "71", 9, ⟨["a.b"], "out"⟩, some ⟨1, "/step.drv"⟩⟩
  let a : LogBinding := ⟨key, "/step.drv", ⟨c.authority, "first", "9007199254740993"⟩⟩
  let b := { a with identity := { a.identity with attempt := "second" } }
  let bytes := "  α\x00\nsecond line\n"
  store.append a 1 .unconfirmed bytes
  store.append b 0 .succeeded "later\n"
  store.append a 1 .unconfirmed bytes
  for conflict in [store.append a 1 .unconfirmed "changed\n", store.append a 0 .unconfirmed bytes,
      store.append a 1 .succeeded bytes, store.append { a with key := { key with id := 10 } } 1 .unconfirmed bytes] do
    if let .ok _ ← conflict.toBaseIO then throw (IO.userError "changed a retained attempt")
  let reader ← SQLite.AttemptLogs.reader c
  let some lookup := reader.result? | throw (IO.userError "missing result reader")
  let result := readResult lookup
  let pair := do
    let some left ← result a | throw (IO.userError "missing first result")
    let some right ← result b | throw (IO.userError "missing second result")
    unless left.binding = a && left.exitCode == 1 && left.status == .unconfirmed &&
        right.binding = b && right.exitCode == 0 && right.status == .succeeded do
      throw (IO.userError "crossed result or inferred a verdict from the exit code")
  pair
  let bindings ← reader.bindings key
  unless bindings.size == 2 && bindings.any (· = a) && bindings.any (· = b) do
    throw (IO.userError "lost an attempt during discovery")
  let atEpoch := fun epoch => Hydra.Web.Http.Attempt.stepKey? key.project key.name epoch
    (toString key.id) (toJson key.selection).compress (toJson key.step).compress
  let some stepKey := atEpoch key.epoch | throw (IO.userError "expected an explicit step")
  let some otherEpoch := atEpoch "72" | throw (IO.userError "expected another historical step")
  let .found discovered ← Discovery.observe (some reader) stepKey | throw (IO.userError "checked discovery failed")
  unless discovered.val = bindings do throw (IO.userError "discovery changed the archive's order")
  let .found empty ← Discovery.observe (some reader) otherEpoch
    | throw (IO.userError "an empty historical key must be a successful observation")
  unless empty.val.isEmpty do throw (IO.userError "archive supplied attempts from another epoch")
  for (binding, expected) in [(a, bytes), (b, "later\n")] do
    let request ← IO.ofExcept (parseBinding (bindingJson binding))
    let some reply ← reader.readAttemptLog request | throw (IO.userError "missing attempt")
    let .attempt identity := reply.logScope | throw (IO.userError "expected an attempt stream")
    unless reply.log.text == expected && !reply.log.truncated && identity = binding.identity &&
        (checked a b reply).isNone && (checked binding binding { reply with logScope := .derivation }).isNone do
      throw (IO.userError "wrong attempt bytes or attribution")
  for other in [{ key with epoch := "72" }, { key with id := 10 }, { key with step := none },
      { key with step := some ⟨0, "/step.drv"⟩ }, { key with selection := ⟨["a", "b"], "out"⟩ },
      { key with selection := ⟨["a.b"], "dev"⟩ }] do
    unless (← reader.bindings other).isEmpty && (← reader.readAttemptLog { a with key := other }).isNone do
      throw (IO.userError "crossed historical key")
  for other in [{ a.identity with stream := "9007199254740992" }, { a.identity with attempt := "third" },
      { a.identity with authority := "other" }] do
    unless (← reader.readAttemptLog { a with identity := other }).isNone &&
        (← result { a with identity := other }).isNone do
      throw (IO.userError "crossed attempt identity")
  for other in [{ key with epoch := "72" }, { key with step := some ⟨0, "/step.drv"⟩ },
      { key with selection := ⟨["a", "b"], "out"⟩ }] do
    unless (← result { a with key := other }).isNone do throw (IO.userError "crossed result key")
  let unavailable : IO Unit := do
    if let .ok _ ← (result b).toBaseIO then throw (IO.userError "result from an unknown archive")
    if let .ok _ ← (reader.bindings key).toBaseIO then
      throw (IO.userError "reported discovery from an unknown archive")
    let .unavailable ← Discovery.observe (some reader) stepKey
      | throw (IO.userError "checked discovery hid an unknown archive")
    for request in [a, b] do
      let .unavailable ← observe (some reader) request
        | throw (IO.userError "reported a lookup from an unknown archive")
  let old := database.withExtension "old"
  IO.FS.rename database old
  discard <| SQLite.AttemptLogs.provision sqlite database
  if let .ok _ ← (store.append a 1 .unconfirmed bytes).toBaseIO then
    throw (IO.userError "wrote to a replacement archive")
  unavailable
  if let .ok _ ← (SQLite.AttemptLogs.reader c).toBaseIO then
    throw (IO.userError "reopened a replacement archive")
  IO.FS.rename old database
  let .found restored ← observe (some reader) a | throw (IO.userError "lost original archive")
  unless restored.log.text == bytes do throw (IO.userError "changed original stream")
  let mutate := fun (sql : String) => IO.Process.run {
    cmd := sqlite.toString
    args := #["-batch", "-bail", "-init", "/dev/null", "-ifexists", "--", database.toString, sql] }
  discard <| mutate "DELETE FROM attempt_streams WHERE binding =
    (SELECT binding FROM attempt_bindings WHERE attempt=CAST('first' AS BLOB));"
  let .missing ← observe (some reader) a | throw (IO.userError "expected pruned stream")
  unless (← reader.bindings key) = bindings do throw (IO.userError "lost retained bindings")
  let .found other ← observe (some reader) b | throw (IO.userError "lost other stream")
  unless other.log.text == "later\n" do throw (IO.userError "changed other stream")
  pair
  -- The old four-tag archive is independent evidence: read its literal bytes
  -- rather than assuming the current decoder is the inverse of today's writer.
  let setRow (code : Int) (json : String) : IO Unit := do
    discard <| mutate s!"UPDATE attempt_bindings SET exit_code={code}, outcome=CAST('{json}' AS BLOB)
      WHERE attempt=CAST('first' AS BLOB);"
  for (tag, expected) in [("\"succeeded\"", Status.succeeded), ("\"failed\"", .failed),
      ("\"unconfirmed\"", .unconfirmed), ("\"cancelled\"", .cancelled)] do
    setRow 4294967295 tag
    let some saved ← result a | throw (IO.userError "missing historical result")
    unless saved.binding = a && saved.exitCode == 4294967295 && saved.status == expected do
      throw (IO.userError "changed historical assessment")
  for tag in ["\"pending\"", "\"running\"", " \"failed\"", "\"failed\" ", "\"\\u0066ailed\""] do
    setRow 0 tag
    let .error (.userError "invalid recorded assessment") ← (result a).toBaseIO
      | throw (IO.userError "accepted open or noncanonical assessment")
  setRow (-1) "\"pending\""
  let .error (.userError "invalid command exit") ← (result a).toBaseIO
    | throw (IO.userError "assessment masked malformed exit")
  setRow 1 "\"unconfirmed\""
  pair
  for change in ["exit_code = -1", "exit_code = 4294967296",
      "exit_code = 0, outcome = CAST('\"running\"' AS BLOB)"] do
    discard <| mutate s!"UPDATE attempt_bindings SET {change} WHERE attempt=CAST('first' AS BLOB);"
    if let .ok _ ← (result a).toBaseIO then throw (IO.userError "invalid archived assessment")
  discard <| mutate "DELETE FROM attempt_history;"
  unavailable

-- H13a: Durable trigger receipts carry optional epoch and read-only lookup
-- never allocates runs or falls back to latest.
private def checkTriggerLookup : IO Unit := do
  let (_, noEpoch) := Hydra.Web.Http.Trigger.reply (.registered 42 true none)
  unless (noEpoch.getObjVal? "epoch").toOption.isNone do
    throw (IO.userError "omitted epoch unexpectedly emitted")
  let (_, withEpoch) := Hydra.Web.Http.Trigger.reply (.registered 42 true (some "ep-9"))
  unless (withEpoch.getObjValAs? String "epoch").toOption == some "ep-9" do
    throw (IO.userError "missing epoch on durable trigger receipt")
  if (Hydra.Web.Http.Trigger.decodeLookup "{}".toUTF8).isOk then
    throw (IO.userError "lookup accepted missing triggerId")
  if (Hydra.Web.Http.Trigger.decodeLookup "{\"triggerId\":\"   \"}".toUTF8).isOk then
    throw (IO.userError "lookup accepted blank triggerId")
  if (Hydra.Web.Http.Trigger.decodeLookup "{\"triggerId\":\"t\",\"epoch\":\"e\"}".toUTF8).isOk then
    throw (IO.userError "lookup accepted unexpected epoch field")
  if (Hydra.Web.Http.Trigger.decodeLookup "{\"triggerId\":\"t\",\"runId\":1}".toUTF8).isOk then
    throw (IO.userError "lookup accepted unexpected runId field")
  if (Hydra.Web.Http.Trigger.decodeLookup "{\"triggerId\":\"t\",\"extra\":true}".toUTF8).isOk then
    throw (IO.userError "lookup accepted unknown extra field")
  if (Hydra.Web.Http.Trigger.decodeLookup "{\"triggerId\":\"t\",\"force\":\"yes\"}".toUTF8).isOk then
    throw (IO.userError "lookup accepted non-Boolean force field")
  if (Hydra.Web.Http.Trigger.decodeLookup "{\"triggerId\":\"t\",\"force\":null}".toUTF8).isOk then
    throw (IO.userError "lookup accepted null force field")
  match Hydra.Web.Http.Trigger.decodeLookup "{\"triggerId\":\"t\",\"force\":true}".toUTF8 with
  | .ok ("t", some true) => pure ()
  | _ => throw (IO.userError "lookup failed to decode valid triggerId + force")
  let triggerCalls ← IO.mkRef 0
  let service : Hydra.Jobset.Service := {
    list := pure #[]
    read := fun _ _ => pure none
    trigger := fun _ _ _ _ => do
      triggerCalls.modify (· + 1)
      return .unknown
    lookupTrigger := fun p n tid force => do
      if p == "demo" && n == "a" && tid == "known" then
        if force.any (· == false) then return some .triggerConflict
        return some (.registered 42 true (some "ep-9"))
      if p == "demo" && n == "a" && tid == "bad-replay" then
        return some (.registered 42 false (some "ep-9"))
      if p == "demo" && n == "a" && tid == "blank-epoch" then
        return some (.registered 42 true (some "   "))
      return none }
  let (.notFound, missJson) ← Hydra.Web.Http.Trigger.lookup service "demo" "a" "{\"triggerId\":\"missing\"}".toUTF8
    | throw (IO.userError "missing trigger lookup did not return 404 unknown_trigger")
  unless (missJson.getObjValAs? String "code").toOption == some "unknown_trigger" do
    throw (IO.userError "missing trigger lookup did not return unknown_trigger code")
  let (.ok, hitJson) ← Hydra.Web.Http.Trigger.lookup service "demo" "a" "{\"triggerId\":\"known\"}".toUTF8
    | throw (IO.userError "valid trigger lookup did not return 200")
  unless (hitJson.getObjValAs? Nat "runId").toOption == some 42 &&
      (hitJson.getObjValAs? Bool "replayed").toOption == some true &&
      (hitJson.getObjValAs? String "epoch").toOption == some "ep-9" do
    throw (IO.userError "valid trigger lookup did not return exact receipt with epoch")
  let (.ok, hitForceJson) ← Hydra.Web.Http.Trigger.lookup service "demo" "a" "{\"triggerId\":\"known\",\"force\":true}".toUTF8
    | throw (IO.userError "matching force trigger lookup did not return 200")
  unless (hitForceJson.getObjValAs? Nat "runId").toOption == some 42 &&
      (hitForceJson.getObjValAs? String "epoch").toOption == some "ep-9" do
    throw (IO.userError "matching force trigger lookup did not return exact receipt")
  let (.conflict, conflictJson) ← Hydra.Web.Http.Trigger.lookup service "demo" "a" "{\"triggerId\":\"known\",\"force\":false}".toUTF8
    | throw (IO.userError "conflicting force trigger lookup did not return 409")
  unless (conflictJson.getObjValAs? String "code").toOption == some "trigger_conflict" do
    throw (IO.userError "conflicting force trigger lookup did not return trigger_conflict code")
  let (.internalServerError, _) ← Hydra.Web.Http.Trigger.lookup service "demo" "a" "{\"triggerId\":\"bad-replay\"}".toUTF8
    | throw (IO.userError "lookup accepted non-replayed registration")
  let (.internalServerError, _) ← Hydra.Web.Http.Trigger.lookup service "demo" "a" "{\"triggerId\":\"blank-epoch\"}".toUTF8
    | throw (IO.userError "lookup accepted blank epoch")
  unless (← triggerCalls.get) == 0 do
    throw (IO.userError "trigger lookup invoked trigger handler")
  -- Real durable registry tests: lost reply recovery, force mismatch, intervening triggers,
  -- unknown jobset, read-only miss (zero allocation/cursor change), and distinct history epochs
  -- sharing the same numeric runId=1.
  let mkDurable (ep : Option String) : IO (Hydra.Web.Jobsets.DurableService × Hydra.Jobset.Service × IO.Ref Nat) := do
    let rows ← IO.mkRef (#[] : Array (ByteArray × ByteArray × Hydra.Controller.JobsetRunRegistry.Run ByteArray ByteArray))
    let nextId ← IO.mkRef (1 : Nat)
    let reg : Hydra.Controller.JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray := {
      lookup := fun scope tok => do
        return (← rows.get).findSome? fun (s, t, r) => if s == scope && t == tok then some r else none
      ensure := fun scope tok req binding => do
        let cur ← rows.get
        if let some (_, _, existing) := cur.find? (fun (s, t, _) => s == scope && t == tok) then
          if existing.request.data != req.data then return .conflict
          return .replayed existing
        let id ← nextId.get
        nextId.set (id + 1)
        let run : Hydra.Controller.JobsetRunRegistry.Run ByteArray ByteArray := ⟨req, binding, ⟨id.toUInt64, 0⟩⟩
        rows.set (cur.push (scope, tok, run))
        return .accepted run
      inventory := fun scope => do
        return (← rows.get).filterMap fun (s, t, r) => if s == scope then some (t, r) else none
      page := fun scope after limit => do
        return ((← rows.get).filterMap fun (s, t, r) =>
          if s == scope && r.attempt.invocation > after then some (t, r) else none).take limit
      latest := fun scope => do
        let found := (← rows.get).filterMap fun (s, t, r) => if s == scope then some (t, r) else none
        return found.back? }
    let jobsets : Array Hydra.Web.Jobsets.Jobset :=
      #[⟨"demo", "a", true, "src", #[], #[⟨["ci", "job"], "out"⟩]⟩]
    let dur ← Hydra.Web.Jobsets.openDurable jobsets reg fun _ =>
      pure { profile := "p", journalSource := "js".toUTF8, authority := some "auth",
             operation := some (ByteArray.mk (Array.replicate 32 1)),
             historyEpoch := ep }
    let svc := dur.gateway (pure #[]) (fun _ _ => pure none) (fun _ => pure false)
    let read := dur.readHistory jobsets fun r =>
      pure ⟨{ id := r.attempt.invocation.toNat, source := r.binding.source }, rfl, rfl⟩
    return (dur, { svc with run := read }, nextId)
  let (dur1, svc1, alloc1) ← mkDurable (some "200001")
  let (dur2, svc2, alloc2) ← mkDurable (some "200002")
  -- Miss does not allocate or change latest.
  let (.notFound, _) ← Hydra.Web.Http.Trigger.lookup svc1 "demo" "a" "{\"triggerId\":\"absent\"}".toUTF8
    | throw (IO.userError "durable miss did not return 404")
  unless (← alloc1.get) == 1 && (← dur1.latest ("demo", "a")).isNone do
    throw (IO.userError "durable lookup miss mutated registry or allocation counter")
  -- Unknown jobset returns 404 unknown_jobset (via reply .unknown).
  let (.notFound, unkJson) ← Hydra.Web.Http.Trigger.lookup svc1 "other" "z" "{\"triggerId\":\"absent\"}".toUTF8
    | throw (IO.userError "durable unknown jobset did not return 404")
  unless (unkJson.getObjValAs? String "code").toOption == some "unknown_jobset" do
    throw (IO.userError "durable unknown jobset returned wrong code")
  -- Submit trigger 1 (simulated lost reply), plus intervening triggers 2 and 3.
  let (.accepted, _) ← Hydra.Web.Http.Trigger.submit svc1 "demo" "a"
      "{\"force\":true,\"triggerId\":\"tok-1\"}".toUTF8
    | throw (IO.userError "durable trigger 1 failed")
  -- A retained POST and a present history must agree on the epoch, not
  -- just the run number. Check fresh and replayed POSTs across a later run.
  let postRead (replayed : Bool) : IO Unit := do
    let (.accepted, reply) ← Trigger.submit svc1 "demo" "a" r#"{"force":false,"triggerId":"tok-2"}"#.toUTF8
      | throw (IO.userError "missing durable POST")
    let expected := Json.mkObj [("accepted", toJson true), ("runId", toJson 2), ("durable", toJson true),
      ("replayed", toJson replayed), ("epoch", toJson "200001")]
    unless reply == expected do throw (IO.userError "wrong durable handle")
    let (.ok, detail) ← Historical.read svc1 "demo" "a" "200001" "2"
      | throw (IO.userError "lost historical GET")
    let target : Hydra.Jobset.RunDetail := ⟨"demo", "a", "200001", #[⟨["ci", "job"], "out"⟩],
      { id := 2, source := "src" }, none⟩
    unless detail == toJson target do throw (IO.userError "changed historical run")
    let (.notFound, _) ← Historical.read svc1 "demo" "a" "200002" "2"
      | throw (IO.userError "matched a different epoch")
  postRead false
  discard <| Trigger.submit svc1 "demo" "a" r#"{"force":false,"triggerId":"tok-3"}"#.toUTF8
  postRead true
  unless (← alloc1.get) == 4 do throw (IO.userError "historical replay allocated another run")
  -- A legacy receipt still reports registration but supplies no public link.
  let (_, legacy, _) ← mkDurable none
  for replayed in [false, true] do
    let (.accepted, reply) ← Trigger.submit legacy "demo" "a" r#"{"force":false,"triggerId":"tok-2"}"#.toUTF8
      | throw (IO.userError "missing legacy POST")
    unless reply == (Trigger.reply (.registered 1 replayed none)).2 && (reply.getObjVal? "epoch").isOk.not do
      throw (IO.userError "invented a legacy epoch")
    let (.ok, hit) ← Trigger.lookup legacy "demo" "a" r#"{"triggerId":"tok-2","force":false}"#.toUTF8
      | throw (IO.userError "legacy receipt lost on lookup")
    unless hit == (Trigger.reply (.registered 1 true none)).2 do throw (IO.userError "changed legacy receipt")
    let (.notFound, _) ← Historical.read legacy "demo" "a" "200001" "1"
      | throw (IO.userError "treated a missing epoch as a wildcard")
  -- Lookup tok-1 recovers runId 1, epoch 200001 even after intervening triggers.
  let (.ok, rec1) ← Hydra.Web.Http.Trigger.lookup svc1 "demo" "a"
      "{\"triggerId\":\"tok-1\",\"force\":true}".toUTF8
    | throw (IO.userError "durable lookup after intervening triggers failed")
  unless (rec1.getObjValAs? Nat "runId").toOption == some 1 &&
      (rec1.getObjValAs? String "epoch").toOption == some "200001" &&
      (rec1.getObjValAs? Bool "replayed").toOption == some true do
    throw (IO.userError "durable lookup returned wrong receipt for tok-1")
  let (.conflict, rec1Bad) ← Hydra.Web.Http.Trigger.lookup svc1 "demo" "a"
      "{\"triggerId\":\"tok-1\",\"force\":false}".toUTF8
    | throw (IO.userError "durable lookup failed to detect force mismatch")
  unless (rec1Bad.getObjValAs? String "code").toOption == some "trigger_conflict" do
    throw (IO.userError "durable lookup force mismatch returned wrong code")
  -- Independent history with same numeric runId=1 returns distinct epoch 200002.
  discard <| Hydra.Web.Http.Trigger.submit svc2 "demo" "a" "{\"force\":true,\"triggerId\":\"tok-1\"}".toUTF8
  let (.ok, rec2) ← Hydra.Web.Http.Trigger.lookup svc2 "demo" "a" "{\"triggerId\":\"tok-1\"}".toUTF8
    | throw (IO.userError "second history durable lookup failed")
  unless (rec2.getObjValAs? Nat "runId").toOption == some 1 &&
      (rec2.getObjValAs? String "epoch").toOption == some "200002" &&
      (← alloc2.get) == 2 && (← dur2.latest ("demo", "a")).any (·.attempt.invocation == 1) do
    throw (IO.userError "second history lookup did not preserve distinct epoch for runId=1")
  -- H2 safe diagnostics never leak triggerId secrets and preserve run coordinates.
  let runDesc := (Hydra.Protocol.JobsetGateway.operation (.run "demo" "b" "ep-1" 1003)).describe false
  unless runDesc.contains "demo/b" && runDesc.contains "ep-1" && runDesc.contains "1003" do
    throw (IO.userError s!"run diagnostic missing coordinates: {runDesc}")
  let trigDesc := (Hydra.Protocol.JobsetGateway.operation (.trigger "demo" "b" true (some "secret-tok"))).describe false
  let lookupDesc := (Hydra.Protocol.JobsetGateway.operation (.lookupTrigger "demo" "b" "secret-tok")).describe false
  if trigDesc.contains "secret-tok" || lookupDesc.contains "secret-tok" then
    throw (IO.userError "command diagnostic leaked triggerId")

private def curlRequest (curl : System.FilePath) (method url : String) (body : Option String := none) :
    IO (Nat × String) := do
  let base := #["--silent", "--show-error", "-X", method, "-w", "\n%{http_code}"]
  let args := match body with
    | none => base.push url
    | some json => base ++ #["-H", "Content-Type: application/json", "--data-raw", json, url]
  let out ← IO.Process.output { cmd := curl.toString, args }
  unless out.exitCode == 0 do
    throw (IO.userError s!"curl {method} {url} failed: {out.stderr}")
  let lines := out.stdout.splitOn "\n"
  let some codeStr := lines.getLast? | throw (IO.userError "missing HTTP status")
  let some code := codeStr.trimAscii.toString.toNat?
    | throw (IO.userError s!"invalid HTTP status: {codeStr}")
  let respBody := String.intercalate "\n" lines.dropLast
  return (code, respBody)

private def checkParity (curl : System.FilePath) : IO Unit := do
  let realizedHash := "0123456789abcdfghijklmnpqrsvwxyz"
  let missingHash  := "zyxwvsrqpnmlkjihgfdcba9876543210"
  let invalidHash  := "0123456789abcdef0123456789abcdef" -- contains 'e', excluded from Nix base-32
  let realizedOut := s!"/nix/store/{realizedHash}-demo-out"
  let drvBase := "00000000000000000000000000000000-sel.drv"
  let drvPath := s!"/nix/store/{drvBase}"
  let jobA : Hydra.Web.Jobsets.Jobset :=
    { project := "p", name := "a", enabled := true, source := "/src/a",
      selections := #[⟨["ci", "job"], "out"⟩] }
  let jobB : Hydra.Web.Jobsets.Jobset :=
    { project := "q", name := "b", enabled := true, source := "/src/b",
      selections := #[⟨["ci", "job"], "out"⟩] }
  let evalBackend : Hydra.Evaluator.Backend (Hydra.Evaluator.Iets.Report × String) Hydra.Evaluator.Iets.Job
      Hydra.Evaluator.Iets.Diagnostic (Except Hydra.Evaluator.Iets.RunError Unit) :=
    ⟨fun (r, _) => (r.name, r.result), fun emit => do
      let selected : Hydra.Evaluator.Iets.Job :=
        { drvPath, outputs := #[("out", some realizedOut)] }
      let extra : Hydra.Evaluator.Iets.Job :=
        { drvPath := "/nix/store/00000000000000000000000000000001-extra.drv", outputs := #[("out", none)] }
      emit (⟨["ci", "job"], .ok selected⟩, "{}")
      emit (⟨["ci", "extra"], .ok extra⟩, "{}")
      return .ok ()⟩
  let doc : Hydra.Evaluator.DerivationJson.Document :=
    ⟨#[(drvBase, ⟨"x86_64-linux", #[("out", .deferred)], #[("dep.drv", .node #["out"] #[])], #[]⟩)]⟩
  let reportJson := Json.arr #[Json.mkObj [("drvPath", .str drvPath), ("outputs", Json.mkObj [("out", .str realizedOut)])]]
  let bundle ← IO.ofExcept (Hydra.Store.Realization.observeBuild ⟨"nix-store", "local"⟩
    "/nix/store" doc drvPath reportJson.compress)
  let runtime : Hydra.Web.Jobsets.Runtime := {
    evaluate := fun _ => evalBackend
    dispatch := fun observer _ => do
      if let some obs := observer then
        obs #[⟨.build, drvPath, true, none, some .succeeded, some 12, some 12⟩]
      return .ok bundle
    machines := pure #[{ role := .realization, name := "local-worker", slots := some 2, inUse := some 0 }] }
  let narReader : String → IO (Option Hydra.Jobset.NarInfoObservation) := fun path =>
    if path == realizedOut then
      return some {
        storeHash := realizedHash
        storePath := realizedOut
        narHash := "sha256:0000000000000000000000000000000000000000000000000000"
        narSize := 42
        compression := "none"
        references := #[]
        deriver := some drvBase }
    else return none
  -- Verify openWith without narInfoReader returns 501 (never fabricates narinfo).
  let noNarSvc ← Hydra.Web.Jobsets.openWith #[jobA] runtime
  let .unsupported ← noNarSvc.parityQuery (.narInfo realizedHash)
    | throw (IO.userError "expected .unsupported when narInfoReader is absent")
  let service ← Hydra.Web.Jobsets.openWith #[jobA, jobB] runtime (narInfoReader := some narReader)
  Hydra.Web.Http.withServer service 0 fun server => do
    let some (.v4 addr) := server.localAddr
      | throw (IO.userError "fixture parity HTTP address unavailable")
    let base := s!"http://127.0.0.1:{addr.port}/api/v1"
    -- 1. Zero-jobset project CRUD + XSS homepage rejection
    let (cxss, _) ← curlRequest curl "POST" s!"{base}/projects/xss"
      (some "{\"name\":\"xss\",\"displayName\":\"XSS\",\"homepage\":\"javascript:alert(1)\"}")
    unless cxss == 400 do throw (IO.userError s!"javascript homepage must return 400, got {cxss}")
    let (c1, _) ← curlRequest curl "POST" s!"{base}/projects/empty"
      (some "{\"name\":\"empty\",\"displayName\":\"Empty\",\"description\":\"no jobsets\",\"homepage\":\"https://example.invalid\",\"owner\":\"ops\",\"visible\":true,\"enabled\":true}")
    unless c1 == 200 do throw (IO.userError s!"upsert zero-jobset project failed: {c1}")
    let (c2, b2) ← curlRequest curl "GET" s!"{base}/projects/empty"
    unless c2 == 200 && b2.contains "Empty" do throw (IO.userError s!"read zero-jobset project failed: {c2} {b2}")
    -- Trigger both jobsets and poll until both reach "succeeded" (no fixed sleep flakiness).
    let (ct1, _) ← curlRequest curl "POST" s!"{base}/jobsets/p/a/trigger" (some "{\"force\":false}")
    let (ct2, _) ← curlRequest curl "POST" s!"{base}/jobsets/q/b/trigger" (some "{\"force\":false}")
    unless ct1 == 202 && ct2 == 202 do throw (IO.userError s!"triggers failed: {ct1} {ct2}")
    let waitSucceeded (proj name : String) : IO (String × Nat) := do
      for _ in [:60] do
        let (code, body) ← curlRequest curl "GET" s!"{base}/jobsets/{proj}/{name}"
        if code == 200 then
          if let .ok json := Json.parse body then
            if let .ok js := json.getObjVal? "jobset" then
              if let .ok latest := js.getObjVal? "latest" then
                if (latest.getObjValAs? String "status").toOption == some "succeeded" then
                  let some ep := (js.getObjValAs? String "epoch").toOption
                    | throw (IO.userError s!"missing epoch for {proj}/{name}")
                  let some rid := (latest.getObjValAs? Nat "id").toOption
                    | throw (IO.userError s!"missing run id for {proj}/{name}")
                  return (ep, rid)
        IO.sleep 50
      throw (IO.userError s!"timed out waiting for {proj}/{name} run to succeed")
    let (epochA, runIdA) ← waitSucceeded "p" "a"
    let (epochB, runIdB) ← waitSucceeded "q" "b"
    let encSel := "%7B%22name%22%3A%5B%22ci%22%2C%22job%22%5D%2C%22output%22%3A%22out%22%7D"
    let encJob := "%5B%22ci%22%2C%22job%22%5D"
    -- 2. Jobset config read, clone, delete
    let (cc, bc) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/config"
    unless cc == 200 && bc.contains "/src/a" do throw (IO.userError s!"jobset config failed: {cc} {bc}")
    let (ccl, _) ← curlRequest curl "POST" s!"{base}/jobsets/p/a/clone"
      (some "{\"project\":\"p\",\"sourceName\":\"a\",\"targetName\":\"a-clone\"}")
    unless ccl == 200 do throw (IO.userError s!"clone jobset failed: {ccl}")
    let (cdel, _) ← curlRequest curl "POST" s!"{base}/jobsets/p/a-clone/delete" (some "{}")
    unless cdel == 200 do throw (IO.userError s!"delete cloned jobset failed: {cdel}")
    -- 3. Diagnostics & cross-jobset run comparison
    let (cdiag, bdiag) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/runs/{epochA}/{runIdA}/diagnostics"
    unless cdiag == 200 && bdiag.contains "succeeded" do
      throw (IO.userError s!"run diagnostics failed: {cdiag} {bdiag}")
    let (ccmp, bcmp) ← curlRequest curl "GET" s!"{base}/compare/runs/p/a/{epochA}/{runIdA}/q/b/{epochB}/{runIdB}"
    unless ccmp == 200 && bcmp.contains "\"sameSource\":false" do
      throw (IO.userError s!"cross-jobset run comparison failed: {ccmp} {bcmp}")
    -- 4. Unselected evaluated job, constituents, and analytics
    let (ce, be) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/evaluated-jobs"
    unless ce == 200 && be.contains "extra" && be.contains "false" do
      throw (IO.userError s!"evaluated-jobs missing unselected job: {ce} {be}")
    let (cconst, bconst) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/jobs/{encJob}/constituents"
    unless cconst == 200 && bconst.contains "constituents" do
      throw (IO.userError s!"constituents failed: {cconst} {bconst}")
    let (can, ban) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/jobs/{encJob}/analytics"
    unless can == 200 && ban.contains "points" do
      throw (IO.userError s!"analytics failed: {can} {ban}")
    -- 5. Step progress & cross-build step comparison
    let (cstp, bstp) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/steps/{epochA}/{runIdA}/{encSel}"
    unless cstp == 200 && bstp.contains drvPath do
      throw (IO.userError s!"step progress failed: {cstp} {bstp}")
    let (cscmp, bscmp) ← curlRequest curl "GET"
      s!"{base}/compare/steps/p/a/{epochA}/{runIdA}/{encSel}/q/b/{epochB}/{runIdB}/{encSel}"
    unless cscmp == 200 && bscmp.contains "\"equal\":true" do
      throw (IO.userError s!"step comparison failed: {cscmp} {bscmp}")
    -- 6. Global queue + worker health
    let (cq, bq) ← curlRequest curl "GET" s!"{base}/queue"
    unless cq == 200 && bq.contains "local-worker" do throw (IO.userError s!"global queue failed: {cq} {bq}")
    -- 7. Dependencies (asserting dep.drv edge is present!)
    let (cdep, bdep) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/dependencies/{epochA}/{runIdA}/{encSel}"
    unless cdep == 200 && bdep.contains "dep.drv" do
      throw (IO.userError s!"dependencies missing dep.drv: {cdep} {bdep}")
    -- 8. Reproduction & build controls (reprioritize + cancel)
    let (crepro, brepro) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/reproduction/{epochA}/{runIdA}/{encSel}"
    unless crepro == 200 && brepro.contains s!"nix-store --realise {drvPath}" do
      throw (IO.userError s!"reproduction failed: {crepro} {brepro}")
    let (cprio, _) ← curlRequest curl "POST" s!"{base}/jobsets/p/a/builds/{epochA}/{runIdA}/{encSel}/control"
      (some "{\"action\":\"reprioritize\",\"priority\":10}")
    unless cprio == 200 do throw (IO.userError s!"reprioritize failed: {cprio}")
    let (ccanc, bcanc) ← curlRequest curl "POST" s!"{base}/jobsets/p/a/builds/{epochA}/{runIdA}/{encSel}/control"
      (some "{\"action\":\"cancel\"}")
    unless ccanc == 200 && bcanc.contains "\"affected\":0" do
      throw (IO.userError s!"completed build counted as cancelled: {ccanc} {bcanc}")
    -- 9. Products, channels, nix-cache-info & scoped narinfo (200 realized, 404 unrealized)
    let (cprod, bprod) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/products/{epochA}/{runIdA}/{encSel}"
    unless cprod == 200 && bprod.contains realizedOut do
      throw (IO.userError s!"products failed: {cprod} {bprod}")
    let (cch, bch) ← curlRequest curl "GET" s!"{base}/jobsets/p/a/channels"
    unless cch == 200 && bch.contains realizedOut do
      throw (IO.userError s!"channels failed: {cch} {bch}")
    let (ci, bi) ← curlRequest curl "GET" s!"{base}/cache/nix-cache-info"
    unless ci == 200 && bi.contains "/nix/store" do throw (IO.userError s!"cache info failed: {ci} {bi}")
    let (cnOk, bnOk) ← curlRequest curl "GET" s!"{base}/cache/narinfo/{realizedHash}"
    unless cnOk == 200 && bnOk.contains realizedOut && bnOk.contains "\"narSize\":42" do
      throw (IO.userError s!"realized narinfo failed: {cnOk} {bnOk}")
    let (cnMiss, _) ← curlRequest curl "GET" s!"{base}/cache/narinfo/{missingHash}"
    unless cnMiss == 404 do throw (IO.userError s!"unrealized narinfo must be 404, got {cnMiss}")
    let (cnBad, _) ← curlRequest curl "GET" s!"{base}/cache/narinfo/{invalidHash}"
    unless cnBad == 400 do throw (IO.userError s!"non-Nix-base32 hash must be 400, got {cnBad}")
    -- Delete q/b (which owns run 2!), recreate q/b (must NOT resurrect old run history),
    -- and verify catalog traversal still resolves run 1 & run 2 (State.owners index stability).
    let (cdelb, _) ← curlRequest curl "POST" s!"{base}/jobsets/q/b/delete" (some "{}")
    unless cdelb == 200 do throw (IO.userError s!"delete jobset q/b with retained run failed: {cdelb}")
    let (creb, _) ← curlRequest curl "POST" s!"{base}/jobsets/q/b/config"
      (some "{\"project\":\"q\",\"name\":\"b\",\"enabled\":true,\"description\":\"\",\"source\":\"/src/b2\",\"evaluationArgs\":[],\"selections\":[{\"name\":[\"ci\",\"job\"],\"output\":\"out\"}],\"inputs\":[],\"schedulingShares\":1,\"checkInterval\":0}")
    unless creb == 200 do throw (IO.userError s!"recreate jobset q/b failed: {creb}")
    let (cqb, bqb) ← curlRequest curl "GET" s!"{base}/jobsets/q/b"
    unless cqb == 200 && bqb.contains "\"latest\":null" do
      throw (IO.userError s!"recreated q/b resurrected tombstoned run history: {cqb} {bqb}")
    let (ccat, bcat) ← curlRequest curl "GET" s!"{base}/catalog/page/16/first"
    unless ccat == 200 && bcat.contains s!"\"id\":{runIdB}" && bcat.contains s!"\"id\":{runIdA}" do
      throw (IO.userError s!"catalog after deleting q/b failed: {ccat} {bcat}")
    -- 10. Admin accounts, pauseEvaluations gate (404 unknown, 409 unforced, 202 forced), clearNonCurrentQueue
    let (ca, _) ← curlRequest curl "POST" s!"{base}/admin/accounts/alice"
      (some "{\"username\":\"alice\",\"fullName\":\"Alice\",\"email\":\"a@example.invalid\",\"roles\":[\"admin\"],\"enabled\":true}")
    unless ca == 200 do throw (IO.userError s!"upsert account failed: {ca}")
    let (cp, _) ← curlRequest curl "POST" s!"{base}/admin/pause" (some "{\"paused\":true}")
    unless cp == 200 do throw (IO.userError s!"pause failed: {cp}")
    let (cunk, _) ← curlRequest curl "POST" s!"{base}/jobsets/p/nope/trigger" (some "{\"force\":false}")
    unless cunk == 404 do throw (IO.userError s!"paused unknown jobset must return 404, got {cunk}")
    let (cblk, bblk) ← curlRequest curl "POST" s!"{base}/jobsets/p/a/trigger" (some "{\"force\":false}")
    unless cblk == 409 && bblk.contains "jobset_disabled" do
      throw (IO.userError s!"paused unforced trigger must return 409 jobset_disabled: {cblk} {bblk}")
    let (cforce, _) ← curlRequest curl "POST" s!"{base}/jobsets/p/a/trigger" (some "{\"force\":true}")
    unless cforce == 202 do throw (IO.userError s!"paused forced trigger failed: {cforce}")
    let (cres, _) ← curlRequest curl "POST" s!"{base}/admin/pause" (some "{\"paused\":false}")
    unless cres == 200 do throw (IO.userError s!"resume failed: {cres}")
    let (cclr, _) ← curlRequest curl "POST" s!"{base}/admin/clear-queue" (some "{}")
    unless cclr == 200 do throw (IO.userError s!"clear queue failed: {cclr}")
    let (cdproj, _) ← curlRequest curl "POST" s!"{base}/projects/empty/delete" (some "{}")
    unless cdproj == 200 do throw (IO.userError s!"delete empty project failed: {cdproj}")
    let (cdacc, _) ← curlRequest curl "POST" s!"{base}/admin/accounts/alice/delete" (some "{}")
    unless cdacc == 200 do throw (IO.userError s!"delete account failed: {cdacc}")

def main : List String → IO Unit
  | ["--routed-publication", phase, file] => checkRoutedPublication phase file
  | ["--client", perl, library, script] => checkClient perl library script
  | [curl] =>
    Persistent.checkConnection false *> Persistent.checkConnection true *> checkPersistentHistory *>
      checkOverlappingRetry curl *> checkAttemptEndpoint curl *> checkCommands curl *> checkInputs *>
      checkOperations *> checkDirect *> checkLocal *> checkActivities *> checkDurable *> checkEnrollment *>
      checkTriggerLookup *> checkParity curl
  | ["--attempt-logs", sqlite, database] => checkAttemptLogs sqlite database
  | ["--logs", nixStore, root] => checkLogs nixStore root
  | _ => throw (IO.userError
    "expected CURL, --client PERL LIB SCRIPT, --attempt-logs SQLITE DB, --logs NIX-STORE ROOT or --routed-publication PHASE CONFIG")
