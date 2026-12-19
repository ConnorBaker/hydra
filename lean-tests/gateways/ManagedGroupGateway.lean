import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraDeliveryFiles.NamedDelivery.Files
import HydraDelivery.NamedDelivery.Issuance
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraElasticityPostgres.Managed
import HydraNixExecution.NativeResult
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
import HydraWeb.Jobsets.Durable
import Std.Async
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.GroupObservation
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation.Result

/-! Read the fresh installation in ManagedGroupInstallation.lean through
a separate role without writer privileges. The fixture writer supplies
a synthetic native result in the default mode. Two additional arguments
select a live receiving store after the grouped issuer fixture.
The successor mode uses the restarted evaluator capacity fixture. -/

open Lean Hydra Hydra.Controller Hydra.Completion Std.Async Std.Net
open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres.ManagedObservation
open WarmPool.Postgres

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def output := "/nix/store/00000000000000000000000000000000-result"

private def payload (h : Agent.Control.DispatchHandle) : IO ByteArray := do
  let d := h.dispatch
  let (_, work) ← IO.ofExcept (Agent.LaunchDescriptor.NamedCapacity.interpret d.descriptor)
  let result : Agent.NativeResult.Result :=
    ⟨work.derivationPath, "out", "local", "/nix/store", output, "fixture", 7⟩
  let binding := Json.mkObj [("request", toJson h.key.request), ("generation", toJson h.key.generation),
    ("claimant", toJson d.claimant), ("operation", toJson d.operation),
    ("assignment", toJson d.assignment), ("descriptor", toJson d.descriptor)]
  let bytes := (Json.mkObj [("binding", binding), ("version", toJson 1), ("result", toJson result)]).compress.toUTF8
  check (Agent.NativeResult.read h bytes .named).isSome "invalid synthetic native result"
  return bytes

-- Reopen the actual receiver provisioned by grouped-issue. Only the
-- test harness can change the journal view or inspect the local order.
open NamedDelivery Store in
private def publication (work nixStore file : System.FilePath) (config remote service : Json)
    (command : IO.Process.SpawnArgs) (ready : IO Unit) (build : IO Json)
    (tx : Sql.Postgres.Transaction) : IO Unit := do
  let profile ← IO.ofExcept (Json.parse (← IO.FS.readFile (work / "publication.json")))
  let event : Issuance.Stored ← Command.readExact (work / "order.issuance")
  let order := event.order
  let claim ← IO.ofExcept order.check
  let reference ← IO.FS.readFile (work / "reference")
  let some bin := nixStore.parent | throw (IO.userError "missing Nix directory")
  let (registry, _) ← Retention.openLocal (bin / "nix") ⟨nixStore, "local"⟩
    (work / "pins") claim.destination "/nix/store"
  let receive ← NamedReceipt.Receiver.openCallWith order registry (fun _ _ _ => pure ())
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
  let port := (← listener.getSockName).port
  listener.listen 1
  let journal := Json.mkObj [("postgres", service), ("identity", ← IO.ofExcept (profile.getObjVal? "identity")),
    ("directory", order.directory)]
  let endpoint := Json.mkObj [("receiver", order.receiver), ("host", "127.0.0.1"), ("port", toJson port.toNat),
    ("deadlineMs", 5000), ("maxBytes", 1048576), ("journal", journal)]
  let write := fun p => IO.FS.writeFile file
    (config.setObjVal! "remote" (remote.setObjVal! "namedPublication" p)).compress
  write (endpoint.setObjVal! "acknowledgements" (.arr #[]))
  let mixed ← IO.Process.output command
  check (mixed.exitCode != 0 && mixed.stderr.contains "choose exactly one") "accepted mixed publication sources"
  write endpoint
  let proc ← IO.Process.spawn command
  try
    ready
    let actions ← IO.mkRef (#[] : Array Action)
    let handler := NamedDelivery.Grpc.handler 1048576 fun request => do
      actions.modify (·.push request.action)
      return ← receive request
    let accepted ← listener.accept.asTask
    let peer ← IO.asTask (prio := .dedicated) (do
      let socket ← Async.ofAsyncTask accepted
      try H2.serveTransportAsync (H2.tcpTransportAsync socket) handler
      finally socket.close : Async Unit).block
    let checkBuild := fun (confirmed : Bool) => do
      let row ← build
      let expected := if confirmed then Json.mkObj [("destination", order.receiver),
        ("retained", true), ("message", .null)] else Json.null
      check ((row.getObjValAs? String "status").toOption == some "succeeded" &&
        (row.getObjValAs? String "worker").toOption == some "claimant 20" &&
        (row.getObjValAs? String "outputPath").toOption == some claim.root.path &&
        (row.getObjVal? "publication").toOption == some expected) s!"wrong grouped publication: {row}"
    try
      -- Substitute relations on this disposable database. Keep both
      -- original append-only tables intact, including the confirmation.
      let hide := fun (table columns : String) => do
        let name := "hydra_named_publication." ++ table
        discard <| tx s!"ALTER TABLE {name} RENAME TO saved;
          CREATE VIEW {name} AS SELECT {columns} FROM hydra_named_publication.saved" false
        try
          checkBuild false
          check (← actions.get).isEmpty "contacted receiver for an unconfirmed or crossed issue"
        finally
          discard <| tx s!"DROP VIEW {name}; ALTER TABLE hydra_named_publication.saved RENAME TO {table}" false
      hide "confirmations" "slot, NULL::bytea AS report"
      let #[a, b] := event.citation.offers | throw (IO.userError "missing grouped citation")
      let crossed := {event with citation := {event.citation with offers := #[{a with operation := 999}, b]}}
      let bytes := Sql.encodeBlob (toJson crossed).compress.toUTF8
      hide "issues" s!"slot, decode('{bytes}', 'hex') AS event"
      checkBuild true
      check ((← actions.get) == #[.observe reference]) "wrong receiver action or reference"
    finally
      listener.close
      IO.cancel peer
    checkBuild false
    IO.println "Grouped publication required the complete journal citation and fresh receiving evidence"
  finally
    if (← proc.tryWait).isNone then proc.kill
    discard proc.wait

def main (args : List String) : IO Unit := do
  let psql :: gateway :: curl :: dir :: services :: producer :: more := args
    | throw (IO.userError "expected psql gateway curl directory read-services producer")
  let directory := System.FilePath.mk dir
  let successor := more == ["successor"]
  let path := if successor then directory / "fresh" / "config.json" else directory / "receipt.json"
  let receipt ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let raw ← IO.ofExcept (receipt.getObjVal? "managedWarmQueue")
  let c : ScheduledConfig.Config ← IO.ofExcept (fromJson? raw)
  let scope := (toJson ("demo", "ci")).compress
  let e ← c.evaluator.open psql #[scope] .ordinary
  let d ← c.destination.open psql #[] .managedWarm
  let link : ManagedWarm.GroupLink := ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩,
    ⟨fun sql _ => d.ledger sql, fun sql _ => d.ledger sql, d.config⟩, ⟨c.wireHistory, c.scope⟩, c.rule⟩
  let trigger ← Reconcile.groupTrigger link scope "ready".toUTF8 c.evaluationPlacement
  let some bytes := String.fromUTF8? trigger.run.binding | throw (IO.userError "invalid trigger")
  let registration : Web.Jobsets.LaunchBinding ← IO.ofExcept (Json.parse bytes >>= fromJson?)
  let some epoch := registration.producer.historyEpoch | throw (IO.userError "missing epoch")
  let id ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  let render := NamedPlacement.encodeOffer d.config.limits
  let child ← if successor then do
      let peer ← IO.ofExcept (receipt.getObjVal? "managedSuccessor")
      let target ← IO.ofExcept (Evaluator.JournalAuthority.parse (← IO.ofExcept (peer.getObjValAs? String "authority")))
      let seen ← Successor.Observation.inspectGroup link render scope trigger.token c.evaluationPlacement id target
      pure (seen.bind (·.2))
    else do
      let seen ← ScheduledObservation.inspectGroup link render scope trigger.token c.evaluationPlacement id
      pure (seen.bind (·.2))
  let some (item, key) := child | throw (IO.userError "missing grouped report")
  let initial ← observe d.ledger d.config c.wireHistory c.scope c.rule item key
  let #[a, b] := (Array.ofFn initial.inputs).map (·.call) | throw (IO.userError "expected two placements")
  check (a.operation == 81 && b.operation == 82 && b.request.claimant == 20) "wrong placement order"
  let ro := fun (name : String) => toJson (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let history := fun role registry ledger => do
    let h ← IO.ofExcept (raw.getObjVal? role)
    return (h.setObjVal! "registry" (ro registry)).setObjVal! "ledger" (ro ledger)
  let queue := (raw.setObjVal! "evaluator" (← history "evaluator" "source" "ledger")).setObjVal!
    "destination" (← history "destination" "managed" "managed")
  let job := Json.mkObj [("project", "demo"), ("name", "ci"), ("source", toJson registration.source),
    ("selections", toJson registration.selections)]
  let remote := Json.mkObj [("managedWarmQueue", queue),
    ("registry", .mkObj [("backend", "postgres"), ("postgres", ro "source"), ("executable", toJson psql)]),
    ("evaluator", .mkObj [("authority", toJson id.val), ("host", "127.0.0.1"),
      ("port", ← IO.ofExcept (receipt.getObjVal? "port")), ("iets", toJson producer)]),
    ("profiles", .arr #[.mkObj [("project", "demo"), ("jobset", "ci"), ("profile", "source")]])]
  let base := Json.mkObj [("jobsets", .arr #[job]), ("remote", remote), ("groupedManaged", true)]
  let pin := fun a => base.setObjVal! "managedSuccessor" (.mkObj [("authority", toJson (a : String))])
  let config ← if successor then do
      pure (base.setObjVal! "managedSuccessor" (← IO.ofExcept (receipt.getObjVal? "managedSuccessor")))
    else pure base
  let file := directory / "gateway.json"
  let socket ← TCP.Socket.Server.mk
  let port ← try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    pure (← socket.getSockName).port
  finally socket.close
  let command : IO.Process.SpawnArgs := {cmd := gateway, args := #[file.toString, toString port]}
  let replace := fun q => config.setObjVal! "remote" (remote.setObjVal! "managedWarmQueue" q)
  let reversed := {c.rule with placements := c.rule.placements.reverse}
  for (bad, reason) in [
      (pin id.val, "expected a distinct successor authority"),
      (base.setObjVal! "groupedManaged" false, "expected one managed placement"),
      (replace (queue.setObjVal! "readRouteHolds" true), "expected one dedicated managed group"),
      (config.setObjVal! "remote" (remote.setObjVal! "namedPublication" (.mkObj [])),
        "groupedManaged requires one managedWarmQueue"),
      (replace (queue.setObjVal! "rule" (toJson reversed)), "scheduled group transfer policy differs")] do
    IO.FS.writeFile file bad.compress
    let invalid ← IO.Process.output command
    check (invalid.exitCode != 0 && invalid.stderr.contains reason) s!"missing {reason}: {invalid.stderr}"
  IO.FS.writeFile file config.compress
  let url := s!"http://127.0.0.1:{port}/api/v1/jobsets/demo/ci/runs/{epoch}/"
  let request := fun n => IO.Process.output {
    cmd := curl
    args := #["-q", "-s", "--max-time", "20", "-w", "\n%{http_code}", url ++ toString (n : UInt64)]}
  let http := fun n status => do
    let out ← request n
    let [body, code] := out.stdout.trimAscii.toString.splitOn "\n" | throw (IO.userError "no HTTP reply")
    check (code == status) s!"unexpected HTTP {code}: {body}"
    IO.ofExcept (Json.parse body)
  let invocation := trigger.run.attempt.invocation
  let ready : IO Unit := do
    for _ in [:200] do
      if (← request (invocation + 1)).exitCode == 0 then break
      IO.sleep 50
    discard <| http (invocation + 1) "404"
  let readRun : IO Json := do
    let run ← IO.ofExcept ((← http invocation "200").getObjVal? "run")
    if successor then
      let evaluation ← IO.ofExcept (run.getObjVal? "evaluation")
      check ((evaluation.getObjValAs? String "status").toOption == some "pending" &&
        (evaluation.getObjValAs? String "message").toOption != some "Awaiting an evaluator grant")
        s!"lost the replacement grant or inferred evaluator completion: {evaluation.compress}"
    return run
  let buildRow : IO Json := do
    let run ← readRun
    let #[build] ← IO.ofExcept (run.getObjValAs? (Array Json) "builds")
      | throw (IO.userError "missing grouped build")
    return build
  let tx := (c.destination.ledger.connection psql).transaction
  if let [work, nixStore] := more then
    return ← publication work nixStore file config remote (ro "managed") command ready buildRow tx
  check (more.isEmpty || successor) "expected successor or optional issuer directory and nix-store"
  if successor then
    for crossed in [base, pin (← Evaluator.JournalAuthority.fresh).val] do
      IO.FS.writeFile file crossed.compress
      let proc ← IO.Process.spawn command
      try
        ready
        discard <| http invocation "500"
      finally
        if (← proc.tryWait).isNone then proc.kill
        discard proc.wait
    IO.FS.writeFile file config.compress
  let showBuild := fun (status : String) (message : Option String) => do
    let build ← buildRow
    let success := status == "succeeded"
    check ((build.getObjValAs? String "status").toOption == some status &&
      (build.getObjVal? "outputPath").toOption == some (if success then toJson output else .null) &&
      (build.getObjVal? "worker").toOption == some (if success then toJson "claimant 20" else Json.null) &&
      (build.getObjVal? "publication").toOption == some Json.null &&
      message.all (fun part => (build.getObjValAs? String "message").toOption.any (fun (s : String) => s.contains part)))
      s!"changed grouped observation: {build.compress}"
    return build
  let fleet : WarmPool.Postgres.Config := ⟨c.destination.ledgerHistory, c.wireHistory, c.destination.pool,
    c.destination.resourceLimits, c.scope, #[19, 20]⟩
  let proc ← IO.Process.spawn command
  try
    ready
    let pending := fun text => discard <| showBuild "pending" (some text)
    pending "No scheduler entry"
    if successor then
      let ledger := (c.evaluator.ledger.connection psql).transaction
      let hide := fun (db : Sql.Postgres.Transaction) (name filter : String) (read : IO Unit) => do
        let t := "hydra_resource_reserved." ++ name
        discard <| db s!"ALTER TABLE {t} RENAME TO hidden_{name};
          CREATE VIEW {t} AS SELECT * FROM hydra_resource_reserved.hidden_{name} WHERE {filter}" false
        try read
        finally discard <| db s!"DROP VIEW {t};
          ALTER TABLE hydra_resource_reserved.hidden_{name} RENAME TO {name}" false
      let waiting : IO Unit := do
        let run ← readRun
        let builds ← IO.ofExcept (run.getObjValAs? (Array Json) "builds")
        check builds.isEmpty "missing delivery exposed a grouped child"
      let broken := discard (http invocation "500")
      hide ledger "successor_delivery" "false" do
        waiting
        hide ledger "successor_selection" "false" waiting
      hide ledger "successor_selection" "false" broken
      hide tx "proposal_enrollment" "operation <> 82" broken
      pending "No scheduler entry"
    let pool ← Managed.reopen tx fleet 20
    let .grant (.recorded .rejected) ← pool.store.grant key a.operation a.request
      | throw (IO.userError "expected first placement refusal")
    pending "A placement was refused. No scheduler entry"
    pool.store.reserve key
    pending "A placement was refused. The realization is pending"
    let .grant (.recorded (.granted 0)) ← pool.store.grant key b.operation b.request
      | throw (IO.userError "expected second assignment")
    pending "Execution is unconfirmed"
    let h := dispatch b 0
    let gate ← Managed.openLedger tx fleet
    let original ← IO.ofExcept (Agent.WorkerInstance.parse "original")
    let replacement ← IO.ofExcept (Agent.WorkerInstance.parse "replacement")
    let occurrence : Agent.Recovery.ExecutionIdentity := ⟨"boundary", "original-claim"⟩
    gate.reopen 20 original
    let .acquired ← pool.claimAt (fleet.route 20) original key h.dispatch occurrence
      | throw (IO.userError "missing current actor claim")
    let bytes ← payload h
    let .committed ← pool.store.resolve key 20 0 (.succeeded bytes)
      | throw (IO.userError "missing terminal success")
    let saved ← showBuild "succeeded" none
    let some journal := pool.journal.managed | throw (IO.userError "missing managed journal")
    let .claimed ← pool.journal.retire key h.dispatch | throw (IO.userError "missing retirement")
    check (← journal.recordQuiet key h.dispatch ⟨occurrence, "whole-action-joined"⟩) "missing drain evidence"
    check (← pool.store.release key 0) "missing release"
    gate.reopen 20 replacement
    check ((← Managed.admitted tx fleet 20) == some replacement) "missing replacement"
    check ((← showBuild "succeeded" none) == saved) "replacement changed historical result"
    -- Simulate a different terminal observation and crossed historical
    -- bytes on this isolated fixture only. Restore the exact receipt.
    let alter := fun (state : String) (reference : Option ByteArray) => do
      let value := reference.elim "NULL" fun ref => s!"decode('{Sql.encodeBlob ref}', 'hex')"
      discard <| tx s!"UPDATE hydra_resource_reserved.recoverable_requests
        SET state = '{state}', success_reference = {value}
        WHERE request_id = {key.request} AND generation = {key.generation}" false
    try
      alter "failed" none
      discard <| showBuild "failed" none
      alter "succeeded" (some (← payload (dispatch a 0)))
      discard <| http invocation "500"
    finally
      alter "succeeded" (some bytes)
    check ((← showBuild "succeeded" none) == saved) "lost original historical result"
    IO.println "Grouped historical gateway retained the second dispatch across settlement and replacement"
  finally
    if (← proc.tryWait).isNone then proc.kill
    discard proc.wait
