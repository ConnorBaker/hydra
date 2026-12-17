import HydraElasticityPostgres.Managed
import HydraNixExecution.NativeResult
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Group
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
import HydraWeb.Jobsets.Durable
import Std.Async

/-! Read the fresh installation in ManagedGroupInstallation.lean through
a separate role without writer privileges. The fixture writer supplies
a synthetic native result. No live store is required. -/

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

def main (args : List String) : IO Unit := do
  let [psql, gateway, curl, dir, services, producer] := args
    | throw (IO.userError "expected psql gateway curl directory read-services producer")
  let directory := System.FilePath.mk dir
  let receipt ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "receipt.json")))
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
  let some (_, some (item, key)) ← ScheduledObservation.inspectGroup link
      (NamedPlacement.encodeOffer d.config.limits) scope trigger.token c.evaluationPlacement id
    | throw (IO.userError "missing grouped report")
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
  let config := Json.mkObj [("jobsets", .arr #[job]), ("remote", remote), ("groupedManaged", true)]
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
      (config.setObjVal! "groupedManaged" false, "expected one managed placement"),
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
  let showBuild := fun (status : String) (message : Option String) => do
    let page ← http invocation "200"
    let run ← IO.ofExcept (page.getObjVal? "run")
    let #[build] ← IO.ofExcept (run.getObjValAs? (Array Json) "builds")
      | throw (IO.userError "missing grouped build")
    let success := status == "succeeded"
    check ((build.getObjValAs? String "status").toOption == some status &&
      (build.getObjVal? "outputPath").toOption == some (if success then toJson output else .null) &&
      (build.getObjVal? "worker").toOption == some (if success then toJson "claimant 20" else Json.null) &&
      (build.getObjVal? "publication").toOption == some Json.null &&
      message.all (fun part => (build.getObjValAs? String "message").toOption.any (fun (s : String) => s.contains part)))
      s!"changed grouped observation: {build.compress}"
    return build
  let tx := (c.destination.ledger.connection psql).transaction
  let fleet : WarmPool.Postgres.Config := ⟨c.destination.ledgerHistory, c.wireHistory, c.destination.pool,
    c.destination.resourceLimits, c.scope, #[19, 20]⟩
  let proc ← IO.Process.spawn command
  try
    for _ in [:200] do
      if (← request (invocation + 1)).exitCode == 0 then break
      IO.sleep 50
    discard <| http (invocation + 1) "404"
    let pending := fun text => discard <| showBuild "pending" (some text)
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
