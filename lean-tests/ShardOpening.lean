import HydraWeb.Jobsets.Sharded
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraEvaluationRpc.Grpc
import HydraEvaluationSQLite.Journal
import HydraSqlSQLite.Client

open Hydra.Evaluator Std.Async Std.Net
open Hydra.Evaluator.Journal (Attempt)

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def withPeer (server : _root_.Grpc.Server) (run : Grpc.Endpoint → IO Unit) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 endpoint ← listener.getSockName | throw (IO.userError "expected an IPv4 report fixture")
    let stopped ← IO.mkRef false
    let peer ← IO.asTask (prio := .dedicated) do
      while !(← stopped.get) do
        match ← listener.accept.block.toBaseIO with
        | .error cause => unless ← stopped.get do throw cause
        | .ok socket =>
          try
            (H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor).block
          finally
            socket.close
    -- A deadline can close the socket while the peer is still writing.
    -- Preserve the caller's failure alongside any resulting peer error.
    let result ← (run ⟨"127.0.0.1", endpoint.port, 120000⟩).toBaseIO
    stopped.set true
    listener.close
    match result, ← IO.wait peer with
    | .error caller, .error responder =>
      throw (IO.userError s!"report caller: {caller}\nreport peer: {responder}")
    | .error cause, _ | _, .error cause => throw cause
    | _, _ => pure ()
  finally
    listener.close

open Hydra.Controller Hydra.Web.Jobsets

private def job := r#"{"attrPath":["job"],"drvPath":"retained.drv","outputs":{"out":null}}"#
private def changed := r#"{"attrPath":["job"],"drvPath":"changed.drv","outputs":{"out":null}}"#

-- A copied journal can answer with identical authority, profile,
-- operation and attempt. Switch histories after the one-row probe or
-- only during the terminal confirmation for a reserved evaluator.
private def run (sqlite dir : System.FilePath) (prefixRows : Array String)
    (marker : Option IetsJournal.TerminalOutcome) (compatible : Bool) (reserved := false) : IO Unit := do
  let first := dir / "first"
  let second := dir / "second"
  let id ← JournalAuthority.SQLite.provision sqlite first
  let worker : ShardConfig.Worker := ⟨id.val, "127.0.0.1", 1, "store", "profile"⟩
  let plan : ShardConfig.Plan := ⟨"snapshot", "context", "/bin/iets", 1, 1, #[worker], none⟩
  let operation := ByteArray.mk (Array.replicate 32 7)
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite (dir / "registry")
  let definition : Jobset := {
    project := "p", name := "main", source := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-snapshot/jobs.nix"
    selections := #[⟨["job"], "out"⟩] }
  let pool ← if reserved then
    EvaluationAdmission.openSQLite sqlite (dir / "registry")
      (some (⟨"test", 1⟩, #[id.val]))
  else pure none
  let durable ← openDurable #[definition] registry fun _ =>
    pure { profile := "sharded", journalSource := "source".toUTF8, operation := some operation, shards := some plan }
  let .accepted receipt false ← durable.register ("p", "main") "test" false
    | throw (IO.userError "missing trigger")
  let input : ParallelEvaluation.Input := {
    invocation := ShardAuthority.Materialize.parentId receipt.attempt
    source := receipt.binding.source
    snapshot := plan.snapshot.toUTF8
    context := plan.context.toUTF8
    executable := plan.iets
    args := receipt.binding.arguments.pop
    operation := some operation }
  let geometry ← IO.ofExcept plan.geometry
  let some chunk := geometry.chunks[0]? | throw (IO.userError "no first shard")
  let attempt := Sharded.producerAttempt receipt geometry chunk
  let origin := ParallelEvaluation.attributionFor input chunk attempt worker.profile id.val worker.originStore
  if let some slots := pool then
    -- Hold a grant for the original authority. The setup peer serves no Start
    -- method, so the grant survives without admitting a new process.
    let some expected := input.profileBindingFrom origin.binding | throw (IO.userError "wrong profile")
    let initial := Grpc.register _root_.Grpc.Server.empty ⟨fun _ _ _ => pure .unknown⟩ (some id)
    withPeer initial fun ep => do
      let producer ← slots.producer worker.authority ep ⟨attempt, worker.profile⟩ expected operation
      discard producer.openJournal.toBaseIO
      producer.checkOpen
  let before := (← SQLiteJournal.openProtected sqlite first id).store
  require ((← before.begin attempt origin.binding) == .created) "missing journal"
  IO.FS.writeBinFile second (← IO.FS.readBinFile first)
  let later := (← SQLiteJournal.openProtected sqlite second id).store
  for (payload, i) in prefixRows.zipIdx do
    require ((← before.append attempt i payload.toUTF8) == .appended) "missing probe row"
  if let some outcome := marker then
    require ((← before.«seal» attempt ⟨prefixRows.size, IetsJournal.encodeTerminal outcome⟩) == .sealed)
      "could not seal original journal"
  require ((← later.append attempt 0 job.toUTF8) == .appended) "missing stream row"
  require ((← later.«seal» attempt ⟨1, IetsJournal.encodeTerminal .completed⟩) == .sealed) "stream not sealed"
  let reads ← IO.mkRef 0
  let server := Grpc.register _root_.Grpc.Server.empty ⟨fun a n k => do
    let count ← reads.modifyGet fun i => (i, i + 1)
    let switched := if reserved then count == 2 else count > 0
    (if switched then later else before).reader.readPage a n k⟩ (some id)
  let registrations ← SQLiteRealizationRegistration.openRegistration sqlite (dir / "realizations") 100 200
  let sent ← IO.mkRef 0
  withPeer server fun ep => do
    let live := { plan with workers := #[{ worker with port := ep.port.toNat }] }
    let result ← (Sharded.coordinate sqlite (dir / "authority") registrations receipt pool none (some live)
      (fun _ _ => sent.modify (· + 1))).toBaseIO
    let calls ← reads.get
    let count ← sent.get
    let rows ← registrations.observe
    let status ← Sharded.evaluation sqlite (dir / "authority") registrations receipt
    if reserved then
      let held ← Hydra.Sql.SQLite.query sqlite (dir / "registry")
        "SELECT slot_held FROM hydra_scoped_reserved_evaluation_grants"
      require (held == (if compatible then "0" else "1")) "incorrect evaluation capacity release"
    if compatible then
      require (result.isOk && status.status == .succeeded && count == 1 && rows.size == 1)
        "compatible opening blocked"
    else
      require (!result.isOk && status.status == .pending && calls == (if reserved then 3 else 2) &&
        count == 0 && rows.isEmpty) "crossed journal reached registration"

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected SQLite")
  for (rows, marker, ok) in [(#[changed], some IetsJournal.TerminalOutcome.completed, false),
      (#[" " ++ job], some .completed, false), (#[job], some (.commandFailed 1 "earlier"), false),
      (#[], some .completed, false), (#[], none, true), (#[job], none, true), (#[job], some .completed, true)] do
    IO.FS.withTempDir fun dir => run ⟨sqlite⟩ dir rows marker ok
  for (row, outcome, ok) in [(job, IetsJournal.TerminalOutcome.completed, true),
      (job, .commandFailed 1 "earlier", false), (changed, .completed, false)] do
    IO.FS.withTempDir fun dir => run ⟨sqlite⟩ dir #[row] (some outcome) ok true
  IO.println "Moved shard checked the opening row and seal before dispatch and reserved settlement"
