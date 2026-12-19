import HydraWeb.Jobsets.Sharded
import HydraRegistryShardSQLite.Delegation
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraEvaluationSQLite.Journal
import HydraSqlSQLite.Client
import HydraSqlSQLiteLaws.Client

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
    let peer ← IO.asTask (prio := .dedicated) (do
      while !(← stopped.get) do
        let socket ← try listener.accept catch cause =>
          unless ← stopped.get do throw cause
          continue
        try
          H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor
        finally
          socket.close : Async Unit).block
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

-- A current claim must fence the old listener even when it is still
-- available. An incompatible successor must not replace the first citation.
private def reassign (sqlite dir : System.FilePath) (receipt : DurableReceipt)
    (plan : ShardConfig.Plan) (input : ParallelEvaluation.Input)
    (id : JournalAuthority.Id) (first : Journal.Store ByteArray ByteArray ByteArray) : IO Unit := do
  let db := dir / "authority"
  let registrations ← SQLiteRealizationRegistration.openRegistration sqlite (dir / "realizations") 100 200
  let some original := plan.workers[0]? | throw (IO.userError "missing worker")
  let geometry ← IO.ofExcept plan.geometry
  let some chunk := geometry.chunks[0]? | throw (IO.userError "missing chunk")
  let calls ← IO.mkRef 0
  let initial := Grpc.register _root_.Grpc.Server.empty ⟨fun a n k => do
    calls.modify (· + 1)
    first.reader.readPage a n k⟩ (some id)
  withPeer initial fun old => do
    let retained := { plan with workers := #[{ original with port := old.port.toNat }] }
    let cut ← (Sharded.coordinate sqlite db registrations receipt none none (some retained)
      (fun _ _ => throw (IO.userError "stop after registration"))).toBaseIO
    let #[(intent, key)] ← registrations.observe | throw (IO.userError "missing original registration")
    let citation ← IO.ofExcept (ShardAuthority.Materialize.SelectedIntent.report? intent)
    require (!cut.isOk && citation.assignment.epoch == 1 && citation.ordinal == 0 &&
      (← Sharded.evaluation sqlite db registrations receipt).status == .pending) "wrong interruption point"
    let scope := (Lean.toJson ((geometry.count, geometry.depth.toNat), chunk.val)).compress
    let checkpoint := ShardAuthority.SQLite.readStaticCheckpoint sqlite db citation.parent #[⟨"0", scope⟩]
    let start := (← checkpoint).history
    require (start == #[.command "web-shard.claim.0" (.claim "0" 0 citation.assignment.worker)
      (.assigned citation.assignment), .report citation citation]) "lost the initial claim or report"
    let reads ← calls.get
    let mut previous := id.val
    for (epoch, line) in [(1, changed), (2, job)] do
      let file := dir / toString epoch
      let next ← JournalAuthority.SQLite.provision sqlite file
      let journal ← SQLiteJournal.openProtected sqlite file next
      let profile := ParallelEvaluation.profileFor input geometry chunk original.profile next.val original.originStore
      let attempt : Attempt := ⟨receipt.attempt.invocation, epoch.toUInt64 + 1⟩
      let source := Profiles.journalBinding (profile.binding input.executable) input.operation
      require ((← journal.store.begin attempt source) == .created &&
        (← journal.store.append attempt 0 line.toUTF8) == .appended &&
        (← journal.store.«seal» attempt ⟨1, IetsJournal.encodeTerminal .completed⟩) == .sealed)
        "cannot seed replacement journal"
      let service ← Profiles.openService journal.store input.executable #[profile]
      let served ← IO.mkRef 0
      let pages := Grpc.register _root_.Grpc.Server.empty ⟨fun a n k => do
        served.modify (· + 1)
        journal.store.reader.readPage a n k⟩ (some next)
      withPeer (Grpc.Start.register pages service (some (next, journal.prelaunch))) fun endpoint => do
        let target := { original with authority := next.val, port := endpoint.port.toNat }
        let live := { plan with workers := #[target] }
        let request : ShardConfig.Reassignment := ⟨receipt.attempt.invocation.toNat, 0, epoch, previous, target⟩
        let coordinate := fun route requests => (Sharded.coordinate sqlite db registrations receipt none none
          (some route) (fun _ _ => pure ()) (replacements := requests)).toBaseIO
        let before := (← checkpoint).history
        let worker := (ShardAuthority.JournalBinding.Identity.ofAttempt next.val attempt target.originStore source).worker
        let assignment : ShardAuthority.SQLite.Assignment := ⟨epoch + 1, worker⟩
        let claim := before.push (.command ("web-shard.replace." ++ (Lean.toJson request).compress)
          (.claim "0" epoch worker) (.assigned assignment))
        let current := Hydra.Sql.SQLite.query sqlite db "SELECT epoch FROM hydra_shard_obligations"
        for wrong in [{ request with previous := "wrong" }, { request with expectedEpoch := epoch + 1 },
            { request with invocation := request.invocation + 1 },
            { request with target := { target with profile := "different" } }] do
          require (!(← coordinate live #[wrong]).isOk && (← current) == toString epoch)
            "an unrelated directive changed the assignment"
        require ((← served.get) == 0) "wrong directive reached the new journal"
        let result ← coordinate live #[request]
        require ((← current) == toString (epoch + 1)) "replacement did not advance the epoch"
        if epoch == 1 then
          let count ← served.get
          require (count > 0 && !(← coordinate live #[request]).isOk && (← served.get) > count)
            "exact replacement retry did not reread the conflicting journal"
          -- A stale command can record a permanent refusal. Its operation
          -- must remain independent of the eventual winner's settlement.
          let authority ← ShardAuthority.SQLite.openRegistry sqlite db (fun _ _ _ _ _ _ => pure false)
          let stale := authority.submit citation.parent.id "web-shard.terminal.0" (.abandon "0" citation.assignment)
          require ((← stale) == .recorded .refused && (← stale) == .replayed .refused)
            "old producer retired the replacement assignment"
          require (!result.isOk && !(← coordinate retained #[]).isOk && (← calls.get) == reads &&
            (← Sharded.evaluation sqlite db registrations receipt).status == .pending)
            "conflicting answer or fenced listener decided the parent"
          require ((← checkpoint).history == claim.push (.command "web-shard.terminal.0"
            (.abandon "0" citation.assignment) .refused)) "conflicting report or retry changed the order"
        else
          IO.ofExcept result
          require ((← Sharded.evaluation sqlite db registrations receipt).status == .succeeded)
            "compatible successor did not complete the parent"
          require ((← checkpoint).history == claim ++ #[
            .report { citation with assignment } citation,
            .command "web-shard.terminal.0.3" (.settle "0" assignment scope worker #[]) .settled])
            "replacement lost the physical submission or first citation"
        let #[(later, registration)] ← registrations.observe | throw (IO.userError "duplicate realization")
        require ((← IO.ofExcept (ShardAuthority.Materialize.SelectedIntent.report? later)) == citation &&
          registration == key) "replacement changed the citation or registration"
      previous := next.val

-- A copied journal can answer with identical authority, profile,
-- operation and attempt. Switch histories after the one-row probe or
-- only during the terminal confirmation for a reserved evaluator.
private def run (sqlite dir : System.FilePath) (prefixRows : Array String)
    (marker : Option IetsJournal.TerminalOutcome) (compatible : Bool) (reserved := false) (replace := false) : IO Unit := do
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
  if replace then return ← reassign sqlite dir receipt plan input id before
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
  IO.FS.withTempDir fun dir => run ⟨sqlite⟩ dir #[job] (some .completed) true (replace := true)
  IO.println "Moved shard checked the opening row and seal before dispatch and reserved settlement"
