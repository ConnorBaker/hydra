import HydraAdmissionSQLite.GrantProposalJournal
import HydraQueueSQLite.JointRealizationConsumer
import HydraQueueSQLite.DurableQueue.Identity
import HydraQueueSQLite.DurableQueue.Capacity
import HydraQueue.DurableQueue.EnrollmentPlacements
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLite.JournalAuthority
import HydraWorkerServer.Grpc.Joint
import HydraNixExecution.NixExecutionBoundary.NamedExecution
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRpc.Grpc
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.Store
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraEvaluationRpc.Grpc.Endpoint
import HydraWeb.Jobsets.NativeWorker
import HydraWorkerServerLaws.Grpc
import HydraWebGatewayLaws.Jobsets.ShardReattachment
import HydraCompletionSQLiteLaws.Store

namespace HydraManagedNixEvidenceTest

open Hydra Hydra.Agent
open Hydra.Agent.Grpc
open Hydra.Completion
open Hydra.Evaluator.Grpc (Endpoint)

private abbrev Ledger := ReservedEvidenceStore UInt64 UInt64 String ByteArray

private def profile := "dynamic-managed"
private def key : Key := ⟨11, 0⟩
private def waiting : Key := ⟨12, 0⟩

private def expect [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def setup (sqlite database : System.FilePath) (pool system : String) (port : UInt16)
    (nix nixStore : System.FilePath) : IO Unit := do
  discard <| Hydra.Controller.SQLiteJobsetRunRegistry.openRegistry sqlite database
  discard <| Hydra.Controller.SQLiteRealizationRegistration.openRegistration sqlite database 0 100
  discard <| Hydra.Completion.SQLite.openGuardedStore sqlite database
  let route : Hydra.Web.Jobsets.NativeWorker.Config := {
    name := pool
    host := "127.0.0.1"
    port := port.toNat
    profiles := #[]
    dynamicScope := some ⟨profile, "local", "local", #[system]⟩
  }
  let tools : Hydra.Web.Jobsets.Tools := ⟨"unused-evaluator", nix, nixStore, "local", "/nix/store"⟩
  discard <| Hydra.Web.Jobsets.NativeWorker.openSQLite sqlite database pool 1 route tools

private def command (endpoint : Endpoint) (scope : String) (handle : DispatchHandle)
    (operation : Command) : IO Reply := do
  let deadline ← endpoint.deadline
  match ← callVia (endpoint.callBefore deadline) ⟨handle, operation⟩ scope with
  | .ok reply => return reply
  | .error (.transport cause) => throw cause
  | .error (.status status) => throw (IO.userError status.message)
  | .error (.invalidRequest why) | .error (.invalidReply why) => throw (IO.userError why)

private def held (ledger : Ledger) (request : Key) : IO Unit :=
  (do expect "exact capacity hold" (← ledger.held) #[(request, 0)])

private def grant (ledger : Ledger) (request : Key) (descriptor : String) : IO ReservedGrant.Result := do
  ledger.reserve request
  ledger.grant request 0 ⟨0, none, descriptor⟩

private def retained (ledger : Ledger) (handle : DispatchHandle) (evidence : Evidence) : IO ByteArray := do
  let .terminal (.succeeded bytes) ← ledger.read handle.key
    | throw (IO.userError "successful result has no retained evidence")
  let some result := NativeResult.read handle bytes
    | throw (IO.userError "stored evidence does not interpret the exact original launch")
  expect "receipt's learned result" result.result.evidence evidence
  expect "canonical receipt bytes" result.encode.data bytes.data
  return bytes

private def awaitEvidence (send : Command → IO Reply) (expected : Evidence) : IO Unit := do
  for _ in [:300] do
    match ← send .observe with
    | .observation (some ⟨_, some (.ok actual)⟩) =>
      expect "cold result learned the exact named path" actual expected
      return ()
    | .observation (some ⟨_, none⟩) => IO.sleep 50
    | other => throw (IO.userError s!"unexpected observation: {repr other}")
  throw (IO.userError "the managed execution did not return its checked result")

namespace Demand
export Hydra.Agent.NixExecutionBoundary.NamedDemand (Work Local encode readReference openSession subject confirm)
end Demand

private def joint (mode : String) (sqlite state : System.FilePath) (drv : String)
    (nix nixStore manager helper : System.FilePath) : IO Unit := do
  let directory := state / "boundary"
  let database := state / "history.sqlite"
  let work : Demand.Work := ⟨drv, [("dev", none), ("out", none)]⟩
  let descriptor ← IO.ofExcept (Demand.encode work)
  unless (LaunchDescriptor.decode descriptor).toOption.isNone &&
      [[], ["dev", "dev"], ["out", "dev"], ["out,dev"], ["*"]].all (fun names =>
        (Demand.encode ⟨drv, names.map (·, none)⟩).toOption.isNone) do
    throw (IO.userError "joint descriptor crossed versions or accepted malformed selection")
  let h : DispatchHandle := ⟨key, ⟨0, 0, 0, descriptor⟩⟩
  let target : Demand.Local := ⟨⟨directory, nix, manager, helper, ()⟩, nixStore⟩
  let ledger ← ReservedSQLite.openEvidenceStore sqlite database "joint" 1
  let launches ← Recovery.openEvidenceSQLite sqlite database ledger.lineage
  if mode == "build" then
    discard <| ExecutionBoundary.Boundary.openNew directory
    expect "joint grant" (← grant ledger key descriptor) (.grant (.recorded (.granted 0)))
  let session ← Demand.openSession target ledger launches
  if mode == "replay" then
    let some answer ← session.committed h | throw (IO.userError "missing historical joint receipt")
    IO.println (Lean.toJson answer).compress
    return
  expect "joint bind" (← session.worker.bind h) .bound
  if mode == "build" then
    expect "joint start" (← session.worker.start h) .started
    for _ in [:600] do
      if let some ⟨_, some result⟩ ← session.worker.observe h then
        let text ← IO.ofExcept result
        IO.println text
        return
      IO.sleep 50
    throw (IO.userError "joint build did not return")
  let some original ← session.retained h | throw (IO.userError "missing independent protected terminal")
  let other := { h with dispatch := { h.dispatch with operation := 1 } }
  unless (← session.retained other).isNone &&
      (Demand.readReference (Demand.subject session.origin session.directory.name other)
        original.reference).isNone do
    throw (IO.userError "wrong operation recovered the same occurrence")
  if mode == "changed" then
    let .error cause ← (session.complete h original.reference).toBaseIO | throw (IO.userError "expected changed root rejection")
    unless cause.toString.contains "missing references or changed root identities" do throw cause
    expect "changed NAR leaves decision pending" (← ledger.readStatus key) .pending
    held ledger key
    return
  unless mode == "complete" do throw (IO.userError "unknown joint test mode")
  let captured ← Store.PublicationEvidence.capture nix target.client
    ⟨session.directory.name, "test", "/nix/store"⟩ original.roots
  let [dev, output] := original.rows | throw (IO.userError "wrong named row count")
  let some base := (System.FilePath.mk drv).fileName | throw (IO.userError "missing drv basename")
  let doc ← IO.ofExcept (Lean.Json.parse original.derivation)
  let declarations ← IO.ofExcept do
    let entry ← (← doc.getObjVal? "derivations").getObjVal? base
    let sibling ← (← entry.getObjVal? "outputs").getObjVal? "extra"
    sibling.getObjValAs? String "path"
  let #[report] ← IO.ofExcept ((Lean.Json.parse original.report).bind Lean.Json.getArr?)
    | throw (IO.userError "expected one terminal report")
  let inspect := fun paths =>
    let changed := Lean.Json.arr #[report.setObjVal! "outputs" (Lean.Json.mkObj paths)]
    work.interpret target.client original.derivation changed.compress
  let selected := [("dev", Lean.toJson dev.path), ("out", Lean.toJson output.path)]
  unless (inspect selected).isOk && (inspect selected.tail).toOption.isNone &&
      (inspect (("extra", Lean.toJson ("/nix/store/" ++ declarations)) :: selected)).toOption.isNone do
    throw (IO.userError "terminal report accepted incomplete or extra names")
  let check := fun rows => (Demand.confirm original.owner { original with rows } target.client captured).isSome
  unless check original.rows && !check [dev] && !check [dev, output, output] &&
      !check [{ dev with narHash := "wrong" }, output] &&
      !check [{ dev with narSize := dev.narSize + 1 }, output] &&
      !check [{ output with name := dev.name }, { dev with name := output.name }] &&
      !check [{ dev with name := "extra" }, output] do
    throw (IO.userError "joint terminal evidence accepted a changed selection")
  let some committed ← session.complete h original.reference | throw (IO.userError "no committed joint receipt")
  expect "guarded joint bytes" committed.reference.data original.reference.data
  let some .quiescent ← session.worker.confirmQuiescence h | throw (IO.userError "missing joint quiescence")
  expect "joint settlement" (← session.worker.settle h) (.settled true)
  IO.println (Lean.toJson committed).compress

-- Only the evaluator side is staged here. The scheduler must obtain
-- the child grant from its own admission loop after this process exits.
open Lean (Json toJson) in
open Hydra.Controller Hydra.Evaluator RemoteEvaluationWork in
private def scheduledSeed (sqlite state : System.FilePath) (drv : String) (port : UInt16)
    (target : NamedEvaluationMaterialization.Joint.Target) : IO Unit := do
  let registrations := state / "registrations.sqlite"
  let reports := state / "reports.sqlite"
  let parent := state / "parent.sqlite"
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]
  let store ← ResourceReservedSQLite.openStore sqlite parent "eval" limits
  let some lineage := store.authority.lineage | throw (IO.userError "missing evaluator ledger")
  let runs ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  discard <| SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  DurableQueue.Capacity.Mode.bind (.named limits) sqlite parent
  discard <| SQLiteGrantProposalJournal.openJournal sqlite parent "eval"
  DurableQueue.SQLiteIdentity.bind sqlite registrations parent true
  let scope ← ReservationScope.readNamedSQLite sqlite parent
  DurableQueue.SQLiteIdentity.pin sqlite registrations scope
  let id ← JournalAuthority.SQLite.provision sqlite reports
  let source ← SQLiteJournal.openProtected sqlite reports id
  let p : Profiles.Profile := { key := "ci", source := "jobs.nix" }
  let rule : NamedEvaluationMaterialization.Joint.Rule :=
    ⟨id.val, p.key, ["ci", "pkg"], ["dev", "out"]⟩
  let policy : NamedEvaluationMaterialization.Joint.Policy := ⟨#[rule], some target⟩
  let producer := Json.mkObj [("authority", toJson id.val), ("profile", toJson p.key),
    ("journalSource", toJson ((p.binding "eval").data.map UInt8.toNat)),
    ("operation", toJson (Array.range 32))]
  let schedule : EvaluationEnrollment.Placement := ⟨"eval", 4, 9, #[⟨"cpu", 1⟩]⟩
  let binding := Json.mkObj [("producer", producer), ("evaluationPlacement", toJson schedule),
    ("selections", toJson policy)]
  let .accepted run ← runs.ensure "ci".toUTF8 "t".toUTF8 ByteArray.empty binding.compress.toUTF8
    | throw (IO.userError "missing joint enrollment")
  let attempt := run.attempt
  let #[offer] ← DurableQueue.placements (.named limits) run.binding (some attempt)
    | throw (IO.userError "missing evaluation offer")
  let call := offer.firstCall ⟨attempt.invocation, attempt.number⟩
  store.authority.reserve call.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "missing evaluation grant")
  let work ← IO.ofExcept (NamedCapacity.interpret call.request.descriptor)
  let .created ← source.store.begin attempt work.source | throw (IO.userError "missing protected journal")
  let outputs := Json.mkObj [("extra", .null), ("out", .null), ("dev", .null)]
  let raw := Json.mkObj [("attrPath", toJson rule.name), ("drvPath", toJson drv), ("outputs", outputs)]
  let .appended ← source.store.append attempt 0 raw.compress.toUTF8 | throw (IO.userError "append failed")
  let endpoint : RemoteEvaluationWork.Endpoint Unit := .bound (authority := id) ⟨9, fun _ _ _ =>
    throw (IO.userError "unexpected evaluator start"), ← SQLiteJournal.openReader sqlite reports id,
    fun _ => throw (IO.userError "unexpected prelaunch")⟩
  let visit ← NamedEvaluationMaterialization.Joint.openRounds sqlite parent registrations "eval"
    store limits (DurableQueue.firstRealization - 1) 1 policy (some 1) (fun _ => some endpoint)
  if (← visit 0).failed then throw (IO.userError "failed to register joint report")
  let config : JointRealizationConsumer.Config := ⟨sqlite, registrations, parent, "eval", limits,
    lineage.identity, scope, policy, attempt.invocation, attempt.number, rule, state / "ledger.sqlite",
    "joint", 1, "127.0.0.1", port.toNat⟩
  IO.FS.writeFile (state / "scheduler.json") (Json.mkObj [("jointRealization", toJson config)]).compress

private def jointRpc (mode : String) (port : UInt16) (sqlite state : System.FilePath)
    (drv system : String) (nix nixStore : System.FilePath) : IO Unit := do
  let pool := "joint"
  let database := state / "ledger.sqlite"
  let directory := state / "boundary"
  let retention := state / "retention"
  let destination := "joint-local"
  let work : Demand.Work := ⟨drv, [("dev", none), ("out", none)]⟩
  let descriptor ← IO.ofExcept (Demand.encode work)
  if mode = "seed" ∨ mode = "schedule" then
    setup sqlite database pool system port nix nixStore
    discard <| ExecutionBoundary.Boundary.openNew directory
  let ledger ← ReservedSQLite.openEvidenceStore sqlite database pool 1
  let some lineage := ledger.lineage | throw (IO.userError "missing joint history")
  let (history, some scope) ← ReservationScope.observePinnedSQLite sqlite database .evidenced lineage
    | throw (IO.userError "missing joint scope")
  let boundary ← ExecutionBoundary.Boundary.reopen directory
  if mode = "seed" ∨ mode = "schedule" then
    discard <| Recovery.openEvidenceSQLite sqlite database ledger.lineage
    if mode = "schedule" then
      scheduledSeed sqlite state drv port ⟨history, scope, boundary.name, 0, 7, destination, retention.toString⟩
    else expect "joint RPC grant" (← grant ledger key descriptor) (.grant (.recorded (.granted 0)))
    let config := Lean.Json.mkObj [
      ("database", Lean.toJson database), ("pool", Lean.toJson pool), ("slots", Lean.toJson (1 : UInt64)),
      ("directory", Lean.toJson directory), ("retentionDirectory", Lean.toJson retention),
      ("destination", Lean.toJson destination), ("history", Lean.toJson history), ("scope", Lean.toJson scope),
      ("boundary", Lean.toJson boundary.name), ("claimant", Lean.toJson (0 : UInt64)),
      ("allowed", Lean.toJson #[work])]
    IO.FS.writeFile (state / "joint.json") config.compress
    return
  let .granted g ← Controller.WorkerDispatch.recover ledger ⟨key, 0, ⟨0, none, descriptor⟩⟩
    | throw (IO.userError "missing original winning grant")
  let h := g.handle
  let route : Protocol.WorkerControl.Joint.Route :=
    { history, scope, claimant := h.dispatch.claimant, boundary := boundary.name }
  let policy := Joint.policy destination retention.toString
  let client := Joint.client ⟨"127.0.0.1", port, 60000⟩ policy
  let call : Protocol.WorkerControl.Joint.Command ByteArray → IO Joint.Reply := fun cmd => do
    let .ok reply ← client.call route g cmd policy.valid policy.retained
      | throw (IO.userError "joint call unobserved")
    pure reply
  let file := state / "selection"
  if mode = "advance" then
    let sibling ← IO.ofExcept (Demand.encode ⟨drv, [("extra", none)]⟩)
    let constrained ← IO.ofExcept (Demand.encode ⟨drv, [("dev", some drv), ("out", none)]⟩)
    for bad in [{ h.dispatch with descriptor := sibling }, { h.dispatch with descriptor := constrained },
        { h.dispatch with assignment := 1 }, { h.dispatch with claimant := 1 }] do
      let .ok .refused ← client.send ⟨{ route with claimant := bad.claimant }, ⟨key, bad⟩, .advance⟩
        | throw (IO.userError "joint worker failed to refuse changed dispatch")
    let .ok .refused ← client.send ⟨{ route with scope := history }, h, .advance⟩
      | throw (IO.userError "joint worker failed to refuse wrong scope")
    for _ in [:300] do
      match ← call .advance with
      | .waiting => IO.sleep 100
      | .ready bytes =>
        IO.FS.writeBinFile file bytes
        held ledger key
        return
      | _ => throw (IO.userError "joint advance refused")
    throw (IO.userError "joint result not observed")
  let bytes ← IO.FS.readBinFile file
  let owner := Demand.subject (lineage.domain, history) boundary.name h
  let some [dev, output] := Demand.readReference owner bytes | throw (IO.userError "bad selection")
  let q : Joint.Request := ⟨route, h, .retain bytes⟩
  let token ← IO.getRandomBytes 32
  let sent := Joint.encode token q
  let registry ← Store.Retention.openLocal nix ⟨nixStore, "local"⟩ retention destination "/nix/store"
  let operation := Joint.operation q
  match mode with
  | "commit" =>
    let changed := (Lean.toJson (owner, [{ dev with narSize := dev.narSize + 1 }, output])).compress.toUTF8
    let .refused ← call (.commit changed) | throw (IO.userError "accepted changed root")
    expect "still pending" (← ledger.readStatus key) .pending
    let .accepted _ ← call (.commit bytes) | throw (IO.userError "commit refused")
    let .terminal (.succeeded recorded) ← ledger.read key | throw (IO.userError "not committed")
    expect "exact ledger result" recorded.data bytes.data
    let .refused ← call (.settle bytes) | throw (IO.userError "settled before retention")
    held ledger key
  | "missing" =>
    let .refused ← call q.command | throw (IO.userError "missing protection allowed retention")
    unless (← registry.1.lookupReference operation).isNone do
      throw (IO.userError "created a successor from partial provisional roots")
    held ledger key
  | "interrupt" =>
    let capture ← Store.PublicationEvidence.capture nix ⟨nixStore, "local"⟩
      ⟨destination, "interrupted", "/nix/store"⟩ #[dev.artifact, output.artifact]
    let some attachment := String.fromUTF8? bytes | throw (IO.userError "invalid attachment")
    let live ← registry.1.ensure operation capture (some attachment)
    let .error _ ← (registry.1.withAttached operation live capture.roots "different" (pure ())).toBaseIO
      | throw (IO.userError "accepted different attachment on same roots")
    let id := boundary.identity ⟨key, h.dispatch⟩
    registry.1.withAttached operation live capture.roots attachment do
      NixExecutionBoundary.OutputRoot.release directory id dev.name dev.path ⟨nixStore, "local"⟩
  | "retain" =>
    let .retained _ handle ← call q.command | throw (IO.userError "joint retention refused")
    let other := Joint.encode (← IO.getRandomBytes 32) q
    let ok := Joint.answer sent (.retained bytes handle)
    unless (Joint.check policy q sent ok).isSome && (Joint.check policy q other ok).isNone &&
        (Joint.check policy q sent (Joint.answer sent (.retained bytes bytes))).isNone &&
        (← registry.1.lookupReference operation) == some handle do
      throw (IO.userError "wrong retention correlation")
    IO.FS.writeBinFile (state / "successor") handle
    held ledger key
  | "settle" =>
    let .settlement _ (.settled true) ← call (.settle bytes) | throw (IO.userError "missing settlement")
    let .settlement _ (.settled false) ← call (.settle bytes) | throw (IO.userError "repeated release")
    expect "capacity returned" (← ledger.held) #[]
  | "release" =>
    let handle ← IO.ofExcept (Store.Retention.Handle.decodeReference (← IO.FS.readBinFile (state / "successor")))
    unless ← registry.2.release handle do throw (IO.userError "release failed")
  | "read" =>
    let .historical actual ← call .read | throw (IO.userError "missing historical result")
    expect "historical bytes" actual.data bytes.data
    let .refused ← call q.command | throw (IO.userError "reinstalled released roots")
  | _ => throw (IO.userError "unknown joint RPC action")

def run (args : List String) : IO Unit := do
  if let ["--joint-rpc", mode, port, sqlite, state, drv, system, nix, nixStore] := args then
    let some p := port.toNat? | throw (IO.userError "expected port")
    return ← jointRpc mode p.toUInt16 sqlite state drv system nix nixStore
  if let ["--joint", mode, sqlite, state, drv, nix, nixStore, manager, helper] := args then
    return ← joint mode sqlite state drv nix nixStore manager helper
  let [mode, port, sqlite, db, pool, drv, output, artifactFile, system, nix, nixStore] := args
    | throw (IO.userError "expected MODE PORT SQLITE DB POOL DRV OUTPUT RECEIPT SYSTEM NIX NIX-STORE")
  let some port := port.toNat? | throw (IO.userError "expected a worker TCP port")
  unless 0 < port && port < UInt16.size do throw (IO.userError "expected a valid worker TCP port")
  let database : System.FilePath := db
  let port := port.toUInt16
  if mode = "seed" then setup sqlite database pool system port nix nixStore
  let ledger ← ReservedSQLite.openEvidenceStore sqlite database pool 1
  let descriptor ← IO.ofExcept (LaunchDescriptor.encode ⟨profile, drv, "out", none,
    some "/nix/store", some "local", some "local"⟩)
  let handle : DispatchHandle := ⟨key, ⟨0, 0, 0, descriptor⟩⟩
  if mode = "seed" then
    expect "initial exact grant" (← grant ledger key descriptor) (.grant (.recorded (.granted 0)))
    return
  let readScope ← ReservationScope.openEvidencedSQLite sqlite database
  let some scope ← readScope | throw (IO.userError "missing evidenced reservation scope")
  let send := command ⟨"127.0.0.1", port, 5000⟩ scope handle
  let artifact : Evidence := ⟨drv, "out", output⟩
  match mode with
  | "start" =>
    expect "bind exact unresolved output" (← send .bind) (.binding .bound)
    expect "consume one managed permission" (← send .start) (.start .started)
    held ledger key
  | "active" =>
    expect "cold bind of the claimed execution" (← send .bind) (.binding .bound)
    expect "cold Start cannot repeat the physical launch" (← send .start) (.start .unavailable)
    expect "output existence supplies no whole-action result" (← send .observe)
      (.observation (some ⟨.active, none⟩))
    expect "cannot accept a result before join" (← send (.complete artifact)) (.completion .noReply)
    expect "cannot release live capacity" (← send .settle) (.settlement .busy)
    expect "the original logical decision is still pending" (← ledger.readStatus key) .pending
    expect "a second grant cannot use the held slot" (← grant ledger waiting descriptor)
      .reservationRefused
    held ledger key
  | "complete" =>
    awaitEvidence send artifact
    expect "commit the resolved path and NAR evidence" (← send (.complete artifact))
      (.completion (.decided .committed))
    IO.FS.writeBinFile artifactFile (← retained ledger handle artifact)
    held ledger key
  | "replay" =>
    expect "the artifact is unavailable during historical replay"
      (← (System.FilePath.mk output).pathExists) false
    expect "repeat the completion without a live artifact or prior in-memory binding"
      (← send (.complete artifact)) (.completion (.decided .alreadyCommitted))
    expect "changed completion conflicts" (← send (.complete { artifact with outputPath := output ++ "-other" }))
      (.completion (.decided .conflict))
    let bytes ← IO.FS.readBinFile artifactFile
    expect "the exact original receipt survives a second worker replacement"
      (← retained ledger handle artifact).data bytes.data
    expect "the exact historical grant is still bindable" (← send .bind) (.binding .bound)
    expect "historical permission cannot relaunch" (← send .start) (.start .unavailable)
    expect "settlement before confirming join stays busy" (← send .settle) (.settlement .busy)
    held ledger key
    expect "recover exact whole-attempt evidence" (← send .confirmQuiescence) (.phase (some .quiescent))
    let launches ← Recovery.openEvidenceSQLite sqlite database
    let some managed := launches.managed | throw (IO.userError "expected a managed launch journal")
    let some claim ← managed.read handle.key handle.dispatch
      | throw (IO.userError "expected the original launch claim")
    expect "persist the whole-action receipt" claim.quiescence (some "whole-action-joined")
    expect "settle the exact held occurrence" (← send .settle) (.settlement (.settled true))
    expect "settlement retry releases nothing" (← send .settle) (.settlement (.settled false))
    expect "another grant can now acquire the sole slot" (← grant ledger waiting descriptor)
      (.grant (.recorded (.granted 0)))
    held ledger waiting
  | _ => throw (IO.userError "expected an evidenced managed worker fixture mode")

end HydraManagedNixEvidenceTest
