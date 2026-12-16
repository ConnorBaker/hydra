import HydraNixExecution.NixExecutionBoundary.NamedExecution
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRpc.Grpc
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.Store
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraEvaluationRpc.Grpc.Endpoint
import HydraWeb.Jobsets.NativeWorker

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

namespace Joint
export Hydra.Agent.NixExecutionBoundary.NamedDemand (Work Local encode readReference openSession subject confirm)
end Joint

private def joint (mode : String) (sqlite state : System.FilePath) (drv : String)
    (nix nixStore manager helper : System.FilePath) : IO Unit := do
  let directory := state / "boundary"
  let database := state / "history.sqlite"
  let work : Joint.Work := ⟨drv, [("dev", none), ("out", none)]⟩
  let descriptor ← IO.ofExcept (Joint.encode work)
  unless (LaunchDescriptor.decode descriptor).toOption.isNone &&
      [[], ["dev", "dev"], ["out", "dev"], ["out,dev"], ["*"]].all (fun names =>
        (Joint.encode ⟨drv, names.map (·, none)⟩).toOption.isNone) do
    throw (IO.userError "joint descriptor crossed versions or accepted malformed selection")
  let h : DispatchHandle := ⟨key, ⟨0, 0, 0, descriptor⟩⟩
  let target : Joint.Local := ⟨⟨directory, nix, manager, helper, ()⟩, nixStore⟩
  let ledger ← ReservedSQLite.openEvidenceStore sqlite database "joint" 1
  let launches ← Recovery.openEvidenceSQLite sqlite database ledger.lineage
  if mode == "build" then
    discard <| ExecutionBoundary.Boundary.openNew directory
    expect "joint grant" (← grant ledger key descriptor) (.grant (.recorded (.granted 0)))
  let session ← Joint.openSession target ledger launches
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
      (Joint.readReference (Joint.subject session.origin session.directory.name other)
        original.reference).isNone do
    throw (IO.userError "wrong operation recovered the same occurrence")
  if mode == "changed" then
    let .error cause ← (session.complete h).toBaseIO | throw (IO.userError "expected changed root rejection")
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
  let check := fun rows => (Joint.confirm original.owner { original with rows } target.client captured).isSome
  unless check original.rows && !check [dev] && !check [dev, output, output] &&
      !check [{ dev with narHash := "wrong" }, output] &&
      !check [{ dev with narSize := dev.narSize + 1 }, output] &&
      !check [{ output with name := dev.name }, { dev with name := output.name }] &&
      !check [{ dev with name := "extra" }, output] do
    throw (IO.userError "joint terminal evidence accepted a changed selection")
  let some committed ← session.complete h | throw (IO.userError "no committed joint receipt")
  expect "guarded joint bytes" committed.reference.data original.reference.data
  let some .quiescent ← session.worker.confirmQuiescence h | throw (IO.userError "missing joint quiescence")
  expect "joint settlement" (← session.worker.settle h) (.settled true)
  IO.println (Lean.toJson committed).compress

def main (args : List String) : IO Unit := do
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
