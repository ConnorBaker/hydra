import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRpc.Grpc
import HydraCompletion.ReservedSQLite
import HydraCompletion.SQLite
import HydraRegistrySql.SQLiteJobsetRunRegistry
import HydraRegistrySql.SQLiteRealizationRegistration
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

def main (args : List String) : IO Unit := do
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
