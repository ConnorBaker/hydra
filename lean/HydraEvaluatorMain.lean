import Hydra.Evaluator.Grpc
import Hydra.Evaluator.Grpc.Start
import Hydra.Evaluator.ManagedIets.Detached
import Hydra.Evaluator.SQLiteJournal
import Grpc.Health

open Lean Hydra.Evaluator

private structure ManagedConfig where
  directory : System.FilePath
  systemdRun : Option String := none
  deriving FromJson

private structure Config where
  iets : Option String := none
  sqlite : Option String := none
  journal : System.FilePath
  profiles : Array Profiles.Profile
  controlledScratch : Option System.FilePath := none
  managedIets : Option ManagedConfig := none
  deriving FromJson

private def usage := "usage: hydra-evaluator CONFIG [HOST:PORT] (default 127.0.0.1:50060)"

private def tool (configured : Option String) (envName : String) : IO String := do
  let some path ← (match configured with | some path => pure (some path) | none => IO.getEnv envName)
    | throw (IO.userError s!"supply the configured tool path or set {envName}")
  unless (System.FilePath.mk path).isAbsolute do
    throw (IO.userError s!"expected an absolute tool path for {envName}")
  return path

private def address (value : String) : IO (String × UInt16) := do
  let [host, portText] := value.splitOn ":" | throw (IO.userError "expected IPv4 HOST:PORT")
  let some _ := Std.Net.IPv4Addr.ofString host | throw (IO.userError "expected an IPv4 bind address")
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  unless 0 < port && port < UInt16.size do
    throw (IO.userError "expected a port in 1 through 65535")
  return (host, port.toUInt16)

private def reportCapture (attempt : Journal.Attempt) (result : Profiles.CaptureResult) : BaseIO Unit := do
  let detail ← match result with
  | .ok .existing | .ok (.sealed _ _) | .error .beginConflict => return ()
  | .ok (.unsealed count _) => pure s!"no terminal marker after {count} committed reports"
  | .error (.beginFailed cause) => pure s!"begin unconfirmed: {cause}"
  | .error (.appendFailed ordinal cause) => pure s!"report {ordinal} unconfirmed: {cause}"
  | .error (.appendRejected ordinal rejection) => pure s!"report {ordinal} rejected: {repr rejection}"
  | .error (.evaluatorFailed count cause) => pure s!"evaluator failed after {count} reports: {cause}"
  | .error (.sealFailed count cause) => pure s!"terminal marker at {count} unconfirmed: {cause}"
  | .error (.sealRejected count rejection) => pure s!"terminal marker at {count} rejected: {repr rejection}"
  discard (IO.eprintln s!"evaluation {attempt.invocation}/{attempt.number}: {detail}").toBaseIO

private def serve (file bind : String) : IO Unit := do
  let (host, port) ← address bind
  let config : Config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind fromJson?)
  let sqlite ← tool config.sqlite "HYDRA_EVALUATOR_SQLITE"
  let iets ← tool config.iets "HYDRA_EVALUATOR_IETS"
  let journal ← SQLiteJournal.openJournal sqlite config.journal
  let managedIets ← config.managedIets.mapM fun settings => do
    let systemdRun ← tool settings.systemdRun "HYDRA_EVALUATOR_SYSTEMD_RUN"
    let authority : ManagedIets.Detached.Authority :=
      ⟨⟨settings.directory, ⟨systemdRun⟩, ← IO.appPath⟩, ⟨sqlite⟩, config.journal⟩
    authority.validate
    pure (authority.start journal.reader)
  let worker ← Profiles.openService journal iets config.profiles reportCapture
    (controlledScratch := config.controlledScratch) (managedIets := managedIets)
  let server := Hydra.Evaluator.Grpc.register (_root_.Grpc.Health.register _root_.Grpc.Server.empty) journal.reader
  let server := Hydra.Evaluator.Grpc.registerChunks server (SQLiteJournal.reportChunks sqlite config.journal)
  _root_.Grpc.Server.serveH2c (Hydra.Evaluator.Grpc.Start.register server worker) { host, port }

def main : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | ["--execute-managed-iets", handoff] => ManagedIets.execute handoff
  | ["--capture-managed-iets", handoff] => do
    let (attempt, result) ← ManagedIets.Detached.execute handoff
    reportCapture attempt result
  | [file] => serve file "127.0.0.1:50060"
  | [file, bind] => serve file bind
  | _ => throw (IO.userError usage)
