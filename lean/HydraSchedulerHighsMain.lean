import Grpc.Health
import Hydra.Scheduler.Envelope
import Hydra.Scheduler.Grpc
import Hydra.Scheduler.Highs

open Hydra.Scheduler
open Lean (Json toJson)

private def propose (config : Highs.Config) (snapshot : Snapshot) :
    IO (Except Grpc.Status Snapshot.Plan) := do
  let report := fun (termination : Highs.Termination) (selected : Option Nat) =>
    IO.eprintln (Json.mkObj [
      ("snapshot", toJson snapshot.id),
      ("termination", toJson termination.description),
      ("optimalityVerified", toJson false),
      ("selected", toJson selected)]).compress
  match ← Highs.solve config snapshot with
  | .ok (.candidate candidate termination) =>
    report termination (some candidate.val.selected.size)
    return .ok candidate.val
  | .ok (.noIncumbent termination) =>
    report termination none
    let reason := s!"HiGHS returned no candidate ({termination.description})"
    return .error <| match termination with
      | .timeLimit | .processTimeout => .deadlineExceeded reason
      | _ => .unavailable reason
  | .error (.invalidSnapshot reason) => return .error (.invalidArgument reason)
  | .error (.outsideNumericDomain resource) =>
    return .error (.invalidArgument s!"HiGHS resource {repr resource} exceeds the exact input domain")
  | .error (.invalidSolution reason) => return .error (.internal reason)
  | .error (.processFailure reason) => return .error (.unavailable reason)

private def usage :=
  "usage: hydra-scheduler-highs HOST:PORT [--time-limit-ms MILLISECONDS] [--request-bytes N] [--reply-bytes N]"

private def serve (solver timeout address : String) (options : List String) : IO UInt32 := do
  let (limits, remaining) ← IO.ofExcept (Envelope.Limits.parseOptions options)
  let solveTimeMs ← match remaining with
    | [] => pure 1000
    | ["--time-limit-ms", budget] => do
      let some ms := budget.toNat? | throw (IO.userError usage)
      pure ms
    | _ => throw (IO.userError usage)
  let [host, portText] := address.splitOn ":" | throw (IO.userError "expected HOST:PORT")
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  if host.trimAscii.isEmpty || port == 0 || port >= 65536 then
    throw (IO.userError "expected a host and a port in 1 through 65535")
  let config : Highs.Config := ⟨solver, timeout, solveTimeMs⟩
  unless config.solver.isAbsolute && config.timeout.isAbsolute && solveTimeMs > 0 do
    throw (IO.userError "expected absolute executable paths and a positive HiGHS time limit")
  let base := Grpc.Health.register Grpc.Server.empty
  let server := Hydra.Scheduler.Grpc.registerWithPlanner base (propose config) limits
  Hydra.Scheduler.Grpc.serveH2c server { host, port := port.toUInt16 } limits
  return 0

def main : List String → IO UInt32
  | ["--help"] | ["-h"] | [_, _, "--help"] | [_, _, "-h"] => IO.println usage *> pure 0
  | solver :: timeout :: address :: options => serve solver timeout address options
  | _ => throw (IO.userError usage)
