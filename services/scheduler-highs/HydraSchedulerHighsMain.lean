module

import HydraFoundation.Cli
import HydraPlacementRpc.Envelope
import HydraPlacementRpc.Grpc
import HydraPlacementHighs.Highs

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
  let server := Hydra.Scheduler.Grpc.nativeServer (propose config) limits
  Hydra.Scheduler.Grpc.serveH2c server { host, port := port.toUInt16 } limits
  return 0

private def parseArgs : List String → Except String (String × String × String × List String)
  | solver :: timeout :: address :: options => .ok (solver, timeout, address, options)
  | _ => Hydra.Cli.failUsage usage

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatchWrappedAt 2 usage parseArgs fun (solver, timeout, address, options) =>
    serve solver timeout address options
