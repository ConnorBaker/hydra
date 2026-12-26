module

import HydraFoundationIo.ServiceCli
import HydraPlacementRpc.Envelope
import HydraPlacementRpc.Grpc
import HydraPlacementRpc.Grpc.Upload
import HydraPlacementHighs.Highs

open Cli Hydra.ServiceCli Hydra.Scheduler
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

private def runServe (solver timeout : String) (p : Parsed) : IO UInt32 := do
  let some addr := (p.positionalArg? "address").map (·.as! EndpointAddr)
    | throw (IO.userError "usage: hydra-scheduler-highs HOST:PORT")
  let solveTimeMs := (p.flag? "time-limit-ms").map (·.as! PositiveNat |>.val) |>.getD 1000
  let reqBytes := (p.flag? "request-bytes").map (·.as! PositiveNat |>.val) |>.getD Envelope.defaultBytes
  let replyBytes := (p.flag? "reply-bytes").map (·.as! PositiveNat |>.val) |>.getD Envelope.defaultBytes
  let uploadBytes? := (p.flag? "upload-bytes").map (·.as! PositiveNat |>.val)
  let limits ← IO.ofExcept (Envelope.Limits.checked reqBytes replyBytes)
  let config : Highs.Config := ⟨solver, timeout, solveTimeMs⟩
  unless Hydra.Config.isSafeAbsolutePath config.solver &&
      Hydra.Config.isSafeAbsolutePath config.timeout && solveTimeMs > 0 do
    throw (IO.userError "expected absolute executable paths and a positive HiGHS time limit")
  Hydra.Scheduler.Grpc.Upload.serveCommand addr.host addr.port.val limits uploadBytes? (propose config)
  return 0

private def mkCmd (solver timeout : String) : Cmd :=
  let base := `[Cli|
    "hydra-scheduler-highs" NOOP;
    "Serve the HiGHS placement planner over gRPC."

    FLAGS:
      "time-limit-ms" : PositiveNat; "HiGHS solver time limit in milliseconds."
      "request-bytes" : PositiveNat; "Maximum serialized request payload in bytes."
      "reply-bytes" : PositiveNat; "Maximum serialized reply payload in bytes."
      "upload-bytes" : PositiveNat; "Retained upload buffer ceiling in bytes."

    ARGS:
      address : EndpointAddr; "Listen address (HOST:PORT)."
  ]
  .init base.meta (runServe solver timeout) #[] base.extension?

public def main (args : List String) : IO UInt32 := do
  let envHighs ← IO.getEnv "HYDRA_HIGHS"
  let envTimeout ← IO.getEnv "HYDRA_TIMEOUT"
  let valueFlags := #["--time-limit-ms", "--request-bytes", "--reply-bytes", "--upload-bytes"]
  let (pfx, rest) := extractLeadingTools (if envHighs.isSome && envTimeout.isSome then 0 else 2) 1 valueFlags args
  let solver := pfx[0]?.getD (envHighs.getD "highs")
  let timeout := pfx[1]?.getD (envTimeout.getD "timeout")
  runWithCleanup (pure ()) (mkCmd solver timeout) rest
