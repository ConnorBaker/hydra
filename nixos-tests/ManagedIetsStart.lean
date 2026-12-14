import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationRpc.Grpc.Start.Client

open Lean Hydra.Evaluator

def main : List String → IO Unit
  | [portText, executable, source] => do
    let some port := portText.toNat? | throw (IO.userError "expected an evaluator TCP port")
    let endpoint : Grpc.Endpoint := ⟨"127.0.0.1", port.toUInt16, 5000⟩
    let arguments := #["--workers", "1", "--argstr", "long", String.ofList (List.replicate 40000 'x')]
    let profile : Profiles.Profile := {
      key := "large"
      source
      evaluationArgs := arguments
      bindingDescriptor := some (Json.mkObj [("managedExecution", toJson "systemd-cgroup-v2")]) }
    let operation : ByteArray := ⟨Array.replicate 32 19⟩
    let attempt : Journal.Attempt := ⟨89, 0⟩
    let request : Profiles.Request := ⟨attempt, profile.key⟩
    let binding := profile.binding executable
    let start := Grpc.Start.startAttributedOn endpoint request binding operation
    let .ok .admitted ← start | throw (IO.userError "the large exact launch was not admitted")
    let .ok .existing ← start | throw (IO.userError "the large exact launch did not replay")
    let reader := Grpc.reader endpoint
    for _ in [:100] do
      match ← reader.readPage attempt 0 1 with
      | .page page =>
        unless page.source == Profiles.journalBinding binding (some operation) do
          throw (IO.userError "the large journal binding changed")
        if let some terminal := page.terminal then
          let some outcome := String.fromUTF8? terminal.outcome
            | throw (IO.userError "expected a UTF-8 joined terminal")
          let outcome ← IO.ofExcept (Json.parse outcome)
          let logical ← IO.ofExcept (outcome.getObjValAs? String "outcome")
          unless terminal.reportCount == 0 && logical == "completed" do
            throw (IO.userError "the large invocation did not succeed through its managed boundary")
          return
      | _ => throw (IO.userError "the exact admitted journal was not readable")
      IO.sleep 50
    throw (IO.userError "the large invocation did not publish a joined terminal")
  | _ => throw (IO.userError "expected PORT EXECUTABLE SOURCE")
