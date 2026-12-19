import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerRpcLaws.WorkerDispatch.Grpc

open Lean (FromJson Json fromJson?)
open Hydra.Agent.Control (Command DispatchHandle Reply)
open Hydra.Controller.WorkerDispatch (ScopedTransport)

private structure Target where
  host : String
  port : Nat
  scope : String
  request : UInt64
  generation : UInt64
  assignment : Nat
  operation : UInt64
  claimant : UInt64
  descriptor : String
  deriving FromJson

/-- Observe the installed Pod's bound state using its actual exact held dispatch. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the exact held dispatch")
  let target : Target ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  unless 0 < target.port && target.port < UInt16.size do
    throw (IO.userError "invalid worker port")
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨target.host, target.port.toUInt16, 10000⟩
  let transport := ScopedTransport.viaGrpc (ScopedTransport.endpointCall endpoint)
  let dispatch : DispatchHandle :=
    ⟨⟨target.request, target.generation⟩,
      ⟨target.operation, target.claimant, target.assignment, target.descriptor⟩⟩
  let call (command : Command) : IO Reply := do
    match ← transport.send target.scope dispatch command with
    | .ok reply => return reply
    | .error (.unobserved cause) => throw cause
    | .error _ => throw (IO.userError s!"worker refused {repr command}")
  let .binding .bound ← call .bind
    | throw (IO.userError "worker did not bind the original held dispatch")
  let .observation (some ⟨.pending, none⟩) ← call .observe
    | throw (IO.userError "expected a bound dispatch without a launch or result")
  IO.println "bound and pending"
