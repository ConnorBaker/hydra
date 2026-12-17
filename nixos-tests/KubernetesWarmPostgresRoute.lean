import HydraWorkerRecovery.WorkerInstance
import HydraWorkerRpc.Grpc.RouteCheck

/-! One route-only listener for the scaler fixture. It answers the exact
wire challenge and has no dispatch or launch methods. -/

open Hydra.Agent

def main (args : List String) : IO Unit := do
  let [history, scope] := args | throw (IO.userError "expected the fixture history and scope pins")
  let some pod ← IO.getEnv "HYDRA_WORKER_INSTANCE" | throw (IO.userError "missing fixture Pod UID")
  let instanceId ← IO.ofExcept (WorkerInstance.parse pod)
  let authority : Grpc.RouteAuthority := ⟨pure (history, some scope), 19⟩
  let server := Grpc.RouteCheck.registerInstance _root_.Grpc.Server.empty (some history) authority instanceId
  IO.println instanceId.text
  Hydra.Transport.Grpc.listenH2c { host := "0.0.0.0", port := 20070 } server.handlerFor
