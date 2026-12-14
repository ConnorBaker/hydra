import HydraWorkerServer.Grpc
import HydraFoundation.EST

namespace Hydra.Agent.Grpc

open Hydra.Completion
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Control (DispatchHandle Reply)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Project one evidenced Revoke to this exact worker invocation, even if
the server's reply never arrives. Delivery and scope checks are separate. -/
theorem InterpretedCommand.revoke
    {worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)}
    {read : Key → IO (Evidenced.Observation ByteArray)} {nix : System.FilePath}
    {handle : DispatchHandle} {s t : Token} {result}
    (call : InterpretedCommand worker read nix handle .revoke (.phase result) s t) :
    worker.revoke handle s = .ok result t := by
  change (worker.revoke handle >>= fun x => pure (.phase x : Reply)) s = .ok (.phase result) t at call
  obtain ⟨_, _, revoked, ret⟩ := EST.bind_ok.mp call
  cases ret
  exact revoked

end Hydra.Agent.Grpc
