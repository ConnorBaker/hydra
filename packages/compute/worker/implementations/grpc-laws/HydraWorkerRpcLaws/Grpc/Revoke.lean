module

public import HydraWorkerServer.Grpc
public import HydraFoundationProof.WP
public import HydraWorkerServerLaws.Grpc
import all HydraWorkerServerLaws.Grpc

namespace Hydra.Agent.Grpc

open Hydra.Completion
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Control (DispatchHandle Reply)
open Hydra.WP Std.WP

/-- Project one evidenced Revoke to this exact worker invocation, even if
the server's reply never arrives. Delivery and scope checks are separate. -/
public theorem InterpretedCommand.revoke
    {worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)}
    {read : Key → IO (Evidenced.Observation ByteArray)} {nix : System.FilePath}
    {handle : DispatchHandle} {s t : World} {result}
    (call : InterpretedCommand worker read nix handle .revoke (.phase result) s t) :
    worker.revoke handle s = .ok result t := by
  unfold InterpretedCommand at call
  apply Triple.of_ok call
  unfold interpret
  set_option experimental.vcgen true in (vcgen; simp_all)

end Hydra.Agent.Grpc
