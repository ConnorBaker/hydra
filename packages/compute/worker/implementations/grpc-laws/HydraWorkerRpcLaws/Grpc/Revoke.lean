module

public import HydraWorkerServer.Grpc
import HydraFoundationProof.WP
public import HydraWorkerServerLaws.Grpc
import all HydraWorkerServerLaws.Grpc

namespace Hydra.Agent.Grpc

open Hydra.Completion
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Control (DispatchHandle Reply)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Project one evidenced Revoke to this exact worker invocation, even if
the server's reply never arrives. Delivery and scope checks are separate. -/
public theorem InterpretedCommand.revoke
    {worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)}
    {read : Key → IO (Evidenced.Observation ByteArray)} {nix : System.FilePath}
    {handle : DispatchHandle} {s t : Token} {result}
    (call : InterpretedCommand worker read nix handle .revoke (.phase result) s t) :
    worker.revoke handle s = .ok result t := by
  unfold InterpretedCommand interpret at call
  dsimp only at call
  apply Triple.of_ok call
  refine Triple.map Reply.phase (worker.revoke handle) ?_
  refine Triple.intro fun u hu => ?_
  rw [EIO.wp_apply_eq]
  cases hrev : worker.revoke handle u with
  | ok r v => subst hu; intro heq hv; cases heq; subst hv; exact hrev
  | error => trivial

end Hydra.Agent.Grpc
