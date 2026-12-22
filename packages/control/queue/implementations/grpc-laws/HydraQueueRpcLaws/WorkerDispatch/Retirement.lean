module

public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerLaws.SupervisedExecution
public import HydraWorkerLaws.WorkerDispatch.Retirement
public import HydraWorkerServer.Grpc
public import HydraFoundationProof.WP
public import HydraWorkerServerLaws.Grpc
import all HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraWorkerServer.Grpc
import all HydraWorkerServerLaws.Grpc

/-! Follow an observed retirement through a specific settlement call.
The final interpreter invocation must be independently paired with the
client observation. This does not order the worker's earlier cache actions. -/

namespace Hydra.Controller.WorkerDispatch.GrpcHistory

open Hydra.Agent Hydra.Completion
open Hydra.Agent.Control (DispatchHandle Reply Command)
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.WorkerExecution (Phase)
open Hydra.Protocol.WorkerControl (Step)
open Hydra.WP Std.WP

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

variable {h : DispatchHandle} {client : Client} {grant : Grant} {worker : Native}
    {s t : World} {released : Bool}
    {read : Key → IO (Evidenced.Observation ByteArray)} {nix : System.FilePath}


section
set_option experimental.vcgen true

private theorem interpreted_reply_ok {α : Type} {x : IO α} {f : α → Reply} {a : α} {s t : World}
    (inj : Function.Injective f) (ok : (x >>= fun y => pure (f y)) s = .ok (f a) t) :
    x s = .ok a t := by
  apply Triple.of_ok ok; vcgen; cases inj ‹_›; simp_all

end

/-- The native interpreter uses the same settlement call for this grant,
preserving both worker IO boundaries. -/
private theorem interpreted_settlement
    (ok : Hydra.Agent.Grpc.InterpretedCommand worker read nix h .settle (.settlement (.settled released)) s t) :
    worker.settle h s = .ok (.settled released) t :=
  interpreted_reply_ok (fun _ _ h => by cases h; rfl) ok

/-- Correlate precisely the last client send with a native settlement
invocation. Other cache entries and earlier calls remain independent. -/
public theorem retire_paired (linked : DispatchHandle → Bool → World → World → World → World → Prop)
    (ok : client.retire grant s = .ok (.ok (.settlement (.settled released))) t)
    (paired : ∀ u, Sent client grant.handle .settle (.settlement (.settled released)) u t →
      ∃ a b, linked grant.handle released u t a b ∧
        Hydra.Agent.Grpc.InterpretedCommand worker read nix grant.handle .settle (.settlement (.settled released)) a b) :
    ∃ u a b, BeforeSettlement client grant.handle s u ∧
      Sent client grant.handle .settle (.settlement (.settled released)) u t ∧
      linked grant.handle released u t a b ∧
      worker.settle grant.handle a = .ok (.settled released) b ∧
      worker.SettlementEffect grant.handle released a b := by
  obtain ⟨u, prior, sent⟩ := retire_sent ok
  obtain ⟨a, b, matched, handled⟩ := paired u sent
  have call := interpreted_settlement handled
  exact ⟨u, a, b, prior, sent, matched, call, Worker.settlement_effect call⟩

section Managed

local notation "Named" => Worker UInt64 UInt64 String Store.Realization.Bundle
local notation "Winner" => String → Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))

variable {named : Named} {winner : Winner} {scope : String}

end Managed

end Hydra.Controller.WorkerDispatch.GrpcHistory
