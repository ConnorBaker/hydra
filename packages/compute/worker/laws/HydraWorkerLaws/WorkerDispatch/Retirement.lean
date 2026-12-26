module

public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraFoundationProof.WP
import all HydraWorker.WorkerDispatch
import all HydraWorkerLaws.WorkerDispatch.Observation

/-! Retirement observations for any worker client. A failure on the
last send identifies the attempted settlement, leaving its effect open. -/

namespace Hydra.Controller.WorkerDispatch.GrpcHistory

open Hydra.Agent.Control (DispatchHandle Reply Command Failure)
open Hydra.Agent.ExecutionAuthority (Settlement)
open Hydra.WP Std.WP

variable {client : Client} {grant : Grant} {s t : World}

/-- The three calls required to reach settlement. The confirmation can
report a tombstone or a quiescent entry. -/
@[expose] public def BeforeSettlement (client : Client) (h : DispatchHandle) (s u : World) : Prop :=
  ∃ b r revoked confirmed,
    Sent client h .bind (.binding .bound) s b ∧
    Sent client h .revoke (.phase (some revoked)) b r ∧
    Sent client h .confirmQuiescence (.phase (some confirmed)) r u ∧
    (confirmed = .quiescent ∨ confirmed = .settled)

section
set_option experimental.vcgen true

/-- The controller's settlement response follows four calls on the
same grant. The last call ends at the return boundary of retirement. -/
public theorem retire_sent {result : Settlement}
    (ok : client.retire grant s = .ok (.ok (.settlement result)) t) :
    ∃ u, BeforeSettlement client grant.handle s u ∧
      Sent client grant.handle .settle (.settlement result) u t := by
  unfold Client.retire at ok; apply Triple.of_ExceptT_ok ok; unfold Client.bind; vcgen
  all_goals try contradiction
  all_goals simp only [Retirement.settlement.injEq] at *; subst_vars
  all_goals
    obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp ‹_›
    refine ⟨_, ⟨_, _, _, _, call_ok ‹_›, call_ok ‹_›, call_ok ‹_›, by first | exact .inl rfl | exact .inr rfl⟩, call_ok ‹_›⟩

end

end Hydra.Controller.WorkerDispatch.GrpcHistory
