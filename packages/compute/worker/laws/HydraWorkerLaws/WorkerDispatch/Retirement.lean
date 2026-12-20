module

public import HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorker.WorkerDispatch
import all HydraWorkerLaws.WorkerDispatch.Observation
public import HydraFoundationProof.WP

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
  unfold Client.retire at ok
  apply Triple.of_ExceptT_ok ok
  unfold Client.bind
  vcgen
  all_goals try contradiction
  all_goals simp only [Retirement.settlement.injEq] at *
  all_goals subst_vars
  all_goals
    obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp ‹_›
    refine ⟨_, ⟨_, _, _, _, call_ok ‹_›, call_ok ‹_›, call_ok ‹_›, by first | exact .inl rfl | exact .inr rfl⟩, call_ok ‹_›⟩

private theorem followed {α β : Type} {x : ExceptT Error IO α}
    {f : α → ExceptT Error IO β} {a b} {u : World}
    (first : Succeeds x a s u) (second : Succeeds (f a) b u t) :
    Succeeds (x >>= f) b s t := by
  unfold Succeeds at *
  rw [ExceptT.run_bind, EIO.bind_of_ok _ first]
  exact second

/-- These four observed calls also suffice for the controller response.
No claim about the worker or physical release follows without pairing. -/
public theorem retire_iff {result : Settlement} :
    client.retire grant s = .ok (.ok (.settlement result)) t ↔
    ∃ u, BeforeSettlement client grant.handle s u ∧
      Sent client grant.handle .settle (.settlement result) u t := by
  refine ⟨retire_sent, ?_⟩
  rintro ⟨u, ⟨b,r,revoked,confirmed,initiated,revoke,confirm,good⟩,settle⟩
  have bound : Succeeds (Client.bind client grant) .bound s b := by
    unfold Client.bind
    exact followed (call_of_sent initiated) (by exact EIO.pure_eq _ _)
  unfold Client.retire
  refine followed bound (followed (call_of_sent revoke) (followed (call_of_sent confirm) ?_))
  rcases good with rfl | rfl <;> exact followed (call_of_sent settle) (by exact EIO.pure_eq _ _)

variable {cause : Failure}

private theorem call_error {cmd : Command} {cause : Failure} {s t : World}
    (h : (Client.call client grant cmd).run s = .ok (.error (.command .settle cause)) t) :
    cmd = .settle ∧ (client.send grant.handle cmd).toIO s = .ok (.error cause) t := by
  unfold Client.call at h
  obtain ⟨_ | _, _, sent, lost⟩ := EIO.bind_ok h
  · obtain ⟨heq, rfl⟩ := EIO.pure_ok lost
    cases Except.error.inj heq
    exact ⟨rfl, BaseIO.toIO_eq_ok.mpr (EIO.lift_BaseIO_ok sent)⟩
  · cases (EIO.pure_ok lost).1

/-- A command failure attributed to settlement was returned by this
last send after the preceding calls. It does not identify any
server effect. -/
public theorem retire_cut
    (cut : client.retire grant s = .ok (.error (.command .settle cause)) t) :
    ∃ u, BeforeSettlement client grant.handle s u ∧
      (client.send grant.handle .settle).toIO u = .ok (.error cause) t := by
  unfold Client.retire at cut
  apply Triple.of_ExceptT_error cut
  unfold Client.bind
  vcgen
  all_goals subst_vars
  all_goals try contradiction
  all_goals first
    | (obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp ‹_›
       exact ⟨_, ⟨_, _, _, _, call_ok ‹_›, call_ok ‹_›, call_ok ‹_›, by first | exact .inl rfl | exact .inr rfl⟩,
         (call_error ‹_›).2⟩)
    | exact False.elim (by have h := (call_error ‹_›).1; cases h)

end

end Hydra.Controller.WorkerDispatch.GrpcHistory
