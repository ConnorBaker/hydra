module

public import HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorker.WorkerDispatch
import all HydraWorkerLaws.WorkerDispatch.Observation
import HydraFoundationProof.WP

/-! Retirement observations for any worker client. A failure on the
last send identifies the attempted settlement, leaving its effect open. -/

namespace Hydra.Controller.WorkerDispatch.GrpcHistory

open Hydra.Agent.Control (DispatchHandle Reply Command Failure)
open Hydra.Agent.ExecutionAuthority (Settlement)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {client : Client} {grant : Grant} {s t : Token}

/-- The three calls required to reach settlement. The confirmation can
report a tombstone or a quiescent entry. -/
@[expose] public def BeforeSettlement (client : Client) (h : DispatchHandle) (s u : Token) : Prop :=
  ∃ b r revoked confirmed,
    Sent client h .bind (.binding .bound) s b ∧
    Sent client h .revoke (.phase (some revoked)) b r ∧
    Sent client h .confirmQuiescence (.phase (some confirmed)) r u ∧
    (confirmed = .quiescent ∨ confirmed = .settled)

private theorem last_call {result : Settlement}
    (ok : Succeeds (do
      let reply ← Client.call client grant .settle
      let .settlement answer := reply | throw (.unexpectedReply .settle reply)
      return Retirement.settlement answer) (Retirement.settlement result) s t) :
    Sent client grant.handle .settle (.settlement result) s t := by
  obtain ⟨reply, u, called, returned⟩ := ExceptT.bind_ok ok
  cases reply <;> try exact (throw_not returned).elim
  obtain ⟨eq, rfl⟩ := pure_ok returned
  cases eq
  exact call_ok called

/-- The controller's settlement response follows four calls on the
same grant. The last call ends at the return boundary of retirement. -/
public theorem retire_sent {result : Settlement}
    (ok : client.retire grant s = .ok (.ok (.settlement result)) t) :
    ∃ u, BeforeSettlement client grant.handle s u ∧
      Sent client grant.handle .settle (.settlement result) u t := by
  unfold Client.retire at ok
  obtain ⟨binding, b, initiated, afterBind⟩ := ExceptT.bind_ok ok
  split at afterBind
  case isFalse =>
    obtain ⟨eq, _⟩ := pure_ok afterBind
    cases eq
  subst binding
  obtain ⟨revoked, r, revoke, afterRevoke⟩ := ExceptT.bind_ok afterBind
  cases revoked <;> try exact (throw_not afterRevoke).elim
  rename_i phase
  cases phase
  case none =>
    obtain ⟨eq, _⟩ := pure_ok afterRevoke
    cases eq
  obtain ⟨confirmed, u, confirm, rest⟩ := ExceptT.bind_ok afterRevoke
  cases confirmed <;> try exact (throw_not rest).elim
  rename_i phase
  cases phase
  case none => obtain ⟨eq, _⟩ := pure_ok rest; cases eq
  rename_i seen
  cases seen <;> try
    obtain ⟨eq, _⟩ := pure_ok rest
    cases eq
  all_goals
    exact ⟨u, ⟨b, r, _, _, bound initiated, call_ok revoke, call_ok confirm, by simp⟩, last_call rest⟩

private theorem eio_pure {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem followed {α β : Type} {x : ExceptT Error IO α}
    {f : α → ExceptT Error IO β} {a b} {u : Token}
    (first : Succeeds x a s u) (second : Succeeds (f a) b u t) :
    Succeeds (x >>= f) b s t := by
  unfold Succeeds at *
  rw [ExceptT.run_bind, EIO.bind_of_ok _ first]
  exact second

private theorem from_sent {command : Command} {reply : Reply}
    (sent : Sent client grant.handle command reply s t) :
    Succeeds (Client.call client grant command) reply s t :=
  call_of_sent sent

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
    exact followed (from_sent initiated) (by
      unfold Succeeds
      dsimp only [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
      exact eio_pure _ _)
  unfold Client.retire
  refine followed bound ?_
  refine followed (from_sent revoke) ?_
  refine followed (from_sent confirm) ?_
  rcases good with rfl | rfl <;> exact followed (from_sent settle) (by
    unfold Succeeds
    dsimp only [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
    exact eio_pure _ _)

private def Cut {α : Type} (act : ExceptT Error IO α) (cause : Failure) (s t : Token) : Prop :=
  act.run s = .ok (.error (.command .settle cause)) t

variable {cause : Failure}

private theorem cut_bind {α β : Type} {act : ExceptT Error IO α}
    {next : α → ExceptT Error IO β} (cut : Cut (act >>= next) cause s t) :
    Cut act cause s t ∨ ∃ x u, Succeeds act x s u ∧ Cut (next x) cause u t := by
  unfold Cut at *
  rw [ExceptT.run_bind] at cut
  obtain ⟨result, u, run, hf⟩ := EIO.bind_ok cut
  cases result with
  | error e =>
    dsimp only [ExceptT.bindCont] at hf
    obtain ⟨heq, rfl⟩ := EIO.pure_ok hf
    cases heq
    exact .inl run
  | ok x => exact .inr ⟨x, u, run, hf⟩

private theorem lift_base_toIO {α : Type} {x : BaseIO α} {a : α} {s t : Token}
    (h : (liftM x : IO α) s = .ok a t) : x.toIO s = .ok a t := by
  rw [BaseIO.toIO_eq_ok]
  apply Triple.of_ok h
  refine Triple.intro fun u hu => ?_
  rw [hu]
  exact (Spec.lift_BaseIO_EIO (ε := IO.Error) x (fun r v => r = a → v = t → x s = .mk a t)
    (fun _ _ => True)).le_wp s (by
      rw [BaseIO.wp_apply_eq]
      cases hx : x s with
      | mk r v => intro hr hv; subst hr hv; rfl)

private theorem cut_call {cmd : Command} (cut : Cut (Client.call client grant cmd) cause s t) :
    cmd = .settle ∧ (client.send grant.handle cmd).toIO s = .ok (.error cause) t := by
  unfold Cut Client.call at cut
  dsimp only [ExceptT.run, ExceptT.mk] at cut
  obtain ⟨result, u, sent, lost⟩ := EIO.bind_ok cut
  obtain ⟨heq, rfl⟩ := EIO.pure_ok lost
  cases result with
  | ok => cases heq
  | error =>
    cases Except.error.inj heq
    exact ⟨rfl, lift_base_toIO sent⟩

private theorem last_cut
    (cut : Cut (do
      let reply ← Client.call client grant .settle
      let .settlement answer := reply | throw (.unexpectedReply .settle reply)
      return Retirement.settlement answer) cause s t) :
    (client.send grant.handle .settle).toIO s = .ok (.error cause) t := by
  rcases cut_bind cut with failed | ⟨reply, _, _, returned⟩
  · exact (cut_call failed).2
  · cases reply <;> exact absurd (EIO.pure_ok returned).1 (by simp)

/-- A command failure attributed to settlement was returned by this
last send after the preceding calls. It does not identify any
server effect. -/
public theorem retire_cut
    (cut : client.retire grant s = .ok (.error (.command .settle cause)) t) :
    ∃ u, BeforeSettlement client grant.handle s u ∧
      (client.send grant.handle .settle).toIO u = .ok (.error cause) t := by
  unfold Client.retire at cut
  rcases cut_bind cut with failed | ⟨binding, b, initiated, afterBind⟩
  · unfold Client.bind at failed
    rcases cut_bind failed with failed | ⟨reply, _, _, returned⟩
    · cases (cut_call failed).1
    · cases reply <;> exact absurd (EIO.pure_ok returned).1 (by simp)
  split at afterBind
  case isFalse => exact absurd (EIO.pure_ok afterBind).1 (by simp)
  subst binding
  rcases cut_bind afterBind with failed | ⟨revoked, r, revoke, afterRevoke⟩
  · cases (cut_call failed).1
  cases revoked <;> try exact absurd (EIO.pure_ok afterRevoke).1 (by simp)
  rename_i phase
  cases phase
  case none => exact absurd (EIO.pure_ok afterRevoke).1 (by simp)
  rcases cut_bind afterRevoke with failed | ⟨confirmed, u, confirm, rest⟩
  · cases (cut_call failed).1
  cases confirmed <;> try exact absurd (EIO.pure_ok rest).1 (by simp)
  rename_i phase
  cases phase
  case none => exact absurd (EIO.pure_ok rest).1 (by simp)
  rename_i seen
  cases seen <;> try exact absurd (EIO.pure_ok rest).1 (by simp)
  all_goals
    exact ⟨u, ⟨b, r, _, _, bound initiated, call_ok revoke, call_ok confirm, by simp⟩, last_cut rest⟩

end Hydra.Controller.WorkerDispatch.GrpcHistory
