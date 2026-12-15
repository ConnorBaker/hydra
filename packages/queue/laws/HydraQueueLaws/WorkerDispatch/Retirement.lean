import Batteries.Tactic.OpenPrivate
import HydraWorkerLaws.ExecutionAuthority.Settlement
import HydraWorkerLaws.SupervisedExecution
import HydraWorker.WorkerDispatch.Observation
import HydraWorkerServer.Grpc
import HydraFoundation.EST

/-! Follow an observed retirement through a specific settlement call.
The final interpreter invocation must be independently paired with the
client observation. This does not order the worker's earlier cache actions. -/

namespace Hydra.Controller.WorkerDispatch.GrpcHistory

open Hydra.Agent Hydra.Completion
open Hydra.Agent.Control (DispatchHandle Reply Command Failure)
open Hydra.Agent.ExecutionAuthority (Worker Settlement)
open Hydra.WorkerExecution (Phase)
open Hydra.Protocol.WorkerControl (Step)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

variable {h : DispatchHandle} {client : Client} {grant : Grant} {worker : Native}
    {s t : Token} {released : Bool}
    {read : Key → IO (Evidenced.Observation ByteArray)} {nix : System.FilePath}

open private Client.bind Client.call in Client.retire
open private Succeeds bind_ok throw_not bound pure_ok call_ok from HydraWorker.WorkerDispatch.Observation

/-- The three calls required to reach settlement. The confirmation can
report a tombstone or a quiescent entry. -/
def BeforeSettlement (client : Client) (h : DispatchHandle) (s u : Token) : Prop :=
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
  obtain ⟨reply, u, called, returned⟩ := bind_ok ok
  cases reply <;> try exact (throw_not returned).elim
  obtain ⟨eq, rfl⟩ := pure_ok returned
  cases eq
  exact call_ok called

/-- The controller's settlement response follows four calls on the
same grant. The last call ends at the return boundary of retirement. -/
theorem retire_sent {result : Settlement}
    (ok : client.retire grant s = .ok (.ok (.settlement result)) t) :
    ∃ u, BeforeSettlement client grant.handle s u ∧
      Sent client grant.handle .settle (.settlement result) u t := by
  unfold Client.retire at ok
  obtain ⟨binding, b, initiated, afterBind⟩ := bind_ok ok
  split at afterBind
  case isFalse =>
    obtain ⟨eq, _⟩ := pure_ok afterBind
    cases eq
  subst binding
  obtain ⟨revoked, r, revoke, afterRevoke⟩ := bind_ok afterBind
  cases revoked <;> try exact (throw_not afterRevoke).elim
  rename_i phase
  cases phase
  case none =>
    obtain ⟨eq, _⟩ := pure_ok afterRevoke
    cases eq
  obtain ⟨confirmed, u, confirm, rest⟩ := bind_ok afterRevoke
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

private theorem followed {α β : Type} {x : ExceptT Error IO α}
    {f : α → ExceptT Error IO β} {a b} {u : Token}
    (first : Succeeds x a s u) (second : Succeeds (f a) b u t) :
    Succeeds (x >>= f) b s t := by
  unfold Succeeds at *
  rw [ExceptT.run_bind]
  erw [Hydra.EST.bind_ok]
  exact ⟨.ok a, u, first, second⟩

private theorem from_sent {command : Command} {reply : Reply}
    (sent : Sent client grant.handle command reply s t) :
    Succeeds (Client.call client grant command) reply s t := by
  change EST.bind (client.send grant.handle command).toIO
    (fun a => pure (a.mapError (Error.command command))) s = _
  unfold EST.bind
  unfold Sent at sent
  rw [sent]
  rfl

/-- These four observed calls also suffice for the controller response.
No claim about the worker or physical release follows without pairing. -/
theorem retire_iff {result : Settlement} :
    client.retire grant s = .ok (.ok (.settlement result)) t ↔
    ∃ u, BeforeSettlement client grant.handle s u ∧
      Sent client grant.handle .settle (.settlement result) u t := by
  refine ⟨retire_sent, ?_⟩
  rintro ⟨u, ⟨b,r,revoked,confirmed,initiated,revoke,confirm,good⟩,settle⟩
  have bound : Succeeds (Client.bind client grant) .bound s b := by
    unfold Client.bind
    exact followed (from_sent initiated) (by rfl)
  unfold Client.retire
  refine followed bound ?_
  refine followed (from_sent revoke) ?_
  refine followed (from_sent confirm) ?_
  rcases good with rfl | rfl <;> exact followed (from_sent settle) (by rfl)

/-- The native interpreter uses the same settlement call for this grant,
preserving both worker IO boundaries. -/
theorem interpreted_settlement
    (ok : Hydra.Agent.Grpc.InterpretedCommand worker read nix h .settle (.settlement (.settled released)) s t) :
    worker.settle h s = .ok (.settled released) t := by
  change (worker.settle h >>= fun x => pure (.settlement x : Reply)) s =
    .ok (.settlement (.settled released)) t at ok
  obtain ⟨_, _, called, ret⟩ := EST.bind_ok.mp ok
  cases ret
  exact called

/-- Correlate precisely the last client send with a native settlement
invocation. Other cache entries and earlier calls remain independent. -/
theorem retire_paired (linked : DispatchHandle → Bool → Token → Token → Token → Token → Prop)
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

/-- Project the native confirmation response, without assuming the
worker's previous phase or a fresh supervisor observation. -/
theorem interpreted_confirmation {phase}
    (ok : Hydra.Agent.Grpc.InterpretedCommand worker read nix h .confirmQuiescence
      (.phase phase) s t) :
    worker.confirmQuiescence h s = .ok phase t := by
  change (worker.confirmQuiescence h >>= fun x => pure (.phase x : Reply)) s =
    .ok (.phase phase) t at ok
  obtain ⟨_, _, called, ret⟩ := EST.bind_ok.mp ok
  cases ret
  exact called

/-- Attribute the confirmation leading to a controller settlement reply.
Pair this send with its actual handler independently of the settlement
handler. A tombstone or cached quiescence needs no supervisor call. -/
theorem retire_supervised
    {executor : SupervisedExecution.Executor UInt64 UInt64 String Store.Realization.Bundle}
    {boundary : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {launches journal}
    (route : worker.RetirementRoute launches journal boundary)
    (identity : boundary.identity grant.handle = executor.managed.identity grant.handle)
    (supervised : boundary.quiesce = executor.managed.quiesce)
    (linked : DispatchHandle → Phase → Token → Token → Token → Token → Prop)
    (ok : client.retire grant s = .ok (.ok (.settlement (.settled released))) t)
    (paired : ∀ r u phase, Sent client grant.handle .confirmQuiescence (.phase (some phase)) r u →
      ∃ a b, linked grant.handle phase r u a b ∧
        Hydra.Agent.Grpc.InterpretedCommand worker read nix grant.handle .confirmQuiescence
          (.phase (some phase)) a b) :
    ∃ r u phase a b,
      Sent client grant.handle .confirmQuiescence (.phase (some phase)) r u ∧
      Sent client grant.handle .settle (.settlement (.settled released)) u t ∧
      linked grant.handle phase r u a b ∧
      worker.confirmQuiescence grant.handle a = .ok (some phase) b ∧
      (phase = .settled ∨ (phase = .quiescent ∧
        ∃ v prior, worker.ConfirmationRead grant.handle a v prior ∧
          (prior = .quiescent ∨ executor.Evidence grant.handle launches journal v))) := by
  obtain ⟨u, ⟨_, r, _, phase, _, _, sent, terminal⟩, settle⟩ := retire_sent ok
  obtain ⟨a, b, matched, handled⟩ := paired r u phase sent
  have called := interpreted_confirmation handled
  refine ⟨r, u, phase, a, b, sent, settle, matched, called, ?_⟩
  rcases terminal with rfl | settled
  · exact .inr ⟨rfl, executor.confirmed route identity supervised called⟩
  · exact .inl settled

private def Cut {α : Type} (act : ExceptT Error IO α) (cause : Failure) (s t : Token) : Prop :=
  act.run s = .ok (.error (.command .settle cause)) t

variable {cause : Failure}

private theorem cut_bind {α β : Type} {act : ExceptT Error IO α}
    {next : α → ExceptT Error IO β} (cut : Cut (act >>= next) cause s t) :
    Cut act cause s t ∨ ∃ x u, Succeeds act x s u ∧ Cut (next x) cause u t := by
  change EST.bind act.run (ExceptT.bindCont next) s = _ at cut
  unfold EST.bind at cut
  cases run : act.run s with
  | error => rw [run] at cut; cases cut
  | ok result u =>
    rw [run] at cut
    cases result with
    | error e =>
      change EST.Out.ok (Except.error e) u = EST.Out.ok (.error (.command .settle cause)) t at cut
      cases cut
      exact .inl run
    | ok x => exact .inr ⟨x, u, run, cut⟩

private theorem cut_call {cmd : Command} (cut : Cut (Client.call client grant cmd) cause s t) :
    cmd = .settle ∧ (client.send grant.handle cmd).toIO s = .ok (.error cause) t := by
  change EST.bind (client.send grant.handle cmd).toIO
    (fun a => pure (a.mapError (Error.command cmd))) s = _ at cut
  obtain ⟨result, u, sent, lost⟩ := EST.bind_ok.mp cut
  cases result <;> cases lost
  exact ⟨rfl, sent⟩

private theorem last_cut
    (cut : Cut (do
      let reply ← Client.call client grant .settle
      let .settlement answer := reply | throw (.unexpectedReply .settle reply)
      return Retirement.settlement answer) cause s t) :
    (client.send grant.handle .settle).toIO s = .ok (.error cause) t := by
  rcases cut_bind cut with failed | ⟨reply, _, _, returned⟩
  · exact (cut_call failed).2
  · cases reply <;> cases returned

/-- A command failure attributed to settlement was returned by this
last send after the preceding calls. It does not identify any
server effect. -/
theorem retire_cut
    (cut : client.retire grant s = .ok (.error (.command .settle cause)) t) :
    ∃ u, BeforeSettlement client grant.handle s u ∧
      (client.send grant.handle .settle).toIO u = .ok (.error cause) t := by
  unfold Client.retire at cut
  rcases cut_bind cut with failed | ⟨binding, b, initiated, afterBind⟩
  · unfold Client.bind at failed
    rcases cut_bind failed with failed | ⟨reply, _, _, returned⟩
    · cases (cut_call failed).1
    · cases reply <;> cases returned
  split at afterBind
  case isFalse => cases afterBind
  subst binding
  rcases cut_bind afterBind with failed | ⟨revoked, r, revoke, afterRevoke⟩
  · cases (cut_call failed).1
  cases revoked <;> try cases afterRevoke
  rename_i phase
  cases phase
  case none => cases afterRevoke
  rcases cut_bind afterRevoke with failed | ⟨confirmed, u, confirm, rest⟩
  · cases (cut_call failed).1
  cases confirmed <;> try cases rest
  rename_i phase
  cases phase
  case none => cases rest
  rename_i seen
  cases seen <;> try cases rest
  all_goals
    exact ⟨u, ⟨b, r, _, _, bound initiated, call_ok revoke, call_ok confirm, by simp⟩, last_cut rest⟩

/-- An independently correlated positive interpreter result can account
for a failed final send. The worker updated its exact cache entry and the
configured ledger reported a release under the narrower key and assignment.
A later negative receipt cannot supply the pairing premise. -/
theorem retire_cut_released {Read : Type} (Confirmed : Prop) {failure : IO.Error}
    {ledger : ReservedStore UInt64 UInt64 String (Evidenced.Decision ByteArray) Read}
    (linked : DispatchHandle → IO.Error → Token → Token → Token → Token → Prop)
    (route : worker.ReleasesTo ledger)
    (cut : client.retire grant s = .ok (.error (.command .settle (.unobserved failure))) t)
    (paired : ∀ u, (client.send grant.handle .settle).toIO u = .ok (.error (.unobserved failure)) t →
      ∃ a b, linked grant.handle failure u t a b ∧
        Hydra.Agent.Grpc.InterpretedCommand worker read nix grant.handle .settle
          (.settlement (.settled true)) a b) :
    ∃ u a b v w, BeforeSettlement client grant.handle s u ∧
      (client.send grant.handle .settle).toIO u = .ok (.error (.unobserved failure)) t ∧
      linked grant.handle failure u t a b ∧
      worker.SettlementEffect grant.handle true a b ∧
      worker.Released grant.handle v w ∧
      ledger.release grant.handle.key grant.handle.dispatch.assignment v = .ok true w ∧
      Step Confirmed .quiescent .settle .settled := by
  obtain ⟨u, prior, sent⟩ := retire_cut cut
  obtain ⟨a, b, matched, handled⟩ := paired u sent
  have effect := Worker.settlement_effect (interpreted_settlement handled)
  obtain ⟨v, w, release, step⟩ := effect.released_now (Confirmed := Confirmed)
  exact ⟨u, a, b, v, w, prior, sent, matched, effect, release, release.at_ledger route, step⟩

end Hydra.Controller.WorkerDispatch.GrpcHistory
