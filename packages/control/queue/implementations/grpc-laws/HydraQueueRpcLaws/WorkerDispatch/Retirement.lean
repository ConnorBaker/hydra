module

public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerLaws.SupervisedExecution
public import HydraWorkerLaws.WorkerDispatch.Retirement
public import HydraWorkerServer.Grpc
import HydraFoundationProof.WP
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

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

variable {h : DispatchHandle} {client : Client} {grant : Grant} {worker : Native}
    {s t : Token} {released : Bool}
    {read : Key → IO (Evidenced.Observation ByteArray)} {nix : System.FilePath}

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

end

/-- The native interpreter uses the same settlement call for this grant,
preserving both worker IO boundaries. -/
public theorem interpreted_settlement
    (ok : Hydra.Agent.Grpc.InterpretedCommand worker read nix h .settle (.settlement (.settled released)) s t) :
    worker.settle h s = .ok (.settled released) t := by
  change (worker.settle h >>= fun x => pure (.settlement x : Reply)) s =
    .ok (.settlement (.settled released)) t at ok
  obtain ⟨_, _, called, ret⟩ := bind_ok.mp ok
  rw [pure_apply] at ret
  cases ret
  exact called

/-- Correlate precisely the last client send with a native settlement
invocation. Other cache entries and earlier calls remain independent. -/
public theorem retire_paired (linked : DispatchHandle → Bool → Token → Token → Token → Token → Prop)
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
public theorem interpreted_confirmation {phase}
    (ok : Hydra.Agent.Grpc.InterpretedCommand worker read nix h .confirmQuiescence
      (.phase phase) s t) :
    worker.confirmQuiescence h s = .ok phase t := by
  change (worker.confirmQuiescence h >>= fun x => pure (.phase x : Reply)) s =
    .ok (.phase phase) t at ok
  obtain ⟨_, _, called, ret⟩ := bind_ok.mp ok
  rw [pure_apply] at ret
  cases ret
  exact called

/-- Attribute the confirmation leading to a controller settlement reply.
Pair this send with its actual handler independently of the settlement
handler. A tombstone or cached quiescence needs no supervisor call. -/
public theorem retire_supervised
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

section Managed

local notation "Named" => Worker UInt64 UInt64 String Store.Realization.Bundle
local notation "Winner" => String → Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))

variable {named : Named} {winner : Winner} {scope : String}

private theorem confirm_managed {phase}
    (ok : Hydra.Agent.Grpc.managedControl named winner scope ⟨h, .confirmQuiescence⟩ s =
      .ok (.phase phase) t) :
    named.confirmQuiescence h s = .ok phase t := by
  unfold Hydra.Agent.Grpc.managedControl at ok
  obtain ⟨_, _, served, ret⟩ := bind_ok.mp ok
  dsimp only at ret
  rw [pure_apply] at ret
  cases ret
  unfold Hydra.Agent.Grpc.ordinaryControl Hydra.Agent.Grpc.interpret at served
  change (named.confirmQuiescence h >>= fun p => pure (.phase p : Reply)) s = _ at served
  obtain ⟨_, _, called, reply⟩ := bind_ok.mp served
  rw [pure_apply] at reply
  cases reply
  exact called

private theorem settle_managed
    (ok : Hydra.Agent.Grpc.managedControl named winner scope ⟨h, .settle⟩ s =
      .ok (.settlement (.settled true)) t) :
    named.settle h s = .ok (.settled true) t := by
  unfold Hydra.Agent.Grpc.managedControl at ok
  obtain ⟨_, _, served, ret⟩ := bind_ok.mp ok
  dsimp only at ret
  rw [pure_apply] at ret
  cases ret
  unfold Hydra.Agent.Grpc.ordinaryControl Hydra.Agent.Grpc.interpret at served
  change (named.settle h >>= fun p => pure (.settlement p : Reply)) s = _ at served
  obtain ⟨_, _, called, reply⟩ := bind_ok.mp served
  rw [pure_apply] at reply
  cases reply
  exact called

private theorem released_at {ledger : ReservedStore}
    (route : named.ReleasesTo ledger)
    (effect : named.SettlementEffect h true s t) :
    ∃ a b c, named.SettleRead h s a .quiescent ∧ named.SettlementGate h a b ∧
      ledger.release h.key h.dispatch.assignment b = .ok true c := by
  obtain ⟨u, rows, v, i, row, verified, fetched, found, cached | written⟩ := effect
  · cases cached.2.1
  obtain ⟨phase, b, c, _, gate, call, _⟩ := written
  exact ⟨v, b, c, ⟨u, rows, i, row, verified, fetched, found, phase⟩, gate,
    Worker.Released.at_ledger route call⟩

/-- Match the last two sends of one positive retirement to the ordinary
managed listener. The caller supplies the invocation pairing and rules
out a settled cache entry reverting between those calls. The calls need
not be adjacent on the worker. A cached confirmation needs separate
attribution, even when the ledger releases the charge now. -/
public theorem retire_managed {ledger : ReservedStore} {launches journal boundary}
    (route : named.RetirementRoute launches journal boundary)
    (releases : named.ReleasesTo ledger)
    (linked : Command → Reply → Token → Token → Token → Token → Prop)
    (ok : client.retire grant s = .ok (.ok (.settlement (.settled true))) t)
    (paired : ∀ r u phase,
      Sent client grant.handle .confirmQuiescence (.phase (some phase)) r u →
      Sent client grant.handle .settle (.settlement (.settled true)) u t →
      ∃ a b c d,
        linked .confirmQuiescence (.phase (some phase)) r u a b ∧
        linked .settle (.settlement (.settled true)) u t c d ∧
        Hydra.Agent.Grpc.managedControl named winner scope ⟨grant.handle, .confirmQuiescence⟩ a =
          .ok (.phase (some phase)) b ∧
        Hydra.Agent.Grpc.managedControl named winner scope ⟨grant.handle, .settle⟩ c =
          .ok (.settlement (.settled true)) d ∧
        (phase = .settled → ∀ x p, named.SettleRead grant.handle c x p → p = .settled)) :
    ∃ i revoked r u a b c d v prior x y z,
      Sent client grant.handle .bind (.binding .bound) s i ∧
      Sent client grant.handle .revoke (.phase (some revoked)) i r ∧
      Sent client grant.handle .confirmQuiescence (.phase (some .quiescent)) r u ∧
      Sent client grant.handle .settle (.settlement (.settled true)) u t ∧
      linked .confirmQuiescence (.phase (some .quiescent)) r u a b ∧
      linked .settle (.settlement (.settled true)) u t c d ∧
      named.confirmQuiescence grant.handle a = .ok (some .quiescent) b ∧
      named.ConfirmationRead grant.handle a v prior ∧
      (prior = .quiescent ∨ Worker.QuietRead grant.handle launches journal boundary v) ∧
      named.settle grant.handle c = .ok (.settled true) d ∧
      named.SettlementEffect grant.handle true c d ∧
      named.SettleRead grant.handle c x .quiescent ∧ named.SettlementGate grant.handle x y ∧
      ledger.release grant.handle.key grant.handle.dispatch.assignment y = .ok true z := by
  obtain ⟨u, ⟨i, r, revoked, phase, bound, stopped, check, accepted⟩, sent⟩ := retire_sent ok
  obtain ⟨a, b, c, d, first, last, confirmation, settlement, stable⟩ := paired r u phase check sent
  have call := settle_managed settlement
  have effect := Worker.settlement_effect call
  obtain ⟨x, y, z, read, gate, release⟩ := released_at releases effect
  have quiet := accepted.resolve_right fun done => by cases stable done x .quiescent read
  subst phase
  have confirmed := confirm_managed confirmation
  obtain ⟨v, prior, sample, source⟩ := route.confirmed confirmed
  exact ⟨i, revoked, r, u, a, b, c, d, v, prior, x, y, z, bound, stopped, check, sent, first, last,
    confirmed, sample, source, call, effect, read, gate, release⟩

end Managed

/-- An independently correlated positive interpreter result can account
for a failed final send. The worker updated its exact cache entry and the
configured ledger reported a release under the narrower key and assignment.
A later negative receipt cannot supply the pairing premise. -/
public theorem retire_cut_released {Read : Type} (Confirmed : Prop) {failure : IO.Error}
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
