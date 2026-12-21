module

public import HydraWorker.WorkerDispatch
public import HydraWorker.WorkerDispatch.Grant
public import HydraWorker.Control
public import HydraCompletionApi.Reserved
public import HydraAuthority.GrantProposal
public import HydraFoundationProof.WP
import all HydraWorker.WorkerDispatch
import all HydraWorker.WorkerDispatch.Grant

/-! Recover an exact dispatch and actual controller calls from a successful
advance. A client may be an arbitrary adapter. An observed reply alone cannot
identify a physical worker or imply that its cache still has the reported phase. -/

namespace Hydra.Controller.WorkerDispatch
open Hydra.WP Std.WP
open Hydra.Agent.Control (Snapshot Reply Failure DispatchHandle Evidence Command CompletionReply)
open Hydra.Completion (Key ReservedStore)
open Hydra.Completion.GrantRecovery (Result)
open Hydra.WorkerExecution (StartResult)
-- A private structure constructor would still allow clients to fill
-- the fields by type with the constructor tactic.

private theorem observed_eq (handle : DispatchHandle) (grant : Grant) : observed handle = grant ↔ grant.handle = handle :=
  representation.2.eq_symm_apply.symm.trans eq_comm

/-- Every dispatch handle determines a matching grant witness. -/
public theorem exists_grant (handle : DispatchHandle) : ∃ grant : Grant, grant.handle = handle :=
  ⟨observed handle, (observed_eq handle (observed handle)).mp rfl⟩
variable {α β : Type} {s t : World}

/-- A positive current observation recovers exactly the dispatch and key
from the supplied store, with no additional IO effects. -/
public theorem current_iff (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (key : Key) (grant : Grant) :
    current authority key s = .ok (some grant) t ↔
      ∃ dispatch, authority.dispatch key s = .ok (some dispatch) t ∧ grant.handle = ⟨key, dispatch⟩ := by
  unfold current; rw [EIO.bind_eq]
  cases authority.dispatch key s with
  | error => simp
  | ok result => cases result <;> simp [EIO.pure_eq, observed_eq, and_comm]

/-- A positive recovery is exactly a winning receipt for the full proposal.
The recovered handle carries its original claimant, assignment and work.
This observation says nothing about whether the hold remains current. -/
public theorem recover_iff (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (grant : Grant) :
    recover authority call s = .ok (.granted grant) t ↔
      ∃ assignment, authority.lookupGrantReceipt call.key call.operation call.request s =
          .ok (some (.recorded (.granted assignment))) t ∧
        grant.handle = ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩ := by
  unfold recover; rw [EIO.bind_eq]
  cases authority.lookupGrantReceipt call.key call.operation call.request s with
  | error => simp
  | ok result => rcases result with _ | ⟨(_ | _)⟩ | _ | _ <;> simp [EIO.pure_eq, observed_eq, and_comm]

private abbrev Succeeds (action : ExceptT Error IO α) (x : α) (s t : World) : Prop :=
  action.run s = .ok (.ok x) t

private theorem pure_ok {x v : α} (h : Succeeds (pure x) v s t) : x = v ∧ s = t := by
  simpa [Succeeds, ExceptT.run_pure, EIO.pure_ok_iff] using h

private theorem throw_not {x : Error} {v : α} (h : Succeeds (throw x) v s t) : False := by
  simp [Succeeds, ExceptT.run_throw, EIO.pure_eq] at h
variable {client : Client} {grant : Grant}

/-- A particular invocation of the client adapter returned this reply.
No ordering of tokens is assumed beyond their use in sequential composition. -/
@[expose] public def Sent (client : Client) (handle : DispatchHandle) (c : Command) (reply : Reply)
    (s t : World) : Prop :=
  (client.send handle c).toIO s = .ok (.ok reply) t

private theorem call_ok {c : Command} {r : Reply} (h : Succeeds (client.call grant c) r s t) :
    Sent client grant.handle c r s t := by
  obtain ⟨a, _, hs, hp⟩ := EIO.bind_ok h; obtain ⟨heq, rfl⟩ := EIO.pure_ok hp
  cases a <;> cases heq; exact BaseIO.toIO_eq_ok.mpr (EIO.lift_BaseIO_ok hs)

private theorem continue_ok {x : ExceptT Error IO α} {f : α → ExceptT Error IO β} {a : α}
    (h : Succeeds x a s t) : (x >>= f).run s = (f a).run t := by
  rw [ExceptT.run_bind, EIO.bind_of_ok _ h]

private theorem call_of_sent {c : Command} {r : Reply} (h : Sent client grant.handle c r s t) :
    Succeeds (client.call grant c) r s t := by
  simp [Succeeds, Client.call, ExceptT.run, ExceptT.mk, EIO.pure_eq,
    EIO.bind_of_ok _ (show (liftM (client.send grant.handle c) : IO _) s = .ok (.ok r) t from
      BaseIO.toEIO_eq_ok.mpr (BaseIO.toIO_eq_ok.mp h))]

private theorem bind_of_sent (h : Sent client grant.handle .bind (.binding .bound) s t) :
    Succeeds (client.bind grant) .bound s t := by
  simp [Succeeds, Client.bind, continue_ok (call_of_sent h), ExceptT.run_pure, EIO.pure_eq]

private theorem observe_of_sent {snapshot : Snapshot}
    (h : Sent client grant.handle .observe (.observation (some snapshot)) s t)
    (fits : snapshot.replyFitsPhase = true) :
    Succeeds (client.observe grant) (some snapshot) s t := by
  simp [Succeeds, Client.observe, continue_ok (call_of_sent h), fits, ExceptT.run_pure, EIO.pure_eq]

private theorem bound {b} (h : Succeeds (client.bind grant) b s t) :
    Sent client grant.handle .bind (.binding b) s t := by
  apply Triple.of_ExceptT_ok h; unfold Client.bind
  set_option experimental.vcgen true in vcgen; subst_vars; exact call_ok ‹_›

private theorem read {snap} (h : Succeeds (client.observe grant) snap s t) :
    Sent client grant.handle .observe (.observation snap) s t ∧
      snap.all Snapshot.replyFitsPhase = true := by
  apply Triple.of_ExceptT_ok h; unfold Client.observe
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> [exact call_ok ‹_›; simp_all]

/-- Direct calls from the final snapshot to the returned progress. Only an
accepted local success triggers the exact completion request. The policy
and the adapter can perform arbitrary effects of their own. -/
@[expose] public def Proposal (client : Client) (handle : DispatchHandle) (accept : Evidence → IO Bool)
    (snap : Snapshot) (result : Option CompletionReply) (s t : World) : Prop :=
  match snap.localReply with
  | some (.ok evidence) =>
    match result with
    | none => accept evidence s = .ok false t
    | some reply => ∃ u, accept evidence s = .ok true u ∧
        Sent client handle (.complete evidence) (.completion reply) u t
  | _ => result = none ∧ s = t

private theorem policy {a : IO Bool} {b : Bool} (h : Succeeds (liftM a.toBaseIO) (.ok b) s t) : a s = .ok b t := by
  apply Triple.of_ExceptT_ok h; set_option experimental.vcgen true in vcgen <;> simp_all

private theorem lifted_policy {action : IO Bool} {b : Bool} (h : action s = .ok b t) :
    Succeeds (liftM action.toBaseIO) (.ok b) s t := by
  change (Except.ok <$> (liftM action.toBaseIO : IO (Except IO.Error Bool))) s = .ok (.ok (.ok b)) t
  rw [map_eq_pure_bind, EIO.bind_of_ok _ (show (liftM action.toBaseIO : IO (Except IO.Error Bool)) s = .ok (.ok b) t from
    BaseIO.toEIO_eq_ok.mpr (EIO.toBaseIO_eq_ok.mpr h)), EIO.pure_eq]
variable {accept : Evidence → IO Bool} {snapshot : Snapshot} {started : Option StartResult} {completion : Option CompletionReply}

section
set_option experimental.vcgen true

private theorem proposal_ok {seen start}
    (h : Succeeds (client.propose grant accept seen start) (.observed (some snapshot) started completion) s t) :
    seen = some snapshot ∧ start = started ∧ Proposal client grant.handle accept snapshot completion s t := by
  change id _; apply Triple.of_ExceptT_ok h; unfold Client.propose Client.call; vcgen
  all_goals
    simp only [Except.ok.injEq, id] at *
    cases ‹Progress.observed seen start _ = Progress.observed (some snapshot) started completion›
    subst_vars; refine ⟨rfl, rfl, ?_⟩; unfold Proposal
  · rw [‹snapshot.localReply = some (Except.ok _)›]; exact ‹accept _ _ = .ok false _›
  · rw [‹snapshot.localReply = some (Except.ok _)›]; exact ⟨_, ‹accept _ _ = .ok true _›,
      call_ok (show Succeeds (client.call grant (.complete _)) (.completion _) _ _ from ‹_›)⟩
  · split
    · exact False.elim (‹∀ (e : Evidence), _ = some (Except.ok e) → False› _ (by simpa using ‹_ = _›))
    · exact ⟨rfl, rfl⟩

/-- Direct calls between a positive bind and the final observation. Only a
pending first snapshot causes a start, followed by a fresh observation. -/
@[expose] public def BeforeObservation (client : Client) (handle : DispatchHandle) (snapshot : Snapshot)
    (started : Option StartResult) (s t : World) : Prop :=
  match started with
  | none => snapshot.phase ≠ .pending ∧ s = t
  | some result => ∃ (first : Snapshot) (u : World), first.phase = .pending ∧
      Sent client handle .observe (.observation (some first)) s u ∧
      Sent client handle .start (.start result) u t

/-- The positive prefix with the phase check on the first observation.
A pending snapshot that carries a local reply stops advance before Start. -/
@[expose] public def CheckedBeforeObservation (client : Client) (handle : DispatchHandle)
    (snapshot : Snapshot) (started : Option StartResult) (s t : World) : Prop :=
  match started with
  | none => BeforeObservation client handle snapshot none s t
  | some result => ∃ (first : Snapshot) (u : World), first.phase = .pending ∧
      first.replyFitsPhase = true ∧
      Sent client handle .observe (.observation (some first)) s u ∧
      Sent client handle .start (.start result) u t

private theorem advance_checked
    (h : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) started completion)) t) :
    snapshot.replyFitsPhase = true ∧
    ∃ b u v, Sent client grant.handle .bind (.binding .bound) s b ∧
      CheckedBeforeObservation client grant.handle snapshot started b u ∧
      Sent client grant.handle .observe (.observation (some snapshot)) u v ∧
      Proposal client grant.handle accept snapshot completion v t := by
  change id _; apply Triple.of_ExceptT_ok h; unfold Client.bind Client.observe Client.call; vcgen
  all_goals try contradiction
  all_goals
    subst_vars; simp only [Option.any_eq_true, Option.all_eq_true, id] at *
    obtain ⟨rfl, rfl, prop⟩ := proposal_ok ‹(client.propose grant accept _ _).run _ = _›
    refine ⟨‹∀ y, some snapshot = some y → y.replyFitsPhase = true› snapshot rfl, _, _, _,
      call_ok (show Succeeds (client.call grant .bind) (.binding .bound) _ _ from ‹_›), ?_,
      call_ok (show Succeeds (client.call grant .observe) (.observation (some snapshot)) _ _ from ‹_›), prop⟩
  · obtain ⟨first, hmem, hp⟩ := ‹∃ y, _ = some y ∧ _›; cases hmem
    exact ⟨first, _, by simpa using hp, ‹∀ y, some first = some y → y.replyFitsPhase = true› first rfl,
      call_ok (show Succeeds (client.call grant .observe) (.observation (some first)) _ _ from ‹_›),
      call_ok (show Succeeds (client.call grant .start) (.start _) _ _ from ‹_›)⟩
  · exact ⟨fun hp => ‹¬ ∃ y, some snapshot = some y ∧ _› ⟨snapshot, rfl, by simp [hp]⟩, rfl⟩

end

/-- Even a custom adapter cannot return a local result through advance
at a phase preceding launch. No continuity between distinct caches is needed. -/
public theorem advance_local_reply
    (h : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) started completion)) t)
    (reported : snapshot.localReply = some result) :
    snapshot.phase ≠ .held ∧ snapshot.phase ≠ .pending := by
  simpa [Snapshot.replyFitsPhase, reported] using (advance_checked h).1

/-- A positive snapshot recovers the checked replies to the actual calls
in this invocation. The prefix and proposal use the same handle and share
the observation's IO boundaries, even if it followed a declined start. -/
public theorem advance_observed
    (h : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) started completion)) t) :
    ∃ b u v, Sent client grant.handle .bind (.binding .bound) s b ∧
      BeforeObservation client grant.handle snapshot started b u ∧
      Sent client grant.handle .observe (.observation (some snapshot)) u v ∧
      Proposal client grant.handle accept snapshot completion v t := by
  obtain ⟨_, b, u, v, bound, calls, observed, proposed⟩ := advance_checked h
  refine ⟨b, u, v, bound, ?_, observed, proposed⟩
  cases started with | none => exact calls | some _ => exact ⟨_, _, calls.choose_spec.choose_spec.1,
    calls.choose_spec.choose_spec.2.2.1, calls.choose_spec.choose_spec.2.2.2⟩

private theorem propose_of_trace (trace : Proposal client grant.handle accept snapshot completion s t) :
    Succeeds (client.propose grant accept (some snapshot) started)
      (.observed (some snapshot) started completion) s t := by
  unfold Proposal at trace; unfold Client.propose Succeeds; simp only [Option.bind_some]
  split at trace
  · rename_i evidence found; simp only [found]
    cases completion with
    | none => rw [continue_ok (lifted_policy trace), ExceptT.run_pure, EIO.pure_eq]
    | some _ =>
      obtain ⟨_, accepted, sent⟩ := trace
      rw [continue_ok (lifted_policy accepted), continue_ok (call_of_sent sent), ExceptT.run_pure, EIO.pure_eq]
  · rename_i noResult; obtain ⟨rfl, rfl⟩ := trace; split
    · exact (noResult _ ‹_›).elim
    · rw [ExceptT.run_pure, EIO.pure_eq]

/-- Exact positive advance of one callable worker route. The initial and
final observations satisfy the worker-phase check. Completing the sequence
also requires the caller's actual policy result at the observed IO state. -/
public theorem advance_observed_iff :
    client.advance grant accept s = .ok (.ok (.observed (some snapshot) started completion)) t ↔
      snapshot.replyFitsPhase = true ∧
      ∃ b u v, Sent client grant.handle .bind (.binding .bound) s b ∧
        CheckedBeforeObservation client grant.handle snapshot started b u ∧
        Sent client grant.handle .observe (.observation (some snapshot)) u v ∧
        Proposal client grant.handle accept snapshot completion v t := by
  refine ⟨advance_checked, ?_⟩
  rintro ⟨fits, b, u, v, binding, before, observed, proposed⟩
  unfold Client.advance; rw [continue_ok (bind_of_sent binding)]; simp only [↓reduceIte]
  cases started with
  | none => obtain ⟨ordinary, rfl⟩ := before; rw [continue_ok (observe_of_sent observed fits)]
            simp only [Option.any_some, beq_iff_eq, ite_eq_right ordinary]; exact propose_of_trace proposed
  | some _ =>
    obtain ⟨_, _, pending, valid, initial, launch⟩ := before
    rw [continue_ok (observe_of_sent initial valid)]; simp only [Option.any_some, pending, beq_self_eq_true, ↓reduceIte]
    rw [continue_ok (call_of_sent launch), continue_ok (observe_of_sent observed fits)]; exact propose_of_trace proposed
end Hydra.Controller.WorkerDispatch
