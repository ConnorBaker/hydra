module

public import HydraWorker.WorkerDispatch
import all HydraWorker.WorkerDispatch
public import HydraFoundationProof.WP

/-! Recover actual controller calls from a successful advance. A client
may be an arbitrary adapter. An observed reply alone cannot identify a
physical worker or imply that its cache still has the reported phase. -/

namespace Hydra.Controller.WorkerDispatch

open Hydra.Agent.Control (Snapshot Reply Failure DispatchHandle Evidence Command CompletionReply)
open Hydra.WorkerExecution (StartResult)
open Hydra.WP Std.WP

variable {α β : Type} {s t : World}

private abbrev Succeeds (action : ExceptT Error IO α) (x : α) (s t : World) : Prop :=
  action.run s = .ok (.ok x) t

private theorem pure_ok {x v : α} (h : Succeeds (pure x) v s t) : x = v ∧ s = t := by
  change (pure (Except.ok x) : IO (Except Error α)) s = .ok (.ok v) t at h
  obtain ⟨hx, rfl⟩ := EIO.pure_ok h
  exact ⟨Except.ok.inj hx, rfl⟩

private theorem throw_not {x : Error} {v : α} (h : Succeeds (throw x) v s t) : False := by
  change (pure (Except.error x) : IO (Except Error α)) s = .ok (.ok v) t at h
  cases (EIO.pure_ok h).1

variable {client : Client} {grant : Grant}

/-- A particular invocation of the client adapter returned this reply.
No ordering of tokens is assumed beyond their use in sequential composition. -/
@[expose] public def Sent (client : Client) (handle : DispatchHandle) (c : Command) (reply : Reply)
    (s t : World) : Prop :=
  (client.send handle c).toIO s = .ok (.ok reply) t

private theorem call_ok {c : Command} {r : Reply} (h : Succeeds (client.call grant c) r s t) :
    Sent client grant.handle c r s t := by
  unfold Succeeds Client.call at h
  dsimp only [ExceptT.run] at h
  obtain ⟨a, u, hs, hp⟩ := EIO.bind_ok h
  obtain ⟨heq, rfl⟩ := EIO.pure_ok hp
  cases a with
  | error => cases heq
  | ok _ =>
    cases heq
    exact BaseIO.toIO_eq_ok.mpr (EIO.lift_BaseIO_ok hs)

private theorem continue_ok {x : ExceptT Error IO α} {f : α → ExceptT Error IO β} {a : α}
    (h : Succeeds x a s t) : (x >>= f).run s = (f a).run t := by
  rw [ExceptT.run_bind, EIO.bind_of_ok _ h]

private theorem call_of_sent {c : Command} {r : Reply}
    (h : Sent client grant.handle c r s t) :
    Succeeds (client.call grant c) r s t := by
  unfold Succeeds Client.call
  dsimp only [ExceptT.run, ExceptT.mk]
  rw [EIO.bind_of_ok _ (show (liftM (client.send grant.handle c) : IO _) s = .ok (.ok r) t from
    BaseIO.toEIO_eq_ok.mpr (BaseIO.toIO_eq_ok.mp h))]
  exact EIO.pure_eq _ t

private theorem bind_of_sent
    (h : Sent client grant.handle .bind (.binding .bound) s t) :
    Succeeds (client.bind grant) .bound s t := by
  unfold Client.bind Succeeds
  rw [continue_ok (call_of_sent h)]
  dsimp only [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
  exact EIO.pure_eq _ t

private theorem observe_of_sent {snapshot : Snapshot}
    (h : Sent client grant.handle .observe (.observation (some snapshot)) s t)
    (fits : snapshot.replyFitsPhase = true) :
    Succeeds (client.observe grant) (some snapshot) s t := by
  unfold Client.observe Succeeds
  rw [continue_ok (call_of_sent h)]
  simp only [Option.all_some, fits, ↓reduceIte, pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
  exact EIO.pure_eq _ t

private theorem bound {b} (h : Succeeds (client.bind grant) b s t) :
    Sent client grant.handle .bind (.binding b) s t := by
  unfold Client.bind at h
  obtain ⟨r, u, call, ret⟩ := ExceptT.bind_ok h
  cases r <;> try exact (throw_not ret).elim
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  exact call_ok call

private theorem read {snap} (h : Succeeds (client.observe grant) snap s t) :
    Sent client grant.handle .observe (.observation snap) s t ∧
      snap.all Snapshot.replyFitsPhase = true := by
  unfold Client.observe at h
  obtain ⟨r, u, call, ret⟩ := ExceptT.bind_ok h
  cases r <;> try exact (throw_not ret).elim
  simp only at ret
  split at ret
  · obtain ⟨rfl, rfl⟩ := pure_ok ret
    exact ⟨call_ok call, by assumption⟩
  · exact (throw_not ret).elim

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

private theorem policy {a : IO Bool} {b : Bool}
    (h : Succeeds (liftM a.toBaseIO) (.ok b) s t) : a s = .ok b t := by
  unfold Succeeds at h
  change (Except.ok <$> (MonadLift.monadLift a.toBaseIO : IO (Except IO.Error Bool))) s = .ok (.ok (.ok b)) t at h
  rw [map_eq_pure_bind] at h
  obtain ⟨r, u, hl, hp⟩ := EIO.bind_ok h
  obtain ⟨heq, hu⟩ := EIO.pure_ok hp
  cases Except.ok.inj heq
  rw [hu] at hl
  exact EIO.lift_toBaseIO_ok hl

private theorem lifted_policy {action : IO Bool} {b : Bool} (h : action s = .ok b t) :
    Succeeds (liftM action.toBaseIO) (.ok b) s t := by
  unfold Succeeds
  change (Except.ok <$> (MonadLift.monadLift action.toBaseIO : IO (Except IO.Error Bool))) s = .ok (.ok (.ok b)) t
  rw [map_eq_pure_bind]
  have hl : (MonadLift.monadLift action.toBaseIO : IO (Except IO.Error Bool)) s = .ok (.ok b) t :=
    BaseIO.toEIO_eq_ok.mpr (EIO.toBaseIO_eq_ok.mpr h)
  rw [EIO.bind_of_ok _ hl]
  exact EIO.pure_eq _ t

variable {accept : Evidence → IO Bool} {snapshot : Snapshot} {started : Option StartResult}
  {completion : Option CompletionReply}

private theorem proposal_ok {seen start}
    (h : Succeeds (client.propose grant accept seen start)
      (.observed (some snapshot) started completion) s t) :
    seen = some snapshot ∧ start = started ∧
      Proposal client grant.handle accept snapshot completion s t := by
  unfold Client.propose at h
  split at h
  · rename_i e he
    obtain ⟨r, u, test, ret⟩ := ExceptT.bind_ok h
    rcases r with _ | (_ | _)
    · exact (throw_not ret).elim
    · obtain ⟨eq, rfl⟩ := pure_ok ret
      cases eq
      simp only [Option.bind_some] at he
      exact ⟨rfl, rfl, by unfold Proposal; rw [he]; exact policy test⟩
    · obtain ⟨r, v, call, done⟩ := ExceptT.bind_ok ret
      cases r <;> try exact (throw_not done).elim
      obtain ⟨eq, rfl⟩ := pure_ok done
      cases eq
      simp only [Option.bind_some] at he
      exact ⟨rfl, rfl, by unfold Proposal; rw [he]; exact ⟨_, policy test, call_ok call⟩⟩
  · rename_i _ he
    obtain ⟨eq, rfl⟩ := pure_ok h
    cases eq
    simp only [Option.bind_some] at he
    refine ⟨rfl, rfl, ?_⟩
    unfold Proposal
    split
    · rename_i evidence found
      exact (he evidence found).elim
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
  unfold Client.advance at h
  obtain ⟨binding, b, initiated, afterBind⟩ := ExceptT.bind_ok h
  split at afterBind
  case isFalse =>
    obtain ⟨eq, _⟩ := pure_ok afterBind
    contradiction
  subst binding
  obtain ⟨seen, u, initial, afterRead⟩ := ExceptT.bind_ok afterBind
  split at afterRead
  · rename_i pending
    obtain ⟨r, v, start, rest⟩ := ExceptT.bind_ok afterRead
    cases r <;> try
      obtain ⟨_, _, thrown, _⟩ := ExceptT.bind_ok rest
      exact (throw_not thrown).elim
    obtain ⟨_, w, fresh, done⟩ := ExceptT.bind_ok rest
    obtain ⟨rfl, rfl, proposal⟩ := proposal_ok done
    cases seen with
    | none => contradiction
    | some first =>
      simp at pending
      exact ⟨(read fresh).2, _, _, _, bound initiated,
        ⟨_, _, pending, (read initial).2, (read initial).1, call_ok start⟩,
        (read fresh).1, proposal⟩
  · rename_i ordinary
    obtain ⟨rfl, rfl, proposal⟩ := proposal_ok afterRead
    simp at ordinary
    exact ⟨(read initial).2, _, _, _, bound initiated, ⟨ordinary, rfl⟩, (read initial).1, proposal⟩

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
  cases started with
  | none => exact calls
  | some result =>
    obtain ⟨first, w, pending, _, read, start⟩ := calls
    exact ⟨first, w, pending, read, start⟩

private theorem propose_of_trace (trace : Proposal client grant.handle accept snapshot completion s t) :
    Succeeds (client.propose grant accept (some snapshot) started)
      (.observed (some snapshot) started completion) s t := by
  unfold Proposal at trace
  unfold Client.propose Succeeds
  simp only [Option.bind_some]
  split at trace
  · rename_i evidence found
    simp only [found]
    cases completion with
    | none =>
      rw [continue_ok (lifted_policy trace)]
      dsimp only [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
      exact EIO.pure_eq _ t
    | some reply =>
      obtain ⟨u, accepted, sent⟩ := trace
      rw [continue_ok (lifted_policy accepted)]
      simp only
      rw [continue_ok (call_of_sent sent)]
      dsimp only [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
      exact EIO.pure_eq _ t
  · rename_i noResult
    obtain ⟨rfl, rfl⟩ := trace
    split
    · rename_i evidence found
      exact (noResult evidence found).elim
    · dsimp only [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
      exact EIO.pure_eq _ s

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
  unfold Client.advance
  rw [continue_ok (bind_of_sent binding)]
  simp only [↓reduceIte]
  cases started with
  | none =>
    obtain ⟨ordinary, rfl⟩ := before
    rw [continue_ok (observe_of_sent observed fits)]
    simp only [Option.any_some, beq_iff_eq, ite_eq_right ordinary]
    exact propose_of_trace proposed
  | some result =>
    obtain ⟨first, x, pending, valid, initial, launch⟩ := before
    rw [continue_ok (observe_of_sent initial valid)]
    simp only [Option.any_some, pending, beq_self_eq_true, ↓reduceIte]
    rw [continue_ok (call_of_sent launch)]
    rw [continue_ok (observe_of_sent observed fits)]
    exact propose_of_trace proposed

end Hydra.Controller.WorkerDispatch
