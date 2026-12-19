module

public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorker.ExecutionAuthority.Observation
import HydraFoundationProof.WP
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
public import HydraWorkerLaws.ExecutionAuthority.Observation

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Completion

open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_throw_absurd {α : Type} {e : IO.Error} {a : α} {s t : Token}
    (h : (throw e : IO α) s = .ok a t) : False :=
  Triple.of_ok (show (MonadExceptOf.throw e : EIO IO.Error α) s = .ok a t from h)
    (Triple.intro fun u _ =>
      (Spec.throw_EIO (ε := IO.Error) (α := α) e
        (fun r v => r = a → v = t → False) (fun _ _ => True)).le_wp u trivial)

private theorem lift_toBaseIO_inv {α : Type} {x : IO α} {r : Except IO.Error α} {s t : Token}
    (h : (liftM x.toBaseIO : IO (Except IO.Error α)) s = .ok r t) :
    match r with
    | .ok a => x s = .ok a t
    | .error e => x s = .error e t := by
  cases r with
  | ok a =>
    have hwp := (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
      (fun r' u => r' = .ok a → u = t → x s = .ok a t) (fun _ _ => True)).le_wp s
      ((Spec.toBaseIO_EIO x (fun r' u => r' = .ok a → u = t → x s = .ok a t) estack⟨⟩).le_wp s
        (by
          rw [EIO.wp_apply_eq]
          cases x s with
          | ok _ _ => intro h1 h2; cases h1; subst h2; rfl
          | error _ _ => intro h1; cases h1))
    change (MonadLift.monadLift x.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok a) t at h
    rw [EIO.wp_apply_eq, h] at hwp
    exact hwp rfl rfl
  | error e =>
    have hwp := (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
      (fun r' u => r' = .error e → u = t → x s = .error e t) (fun _ _ => True)).le_wp s
      ((Spec.toBaseIO_EIO x (fun r' u => r' = .error e → u = t → x s = .error e t) estack⟨⟩).le_wp s
        (by
          rw [EIO.wp_apply_eq]
          cases x s with
          | ok _ _ => intro h1; cases h1
          | error _ _ => intro h1 h2; cases h1; subst h2; rfl))
    change (MonadLift.monadLift x.toBaseIO : IO (Except IO.Error α)) s = .ok (.error e) t at h
    rw [EIO.wp_apply_eq, h] at hwp
    exact hwp rfl rfl

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : Token}

/-- Specialize a shared guard to one dispatch. -/
public theorem UsesExecution.atHandle {authority : Execution UInt64 UInt64 String Decision}
    (uses : worker.UsesExecution authority) (handle : DispatchHandle) :
    worker.UsesExecutionAt handle authority := uses handle

/-- The actual call uses the key, claimant and assignment from this handle.
The selected guard may also retain the entire dispatch. -/
@[expose] public def Guard (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (decision : Decision) (receipt : Authorized.ResolveResult)
    (s t : Token) : Prop :=
  ∃ authority, worker.UsesExecutionAt handle authority ∧
    authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision s =
      .ok receipt t

/-- Once the installed authority is pinned, the guard names exactly its
resolve call, with no additional IO between that response and the return. -/
public theorem Guard.call_at {authority : Execution UInt64 UInt64 String Decision}
    {decision : Decision} {receipt : Authorized.ResolveResult}
    (guard : worker.Guard handle decision receipt s t) (uses : worker.UsesExecutionAt handle authority) :
    authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision s =
      .ok receipt t := by
  obtain ⟨other, pinned, called⟩ := guard
  have same : other = authority := Eq.trans (Eq.symm pinned) uses
  rwa [← same]

/-- A single shared execution authority also determines the guard for this handle. -/
public theorem Guard.call {authority : Execution UInt64 UInt64 String Decision}
    {decision : Decision} {receipt : Authorized.ResolveResult}
    (guard : worker.Guard handle decision receipt s t) (uses : worker.UsesExecution authority) :
    authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision s =
      .ok receipt t :=
  guard.call_at (uses.atHandle handle)

/-- Every proposal runs the installed guard after observation and classification.
Even a failed call returns its exact error and final world to the worker. -/
public theorem complete_attempt
    {classify : Except IO.Error Output → IO (Option Decision)}
    {decision : Decision} {result : Except IO.Error Authorized.ResolveResult}
    (called : worker.complete handle classify s = .ok (.proposed decision result) t) :
    ∃ observed reply u v,
      worker.observe handle s = .ok (some observed) u ∧
      (∃ rows, worker.CacheRead s rows ∧ (handle, observed.phase) ∈ rows) ∧
      observed.reply = some reply ∧ classify reply u = .ok (some decision) v ∧
      ∀ authority, worker.UsesExecutionAt handle authority →
        authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision v =
          match (generalizing := false) result with
          | .ok receipt => .ok receipt t
          | .error err => .error err t := by
  unfold complete at called
  obtain ⟨seen, u, obs, rest⟩ := eio_bind_ok called
  cases seen with
  | none => cases (eio_pure_ok rest).1
  | some observed =>
    simp only at rest
    cases reply : observed.reply with
    | none => rw [reply] at rest; cases (eio_pure_ok rest).1
    | some localReply =>
      rw [reply] at rest
      obtain ⟨classified, v, policy, finish⟩ := eio_bind_ok rest
      cases classified with
      | none => cases (eio_pure_ok finish).1
      | some outcome =>
        obtain ⟨got, w, guard, ret⟩ := eio_bind_ok finish
        obtain ⟨heq, rfl⟩ := eio_pure_ok ret
        cases heq
        refine ⟨observed, localReply, u, v, obs, observe_cache obs, reply, policy, ?_⟩
        intro authority uses
        rw [← show worker.execution handle = authority from uses]
        have inv := lift_toBaseIO_inv guard
        cases result <;> exact inv

/-- Invert a proposal carrying a returned guard receipt. The local reply
may be an error if the classifier accepts one. The observed phase belongs
to the exact cache read and need not persist through classification. -/
public theorem complete_proposed
    {classify : Except IO.Error Output → IO (Option Decision)}
    {decision : Decision} {receipt : Authorized.ResolveResult}
    (called : worker.complete handle classify s = .ok (.proposed decision (.ok receipt)) t) :
    ∃ observed reply u v,
      worker.observe handle s = .ok (some observed) u ∧
      (∃ rows, worker.CacheRead s rows ∧ (handle, observed.phase) ∈ rows) ∧
      observed.reply = some reply ∧ classify reply u = .ok (some decision) v ∧
      worker.Guard handle decision receipt v t := by
  obtain ⟨seen, reply, u, v, obs, cache, found, policy, guard⟩ := complete_attempt called
  exact ⟨seen, reply, u, v, obs, cache, found, policy, _, rfl, guard _ rfl⟩

/-- A successful ordinary opening installs the supplied ledger's execution
methods. This identifies the interface without assuming its effects. -/
public theorem ordinary_uses_execution {Read : Type} {ledger : ReservedStore UInt64 UInt64 String Decision Read}
    {execute : DispatchHandle → IO Output} {attest : DispatchHandle → IO Bool}
    {launches : Option (Recovery.Journal UInt64 UInt64 String)}
    (h : openWorker ledger execute attest launches s = .ok worker t) :
    worker.UsesExecution ledger.execution := by
  unfold openWorker openDirectWorker at h
  obtain ⟨_, _, _, rest⟩ := eio_bind_ok h
  obtain ⟨_, _, _, ret⟩ := eio_bind_ok rest
  obtain ⟨rfl, rfl⟩ := eio_pure_ok ret
  exact fun _ => rfl

/-- A managed worker may use a different guard for each exact dispatch. -/
public theorem managed_uses_execution_at {lineage execution release}
    {launches : Recovery.Journal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    (h : openManagedWorkerAt lineage execution release launches boundary s = .ok worker t)
    (handle : DispatchHandle) :
    worker.UsesExecutionAt handle (execution handle) := by
  unfold openManagedWorkerAt at h
  obtain ⟨_, _, _, rest⟩ := eio_bind_ok h
  cases managed : launches.managed with
  | none => rw [managed] at rest; exact absurd (eio_throw_absurd rest) False.elim
  | some journal =>
    rw [managed] at rest
    obtain ⟨_, _, _, next⟩ := eio_bind_ok rest
    obtain ⟨_, _, _, ret⟩ := eio_bind_ok next
    obtain ⟨rfl, rfl⟩ := eio_pure_ok ret
    rfl

/-- Managed opening also keeps this ledger's execution authority. -/
public theorem managed_uses_execution {Read : Type} {ledger : ReservedStore UInt64 UInt64 String Decision Read}
    {launches : Recovery.Journal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    (h : openManagedWorker ledger launches boundary s = .ok worker t) :
    worker.UsesExecution ledger.execution := by
  exact fun handle => managed_uses_execution_at (execution := fun _ => ledger.execution)
    (lineage := ledger.lineage) (release := fun h => ledger.release h.key h.dispatch.assignment)
    (launches := launches) (boundary := boundary) h handle

/-- Adding a launch check preserves a dispatch-specific guard. -/
public theorem UsesExecutionAt.withLaunchCheck {authority : Execution UInt64 UInt64 String Decision}
    (uses : worker.UsesExecutionAt handle authority) (check : DispatchHandle → IO Bool) :
    (worker.withLaunchCheck check).UsesExecutionAt handle authority := uses

/-- Adding a launch check preserves the installed guard. -/
public theorem UsesExecution.withLaunchCheck {authority : Execution UInt64 UInt64 String Decision}
    (uses : worker.UsesExecution authority) (check : DispatchHandle → IO Bool) :
    (worker.withLaunchCheck check).UsesExecution authority := uses

/-- A terminal-failure policy also leaves the guard unchanged. -/
public theorem UsesExecution.withTerminalJoinedFailure
    {plain : Worker UInt64 UInt64 String Output} {authority : Execution UInt64 UInt64 String}
    (uses : plain.UsesExecution authority) (claimant : UInt64) :
    (plain.withTerminalJoinedFailure claimant).UsesExecution authority := uses

end Hydra.Agent.ExecutionAuthority.Worker
