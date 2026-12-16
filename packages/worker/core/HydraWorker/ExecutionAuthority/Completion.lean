module

public import HydraWorker.ExecutionAuthority.Observation
import HydraFoundation.EST
import all HydraWorker.ExecutionAuthority.Core
import all Init.System.ST
import all Init.System.IO

/-! A proposal is an observation, classification and call of the worker's
own completion authority, in order. A successful IO return from the outer
operation can still contain a failed guard call or a refusal. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : Token}

/-- The exact execution authority installed in this worker. Establishing
which durable history its methods implement is an adapter obligation. -/
public def UsesExecution (worker : Worker UInt64 UInt64 String Output Decision)
    (authority : Execution UInt64 UInt64 String Decision) : Prop :=
  ∀ handle, worker.execution handle = authority

/-- The guard installed for this handle. A remote service can retain the
original operation and descriptor when forwarding the call. -/
public def UsesExecutionAt (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (authority : Execution UInt64 UInt64 String Decision) : Prop :=
  worker.execution handle = authority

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
  obtain ⟨seen, u, obs, rest⟩ := EST.bind_ok.mp called
  cases seen with
  | none => cases rest
  | some observed =>
    simp only at rest
    cases reply : observed.reply with
    | none => rw [reply] at rest; cases rest
    | some localReply =>
      rw [reply] at rest
      obtain ⟨classified, v, policy, finish⟩ := EST.bind_ok.mp rest
      cases classified with
      | none => cases finish
      | some outcome =>
        obtain ⟨got, w, guard, ret⟩ := EST.bind_ok.mp finish
        cases ret
        refine ⟨observed, localReply, u, v, obs, observe_cache obs, reply, policy, ?_⟩
        intro authority uses
        rw [← show worker.execution handle = authority from uses]
        let command := (worker.execution handle).resolve handle.key handle.dispatch.claimant
          handle.dispatch.assignment decision
        change EST.Out.ok (command.toBaseIO v).val (command.toBaseIO v).state =
          EST.Out.ok result t at guard
        change command v = _
        unfold EIO.toBaseIO at guard
        cases response : command v <;> simp [response] at guard <;> simp [← guard.1, guard.2]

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
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp h
  obtain ⟨_, _, _, ret⟩ := EST.bind_ok.mp rest
  cases ret
  exact fun _ => rfl

/-- A managed worker may use a different guard for each exact dispatch. -/
public theorem managed_uses_execution_at {lineage execution release}
    {launches : Recovery.Journal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    (h : openManagedWorkerAt lineage execution release launches boundary s = .ok worker t)
    (handle : DispatchHandle) :
    worker.UsesExecutionAt handle (execution handle) := by
  unfold openManagedWorkerAt at h
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp h
  cases managed : launches.managed with
  | none => rw [managed] at rest; cases rest
  | some journal =>
    rw [managed] at rest
    obtain ⟨_, _, _, next⟩ := EST.bind_ok.mp rest
    obtain ⟨_, _, _, ret⟩ := EST.bind_ok.mp next
    cases ret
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
