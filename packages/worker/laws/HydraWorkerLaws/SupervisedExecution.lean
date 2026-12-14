module

public import HydraWorker.ExecutionAuthority.Core
public import HydraExecutionLaws.RoutedQuiescence

/-! Adapt an independently supervised executor to managed worker recovery.
The executor's durable fence closes its launch permission. Its separate
observation joins all work authorized by that permission, including any
delegated work. No local process state is used to infer either fact. -/

namespace Hydra.Agent.SupervisedExecution

open Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Recovery (ExecutionIdentity Quiescence)

/-- The executor's immutable association with a particular held dispatch.
The configured boundary names the physical authority across reconnects. -/
public structure Binding (Operation Claimant Descriptor : Type) where
  /-- The boundary and occurrence named in the launch journal. -/
  identity : ExecutionIdentity
  /-- The request generation, assignment, and immutable grant fields. -/
  handle : Handle Operation Claimant Descriptor
  deriving DecidableEq

/-- The executor's confirmation that this binding can never launch again.
An exact retry returns the same reference. -/
public structure Fence (Operation Claimant Descriptor : Type) where
  /-- The exact launch permission that was closed. -/
  binding : Binding Operation Claimant Descriptor
  /-- The durable fence identifier within this execution boundary. -/
  reference : String

/-- The executor's positive drain observation, including any delegated work.
The observation comes from the same binding and after the referenced fence. -/
public structure Join (Operation Claimant Descriptor : Type) where
  /-- The attempt whose outstanding work was inspected. -/
  binding : Binding Operation Claimant Descriptor
  /-- The fence in force when inspecting the whole attempt. -/
  fence : String
  /-- The durable location or identifier of this drain observation. -/
  reference : String

variable {Operation Claimant Descriptor Output : Type}

/-- The configured, trusted executor operations. A cut can obscure the effect
of closing a launch or leave a read unavailable. The provider preserves and
authenticates the exact receipts across its supported recovery events. -/
public structure Executor (Operation Claimant Descriptor Output : Type) where
  /-- The stable identity of the authority across supported replacements. -/
  scope : String
  /-- A stable occurrence for the supplied dispatch in this scope. -/
  occurrence : Handle Operation Claimant Descriptor → String
  /-- Submit only on the provider's fresh, exact launch permission. -/
  launch : Binding Operation Claimant Descriptor → IO Output
  /-- Permanently stop admission of delayed or newly submitted launches. -/
  close : Binding Operation Claimant Descriptor → IO (Option (Fence Operation Claimant Descriptor))
  /-- Read joined work under the supplied fence, including pending delegation. -/
  observeJoin : Binding Operation Claimant Descriptor → String → IO (Option (Join Operation Claimant Descriptor))

variable [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]

private def validReference (value : String) : Bool :=
  !value.isEmpty && value.utf8ByteSize ≤ 4096

/-- Accept a retained drain reference only against the fence and complete
binding that are being retired. The journal retains this exact reference. -/
public def check (expected : Binding Operation Claimant Descriptor)
    (closed : Fence Operation Claimant Descriptor) (joined : Join Operation Claimant Descriptor) :
    Option Quiescence :=
  if closed.binding = expected ∧ joined.binding = expected ∧ joined.fence = closed.reference ∧
      validReference closed.reference = true ∧ validReference joined.reference = true then
    some ⟨expected.identity, joined.reference⟩
  else none

/-- An accepted observation refers to the exact grant twice and to one fence.
Physical coverage is the executor's responsibility. -/
public theorem check_exact {expected : Binding Operation Claimant Descriptor}
    {closed : Fence Operation Claimant Descriptor} {joined : Join Operation Claimant Descriptor}
    {receipt : Quiescence} (accepted : check expected closed joined = some receipt) :
    closed.binding = expected ∧ joined.binding = expected ∧ joined.fence = closed.reference ∧
      receipt = ⟨expected.identity, joined.reference⟩ := by
  unfold check at accepted
  split at accepted
  · rename_i exactBinding
    exact ⟨exactBinding.1, exactBinding.2.1, exactBinding.2.2.1, (Option.some.inj accepted).symm⟩
  · contradiction

/-- Under the provider's interpretation of the matched observations, the
attempt has no outstanding work or permission at a later settlement effect.
The inventory for this binding includes every delegated execution scope. -/
public theorem checked_quiet_at_effect {Physical : Type*}
    {expected : Binding Operation Claimant Descriptor}
    {closed : Fence Operation Claimant Descriptor} {joined : Join Operation Claimant Descriptor}
    {receipt : Quiescence} (accepted : check expected closed joined = some receipt)
    (history : Nat → Hydra.WorkerRecovery.Inventory Physical) {observedAt effect : Nat}
    (fenced : closed.binding = expected →
      Hydra.WorkerRecovery.RoutedQuiescence.NoNewOutstanding history Set.univ observedAt)
    (drained : joined.binding = expected → joined.fence = closed.reference →
      (history observedAt).outstanding = ∅)
    (later : observedAt ≤ effect) : (history effect).outstanding = ∅ := by
  obtain ⟨exactFence, exactJoin, sameFence, _⟩ := check_exact accepted
  have quiet : Set.univ ∩ (history observedAt).outstanding = ∅ := by
    simp [drained exactJoin sameFence]
  simpa using Hydra.WorkerRecovery.RoutedQuiescence.quiet_persists
    history Set.univ (fenced exactFence) quiet later

/-- Use the executor with the existing durable managed worker. A transport
failure leaves quiescence unconfirmed. An acknowledged fence without a
matching whole-work observation also leaves the hold charged. -/
public def Executor.managed (executor : Executor Operation Claimant Descriptor Output) :
    ManagedExecution Operation Claimant Descriptor Output where
  scope := executor.scope
  occurrence := executor.occurrence
  execute := fun expected handle => do
    unless expected = ⟨executor.scope, executor.occurrence handle⟩ do
      throw (IO.userError "executor launch identity does not match the retained occurrence")
    executor.launch ⟨expected, handle⟩
  quiesce := fun expected handle => do
    unless expected = ⟨executor.scope, executor.occurrence handle⟩ do return none
    let binding : Binding Operation Claimant Descriptor := ⟨expected, handle⟩
    let some closed ← executor.close binding | return none
    unless closed.binding = binding && validReference closed.reference do return none
    let some observed ← executor.observeJoin binding closed.reference | return none
    return check binding closed observed

end Hydra.Agent.SupervisedExecution
