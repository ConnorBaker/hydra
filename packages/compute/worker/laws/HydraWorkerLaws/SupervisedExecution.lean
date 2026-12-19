module

public import HydraWorker.ExecutionAuthority.Core
public import HydraAuthorityLaws.Execution.RoutedQuiescence
public import HydraWorkerLaws.ExecutionAuthority.Retirement
import HydraFoundationProof.WP
import all HydraWorker.ExecutionAuthority.Core

/-! Adapt an independently supervised executor to managed worker recovery.
The executor's durable fence closes its launch permission. Its separate
observation joins all work authorized by that permission, including any
delegated work. No local process state is used to infer either fact. -/

namespace Hydra.Agent.SupervisedExecution

open Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Recovery (ExecutionIdentity Quiescence)
open Hydra.WP Std.WP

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

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The supervisor returned both receipts on this exact binding. The
second call used the first call's reference and returned at the end of
quiesce. These IO equations do not authenticate the supervisor. -/
@[expose] public def Executor.Observed (executor : Executor Operation Claimant Descriptor Output)
    (binding : Binding Operation Claimant Descriptor) (receipt : Quiescence) (a b : Token) : Prop :=
  ∃ closed u joined,
    executor.close binding a = .ok (some closed) u ∧
    executor.observeJoin binding closed.reference u = .ok (some joined) b ∧
    check binding closed joined = some receipt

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

/-- A fresh positive result of the managed callback requires a matched
close and join. A fence by itself cannot produce this result. -/
public theorem Executor.observed {executor : Executor Operation Claimant Descriptor Output}
    {identity handle receipt} {a b : Token}
    (ok : executor.managed.quiesce identity handle a = .ok (some receipt) b) :
    identity = executor.managed.identity handle ∧
      executor.Observed ⟨identity, handle⟩ receipt a b := by
  simp only [managed] at ok
  split at ok
  case isFalse => cases (eio_pure_ok ok).1
  rename_i same
  obtain ⟨seen, u, closed, rest⟩ := eio_bind_ok ok
  cases seen with
  | none => cases (eio_pure_ok rest).1
  | some fence =>
    dsimp only at rest
    split at rest
    case isFalse => cases (eio_pure_ok rest).1
    obtain ⟨reply, v, joined, last⟩ := eio_bind_ok rest
    cases reply with
    | none => cases (eio_pure_ok last).1
    | some drain =>
      obtain ⟨accepted, rfl⟩ := eio_pure_ok last
      exact ⟨same, fence, u, drain, closed, joined, accepted⟩

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (Journal ManagedJournal)

/-- A managed journal read for this supervisor and dispatch. On a miss,
the launch journal acknowledged retirement of a claim and the managed
journal accepted the exact newly observed evidence. -/
@[expose] public def Executor.Evidence (executor : Executor UInt64 UInt64 String Output)
    (handle : DispatchHandle) (launches : Journal UInt64 UInt64 String)
    (journal : ManagedJournal UInt64 UInt64 String) (v : Token) : Prop :=
  ∃ permission u,
    journal.read handle.key handle.dispatch v = .ok (some permission) u ∧
    permission.identity = executor.managed.identity handle ∧
    (permission.quiescence.isSome ∨
      (permission.quiescence = none ∧
        ∃ a receipt b c,
          launches.retire handle.key handle.dispatch u = .ok .claimed a ∧
          executor.Observed ⟨permission.identity, handle⟩ receipt a b ∧
          receipt.identity = permission.identity ∧
          journal.recordQuiet handle.key handle.dispatch receipt b = .ok true c))

/-- Distinguish a cached phase, retained journal evidence and freshly
matched supervisor calls. Only the last branch requires the supervisor to
be available. Result recovery may use an independent callback. -/
public theorem Executor.confirmed {Decision : Type}
    {executor : Executor UInt64 UInt64 String Output}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {handle : DispatchHandle} {launches journal} {s t : Token}
    (route : worker.RetirementRoute launches journal boundary)
    (identity : boundary.identity handle = executor.managed.identity handle)
    (supervised : boundary.quiesce = executor.managed.quiesce)
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t) :
    ∃ v phase, worker.ConfirmationRead handle s v phase ∧
      (phase = .quiescent ∨ executor.Evidence handle launches journal v) := by
  obtain ⟨v, phase, read, cached | quiet⟩ := route.confirmed ok
  · exact ⟨v, phase, read, .inl cached⟩
  obtain ⟨permission, u, found, same, result⟩ := quiet
  refine ⟨v, phase, read, .inr ⟨permission, u, found, same.trans identity, ?_⟩⟩
  rcases result with retained | ⟨absent, a, receipt, b, c, retired, checked, exactId, written⟩
  · exact .inl retained
  rw [supervised] at checked
  exact .inr ⟨absent, a, receipt, b, c, retired, (observed checked).2, exactId, written⟩

end Hydra.Agent.SupervisedExecution
