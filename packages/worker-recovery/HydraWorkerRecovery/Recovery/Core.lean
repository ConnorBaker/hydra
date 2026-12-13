module

public import HydraCompletionApi.Reserved
public import HydraWorkerRecovery.WorkerInstance

/-! A durable single-use launch permission for one exact held dispatch.

A claim commits before the caller can launch. A process can die between
these events. The retained claim therefore accounts for a launch that may
have occurred or a permission another process can still exercise.
Retirement of an unclaimed permission gives positive evidence that no
compliant worker started it. A claimed permission requires whole-attempt
evidence at the execution boundary before releasing capacity. -/

namespace Hydra.Agent.Recovery

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)

/-- The durable observation for one exact granted attempt. -/
public inductive Permission where
  /-- The given binding does not identify a grant in this ledger. -/
  | unknown
  /-- The exact grant has neither a claim nor a retirement. -/
  | unrecorded
  /-- A caller acquired the sole launch permission. Physical work may follow. -/
  | claimed
  /-- Retirement prevented a claim from ever being acquired. -/
  | retiredUnused
  /-- Retirement fenced fresh claims while a prior claim still needs accounting. -/
  | retiredClaimed
  deriving DecidableEq, Repr

/-- A claim yields authority to launch only on the fresh committing call. -/
public inductive Claim where
  /-- This caller acquired the sole permission. -/
  | acquired
  /-- That permission was already consumed. -/
  | alreadyClaimed
  /-- The binding is stale, unheld, or retired. -/
  | refused
  deriving DecidableEq, Repr

/-- A retirement observation says whether any caller acquired permission. -/
public inductive Retirement where
  /-- The recorded tombstone rules out both earlier and later claims. -/
  | unused
  /-- The old claim can still account for physical work or an in-flight start. -/
  | claimed
  /-- A retirement decision could not be established for this binding. -/
  | unavailable
  deriving DecidableEq, Repr

/-- An execution occurrence and the durable boundary that controls its handoff. -/
public structure ExecutionIdentity where
  /-- Stable identity of the configured execution authority and its ledger scope. -/
  boundary : String
  /-- An occurrence that the boundary never reassigns to a different attempt. -/
  occurrence : String
  deriving DecidableEq, Repr

/-- A positive, irrevocable drain observation from the executing boundary. -/
public structure Quiescence where
  /-- The same execution occurrence that was bound at claim time. -/
  identity : ExecutionIdentity
  /-- Stable reference to the checked closure and whole-attempt observation. -/
  evidence : String
  deriving DecidableEq, Repr

/-- The retained identity and possible drain observation of a managed claim. -/
public structure ManagedPermission where
  /-- Identity recorded in the transaction that consumed the permission. -/
  identity : ExecutionIdentity
  /-- The reference retained for permanent closure and drain of this identity. -/
  quiescence : Option String

/-- The exact dispatch and occurrence retained for a charged managed claim. -/
public structure ManagedBinding (OperationId Claimant Descriptor : Type) where
  /-- The request generation that authorized this dispatch. -/
  key : Key
  /-- The immutable grant whose slot remains held. -/
  dispatch : Dispatch OperationId Claimant Descriptor
  /-- Its occurrence within the queried boundary scope. -/
  occurrence : String

/-- A position in one authority's ordered inventory of held executions. -/
public structure ManagedCursor where
  /-- The request and generation in the inventory order. -/
  key : Key
  /-- The exact assignment within that generation. -/
  assignment : Authorized.Assignment

/-- The inventory position represented by a retained binding. -/
public def ManagedBinding.cursor (binding : ManagedBinding OperationId Claimant Descriptor) : ManagedCursor :=
  ⟨binding.key, binding.dispatch.assignment⟩

/-- Optional bounds on one authoritative inventory read. Pass back a cursor
from the same inventory, whose implementation fixes the ordering. -/
public structure ManagedScan where
  /-- Read strictly after this previously observed position. -/
  after : Option ManagedCursor := none
  /-- Maximum number of returned bindings. -/
  limit : Option Nat := none

/-- Managed launch and quiescence records coexist with older launch receipts.
A missing identity gives no authority to infer the state of a physical launch. -/
public structure ManagedJournal (OperationId Claimant Descriptor : Type) where
  /-- Read the identity and recorded evidence for this exact immutable dispatch. -/
  read : Key → Dispatch OperationId Claimant Descriptor → IO (Option ManagedPermission)
  /-- Acquire and bind one exact physical occurrence in the same transaction. -/
  claim : Key → Dispatch OperationId Claimant Descriptor → ExecutionIdentity → IO Claim
  /-- Retain a trusted quiescence observation for the exact retired claim.
  An exact repeat observes the same evidence. Conflicting evidence is refused. -/
  recordQuiet : Key → Dispatch OperationId Claimant Descriptor → Quiescence → IO Bool
  /-- Recover the held managed bindings for a protected execution scope in one snapshot. -/
  unsettled : (scope : String) → (scan : ManagedScan := {}) →
    IO (Array (ManagedBinding OperationId Claimant Descriptor))
  /-- At the authority, authorize retirement of an explicitly retired, resolved, or
  superseded claim. A current claim with no retirement request is preserved. -/
  retireUnsettled : Key → Dispatch OperationId Claimant Descriptor → ExecutionIdentity → IO Bool

/-- Operations for one stable launch authority. Launch only after `.acquired`
from a successful call. If a caller cannot observe the claim result, it
cannot launch. A read or exact retry never hands out that permission again. -/
public structure Journal (OperationId Claimant Descriptor : Type) where
  /-- Read the current retained permission state for an exact dispatch. -/
  read : Key → Dispatch OperationId Claimant Descriptor → IO Permission
  /-- Check the current held grant and commit one permission in that state. -/
  claim : Key → Dispatch OperationId Claimant Descriptor → IO Claim
  /-- Fence fresh claims and classify any prior permission. -/
  retire : Key → Dispatch OperationId Claimant Descriptor → IO Retirement
  /-- Optional support for an independently recoverable execution boundary. -/
  managed : Option (ManagedJournal OperationId Claimant Descriptor) := none
  /-- The protected reservation history checked in every launch transaction,
  when the backend provides a stable local identity. -/
  lineage : Option LedgerLineage := none

-- A private structure constructor alone allows the constructor tactic
-- to supply an arbitrary journal, including a managed retirement method.
private opaque directRepresentation :
    Σ carrier : Type, (String × Journal UInt64 UInt64 String ×
      (WorkerInstance → Key → Dispatch UInt64 UInt64 String → IO Claim)) ≃ carrier :=
  ⟨_, Equiv.refl _⟩

/-- Direct worker operations that exclude managed claims inside the
authority's launch and retirement transactions. -/
public def DirectJournal := directRepresentation.1

/-- Retained reservation scope checked by the direct journal. -/
public def DirectJournal.scope (direct : DirectJournal) : String :=
  (directRepresentation.2.symm direct).1

/-- Project the ordinary launch methods without managed execution rights. -/
public def DirectJournal.journal (direct : DirectJournal) : Journal UInt64 UInt64 String :=
  (directRepresentation.2.symm direct).2.1

/-- Present the worker lifetime at the same cut as permission consumption.
An ordinary direct journal refuses this operation. -/
public def DirectJournal.claimAt (direct : DirectJournal) (instanceId : WorkerInstance)
    (key : Key) (dispatch : Dispatch UInt64 UInt64 String) : IO Claim :=
  (directRepresentation.2.symm direct).2.2 instanceId key dispatch

end Hydra.Agent.Recovery
