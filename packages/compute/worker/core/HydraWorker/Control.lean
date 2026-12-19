module

public import HydraCompletionApi.GrantRecovery
public import HydraWorkerApi.Protocol.WorkerControl
public import HydraAuthority.WorkerExecution
public import Init.System.IO
import Batteries.Data.Except

/-! Value types shared by a worker and its callers. A transport supplies the
correlation and delivery checks needed to report one of these observations. -/

namespace Hydra.Agent.ExecutionAuthority

open Hydra.Completion

/-- The exact association of a logical generation with one held dispatch. -/
public structure Handle (OperationId Claimant Descriptor : Type) where
  /-- The generation in the configured ledger. -/
  key : Key
  /-- The immutable operation, claimant, assignment and work supplied by the ledger. -/
  dispatch : GrantRecovery.Dispatch OperationId Claimant Descriptor
  deriving DecidableEq

/-- The outcome of binding an exact handle to this live worker. -/
public inductive BindResult where
  /-- This binding exists, including when recovered after a lost reply. -/
  | bound
  /-- The current held dispatch could not authorize a new binding. -/
  | unavailable
  /-- The generation and assignment already bind a different submission. -/
  | conflict
  deriving DecidableEq, Repr

/-- The observed settlement of an exact hold within this worker. -/
public inductive Settlement where
  /-- This live worker has no exact binding for the handle. -/
  | unknown
  /-- The worker lacks confirmed quiescence. -/
  | busy
  /-- The hold was released or was already absent on an exact retry. -/
  | settled (releasedNow : Bool)
  deriving DecidableEq, Repr

end Hydra.Agent.ExecutionAuthority

namespace Hydra.Agent.Control

open Hydra.Agent.ExecutionAuthority (BindResult Handle Settlement)
open Hydra.Completion
open Hydra.WorkerExecution (Phase StartResult)

/-- The exact operation, claimant, and descriptor used by the native workers. -/
public abbrev DispatchHandle := Handle UInt64 UInt64 String

/-- The checked result of one selected output. -/
public abbrev Evidence := Hydra.Protocol.WorkerControl.Evidence

/-- The logical operation requested on one bound dispatch. -/
public abbrev Command := Hydra.Protocol.WorkerControl.Command

/-- The worker phase and optional local action reply. A local failure is an
observation independent of the execution's quiescence. -/
public structure Snapshot where
  /-- The execution phase reported by the worker. -/
  phase : Phase
  /-- A local result, which may already be present before the worker can settle. -/
  localReply : Option (Except Unit Evidence)
  deriving DecidableEq, Repr

/-- A held or pending cache has no local action result, even if another
cache has launched this dispatch. Retirement can preserve a prior result. -/
@[expose] public def Snapshot.replyFitsPhase (snapshot : Snapshot) : Bool :=
  snapshot.localReply.isNone || (snapshot.phase != .held && snapshot.phase != .pending)

/-- The worker's observation of a guarded completion request. -/
public inductive CompletionReply where
  /-- There is no recognized exact binding. -/
  | unknown
  /-- The local action's reply is unavailable. -/
  | noReply
  /-- The observed evidence did not justify a proposed decision. -/
  | abstained
  /-- The completion authority returned this exact receipt. -/
  | decided (receipt : Authorized.ResolveResult)
  deriving DecidableEq, Repr

/-- The logical worker observation for a delivered command. -/
public inductive Reply where
  /-- The result of binding this exact dispatch. -/
  | binding (result : BindResult)
  /-- The worker's observation of starting or recovering an execution. -/
  | start (result : StartResult)
  /-- The current phase and local action result for a recognized dispatch. -/
  | observation (result : Option Snapshot)
  /-- The phase observed while revoking or confirming quiescence. -/
  | phase (result : Option Phase)
  /-- The observation of a guarded logical completion. -/
  | completion (result : CompletionReply)
  /-- The observation of an exact physical hold release. -/
  | settlement (result : Settlement)
  deriving DecidableEq, Repr

/-- Declined calls and calls whose effect remains unobserved. An immediate
refusal can be reported only when the adapter establishes that observation. -/
public inductive Failure where
  /-- The caller's adapter rejected the request before submission. -/
  | invalidRequest (message : String)
  /-- The worker refused the exact launch selection before any worker effect. -/
  | launchRejected
  /-- The worker refused the reservation scope or claimant before any effect. -/
  | scopeRejected
  /-- The call returned no usable evidence about the command's effect. -/
  | unobserved (cause : IO.Error)

end Hydra.Agent.Control
