module

public import Hydra.Agent
public import Hydra.Completion.Reserved
public import Hydra.Denotation.WorkerExecution
import Std.Sync.Mutex

/-!
# Live realization authority

Route an assignment to one live worker authority. A handle binds its exact
dispatch to the hold in the worker's configured ledger. The worker mediates
all launches and releases for these handles. Each operation observes the same
in-process authority, so a lost reply can be recovered while it stays live.

Starting records one local action, which may involve Nix daemons or external
builders. The action's reply reports only the local result. Releasing a hold
after an action requires a trusted whole-attempt observation at the execution
boundary. Worker restart, cross-worker binding, and correspondence between
that external observation and the physical execution have separate obligations.
-/

namespace Hydra.Agent.ExecutionAuthority

open Hydra.Completion Hydra.WorkerExecution
open Hydra.Completion.GrantRecovery (Dispatch)

/-- The exact association of a logical generation with one held dispatch. -/
public structure Handle (OperationId Claimant Descriptor : Type) where
  /-- The generation in the configured ledger. -/
  key : Key
  /-- The immutable operation, claimant, assignment and work supplied by the ledger. -/
  dispatch : Dispatch OperationId Claimant Descriptor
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

/-- The worker's phase and the optional local action reply. -/
public structure Observation (Output : Type) where
  /-- The worker state, with an accepted local action counted as active. -/
  phase : Phase
  /-- A returned local result, including transport failure, independent of quiescence. -/
  reply : Option (Except IO.Error Output)

/-- What happened when a caller interpreted a returned local result. -/
public inductive CompletionResult where
  /-- This worker has no exact binding for the handle. -/
  | unknown
  /-- The local action reply is still unavailable. -/
  | noReply
  /-- The policy proposed no decision. -/
  | abstained
  /-- The guarded command and its observed receipt or uncertain I/O result. -/
  | proposed (outcome : Outcome) (receipt : Except IO.Error Authorized.ResolveResult)

/-- The observed settlement of an exact hold within this worker. -/
public inductive Settlement where
  /-- This live worker has no exact binding for the handle. -/
  | unknown
  /-- The worker lacks confirmed quiescence. -/
  | busy
  /-- The hold was released or was already absent on an exact retry. -/
  | settled (releasedNow : Bool)
  deriving DecidableEq, Repr

private structure Entry (OperationId Claimant Descriptor Output : Type) where
  handle : Handle OperationId Claimant Descriptor
  phase : Phase
  action : Option (Task (Except IO.Error Output))

/-- A scoped execution authority for one live worker. -/
public structure Worker (OperationId Claimant Descriptor Output : Type) where
  private mk ::
  private ledger : ReservedStore OperationId Claimant Descriptor
  private execute : Handle OperationId Claimant Descriptor → IO Output
  private attestQuiescence : Handle OperationId Claimant Descriptor → IO Bool
  private entries : Std.Mutex (Array (Entry OperationId Claimant Descriptor Output))

variable {OperationId Claimant Descriptor Output : Type}

/-- Create the live worker. The action executes the supplied handle's work.
Quiescence evidence covers all physical work for exactly that handle, including
work delegated outside the local client, and may follow a failed local reply. -/
public def openWorker (ledger : ReservedStore OperationId Claimant Descriptor)
    (execute : Handle OperationId Claimant Descriptor → IO Output)
    (attestQuiescence : Handle OperationId Claimant Descriptor → IO Bool) :
    BaseIO (Worker OperationId Claimant Descriptor Output) := do
  return ⟨ledger, execute, attestQuiescence, ← Std.Mutex.new #[]⟩

private def findEntry (entries : Array (Entry OperationId Claimant Descriptor Output))
    (handle : Handle OperationId Claimant Descriptor) :
    Option (Nat × Entry OperationId Claimant Descriptor Output) := do
  let index ← entries.findIdx? fun row =>
    row.handle.key == handle.key && row.handle.dispatch.assignment == handle.dispatch.assignment
  return (index, ← entries[index]?)

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

private def findExact (entries : Array (Entry OperationId Claimant Descriptor Output))
    (handle : Handle OperationId Claimant Descriptor) :
    Option (Nat × Entry OperationId Claimant Descriptor Output) :=
  (findEntry entries handle).filter fun (_, row) => decide (row.handle = handle)

private def Entry.observe (row : Entry OperationId Claimant Descriptor Output) :
    BaseIO (Observation Output) := do
  let reply ← match row.action with
    | none => pure none
    | some task => if ← IO.hasFinished task then some <$> IO.wait task else pure none
  return ⟨row.phase, reply⟩

namespace Worker

/-- Bind the exact current held dispatch. Exact repeats recover the binding
before consulting current authority, including when it has since retired. -/
public def bind (worker : Worker OperationId Claimant Descriptor Output)
    (handle : Handle OperationId Claimant Descriptor) : IO BindResult := worker.entries.atomically do
  let entries ← get
  if let some (_, row) := findEntry entries handle then
    return if row.handle = handle then .bound else .conflict
  let current ← worker.ledger.execution.dispatch handle.key
  unless current = some handle.dispatch do return .unavailable
  let armed := Phase.held.advance (.begin : Event Unit)
  set (entries.push ⟨handle, armed, none⟩)
  return .bound

/-- Hand off an exact bound handle to one local action. A duplicate start sees
the recorded action. A fresh start reobserves the held dispatch before handoff. -/
public def start (worker : Worker OperationId Claimant Descriptor Output)
    (handle : Handle OperationId Claimant Descriptor) : IO StartResult := worker.entries.atomically do
  let entries ← get
  let some (index, row) := findExact entries handle | return .unavailable
  let (reply, next) := row.phase.start
  match reply with
  | .started =>
    let current ← worker.ledger.execution.dispatch handle.key
    unless current = some handle.dispatch do return .unavailable
    let action ← IO.asTask (worker.execute handle) (prio := .dedicated)
    set (entries.set! index { row with phase := next, action := some action })
    return .started
  | .existing | .unavailable => return reply

/-- Read one exact handle at this live worker, including an active phase with
an unavailable local reply. Missing bindings cannot recover a worker that
has lost its local entries. -/
public def observe (worker : Worker OperationId Claimant Descriptor Output)
    (handle : Handle OperationId Claimant Descriptor) : BaseIO (Option (Observation Output)) :=
    worker.entries.atomically do
  let some (_, row) := findExact (← get) handle | return none
  some <$> row.observe

/-- Recover the live worker's unsettled bindings without remembered handles.
The inventory includes bindings whose logical request has already completed. -/
public def inventory (worker : Worker OperationId Claimant Descriptor Output) :
    BaseIO (Array (Handle OperationId Claimant Descriptor × Observation Output)) :=
  worker.entries.atomically do
    let entries ← get
    (entries.filter (fun row => decide (row.phase ≠ .settled))).mapM fun row =>
      return (row.handle, ← row.observe)

/-- Disable future local launches under the exact handle. Revoking a launched
action leaves it charged while it may still execute. -/
public def revoke (worker : Worker OperationId Claimant Descriptor Output)
    (handle : Handle OperationId Claimant Descriptor) : BaseIO (Option Phase) := worker.entries.atomically do
  let entries ← get
  let some (index, row) := findExact entries handle | return none
  let next := row.phase.advance (.revoke : Event Unit)
  set (entries.set! index { row with phase := next })
  return some next

/-- Seek positive whole-attempt evidence only after the local action returned.
An unsuccessful or uncertain observation leaves the phase intact. No new
local launch can occur once the first local action has returned. -/
public def confirmQuiescence (worker : Worker OperationId Claimant Descriptor Output)
    (handle : Handle OperationId Claimant Descriptor) : IO (Option Phase) := do
  let some observed ← worker.observe handle | return none
  match observed.phase, observed.reply with
  | .active, some _ | .stopping, some _ =>
    unless ← worker.attestQuiescence handle do return some observed.phase
    worker.entries.atomically do
      let entries ← get
      let some (index, row) := findExact entries handle | return none
      let next := row.phase.advance (.confirmQuiescence : Event Unit)
      set (entries.set! index { row with phase := next })
      return some next
  | _, _ => return some observed.phase

/-- Interpret the returned local evidence and propose the policy's decision
through the existing guarded completion operation. Logical completion leaves
physical retirement and settlement unchanged. -/
public def complete (worker : Worker OperationId Claimant Descriptor Output)
    (handle : Handle OperationId Claimant Descriptor)
    (classify : Except IO.Error Output → IO (Option Outcome)) : IO CompletionResult := do
  let some observed ← worker.observe handle | return .unknown
  let some reply := observed.reply | return .noReply
  let some outcome ← classify reply | return .abstained
  let receipt ← (worker.ledger.execution.resolve handle.key handle.dispatch.claimant
    handle.dispatch.assignment outcome).toBaseIO
  return .proposed outcome receipt

/-- Release a quiescent exact handle's hold. The in-process tombstone survives
an uncertain release, so a retry can settle without permitting a new launch. -/
public def settle (worker : Worker OperationId Claimant Descriptor Output)
    (handle : Handle OperationId Claimant Descriptor) : IO Settlement := worker.entries.atomically do
  let entries ← get
  let some (index, row) := findExact entries handle | return .unknown
  match row.phase with
  | .settled => return .settled false
  | .quiescent =>
    let released ← worker.ledger.release handle.key handle.dispatch.assignment
    let next := row.phase.advance (.settle : Event Unit)
    set (entries.set! index { row with phase := next })
    return .settled released
  | _ => return .busy

end Worker

/-- The selected executable work for one Nix realization. The controller
supplies this selection from the immutable dispatch descriptor. -/
public structure NixSelection where
  /-- The selected origin store. -/
  origin : Store.Nix.Client
  /-- The selected build store. -/
  target : Store.Nix.Client
  /-- The store directory shared by origin and target. -/
  storeDir : System.FilePath
  /-- The admitted evaluation report for this output. -/
  job : Evaluator.Iets.Job
  /-- The requested named output. -/
  output : String

/-- Run typed external Nix realization in one live worker scope. Whole-attempt
quiescence is supplied independently of the checked realization bundle. -/
public def openNix (ledger : ReservedStore OperationId Claimant Descriptor)
    (nix : System.FilePath)
    (resolve : Descriptor → IO NixSelection)
    (attestQuiescence : Handle OperationId Claimant Descriptor → IO Bool) :
    BaseIO (Worker OperationId Claimant Descriptor Store.Realization.Bundle) :=
  openWorker ledger (fun handle => do
    let selected ← resolve handle.dispatch.descriptor
    Hydra.Agent.realizeFrom nix selected.origin selected.target selected.storeDir selected.job selected.output)
    attestQuiescence

end Hydra.Agent.ExecutionAuthority
