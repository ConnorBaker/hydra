module

public import HydraWorker.Control
public import HydraWorkerRecovery.Recovery.Core
public import HydraCompletionApi.Reserved
public import HydraAuthority.WorkerExecution
import Std.Sync.Mutex

/-!
# Live realization authority

Route an assignment to one live worker authority. A handle binds its exact
dispatch to the hold in the worker's configured ledger. The worker mediates
all launches and releases for these handles. Each operation observes the same
in-process authority, so a lost reply can be recovered while it stays live.

Starting records one local action, which may delegate work to other
executors. The action's reply reports only the local result. Releasing a hold
after an action requires a trusted whole-attempt observation at the execution
boundary. An optional durable launch authority fences duplicate starts after
process replacement. Recovering consumed permissions still requires physical
execution evidence.
-/

namespace Hydra.Agent.ExecutionAuthority

open Hydra.Completion Hydra.WorkerExecution
open Hydra.Completion.GrantRecovery (Dispatch)

/-- The worker's phase and the optional local action reply. -/
public structure Observation (Output : Type) where
  /-- The worker state, with an accepted local action counted as active. -/
  phase : Phase
  /-- A returned local result, including transport failure, independent of quiescence. -/
  reply : Option (Except IO.Error Output)

/-- What happened when a caller interpreted a returned local result. -/
public inductive CompletionResult (Decision : Type := Outcome) where
  /-- This worker has no exact binding for the handle. -/
  | unknown
  /-- The local action reply is still unavailable. -/
  | noReply
  /-- The policy proposed no decision. -/
  | abstained
  /-- The guarded command and its observed receipt or uncertain I/O result. -/
  | proposed (outcome : Decision) (receipt : Except IO.Error Authorized.ResolveResult)

private structure Entry (OperationId Claimant Descriptor Output : Type) where
  handle : Handle OperationId Claimant Descriptor
  phase : Phase
  action : Option (Task (Except IO.Error Output))

/-- A trusted boundary for complete physical execution occurrences. All
launches, including delegated work, must use this boundary. A positive
quiescence receipt permanently excludes any further work under the identity,
including a durable claim acquired before execution reached the boundary. -/
public structure ManagedExecution (OperationId Claimant Descriptor Output : Type) where
  /-- This protected boundary's immutable scope within the launch journal. -/
  scope : String
  /-- The stable execution occurrence chosen for this exact dispatch in this scope. -/
  occurrence : Handle OperationId Claimant Descriptor → String
  /-- Hand off the action only through the identified physical boundary. -/
  execute : Recovery.ExecutionIdentity → Handle OperationId Claimant Descriptor → IO Output
  /-- Fence the handoff and attest that all physical work in the occurrence has ended. -/
  quiesce : Recovery.ExecutionIdentity → Handle OperationId Claimant Descriptor →
    IO (Option Recovery.Quiescence)
  /-- Recover a checked historical success for the exact execution. This
  observation makes no change to launch permissions or physical settlement. -/
  recoverResult : Option (Recovery.ExecutionIdentity → Handle OperationId Claimant Descriptor →
    IO (Option Output)) := none
  /-- Passively observe a retained, joined command failure for this occurrence.
  A positive observation permits physical retirement independently of any
  logical outcome. The observation itself must never fence an in-flight launch. -/
  recoverJoinedFailure : Option (Recovery.ExecutionIdentity →
    Handle OperationId Claimant Descriptor → IO Bool) := none
  /-- Bind retained execution evidence to the worker's checked launch authority
  before any execution or recovery can use this boundary. -/
  pinLedger : Option LedgerLineage → IO Unit := fun _ => pure ()

/-- A scoped execution authority for one live worker. -/
public structure Worker (OperationId Claimant Descriptor Output : Type) (Decision : Type := Outcome) where
  private mk ::
  private lineage : Option LedgerLineage
  private execution : Handle OperationId Claimant Descriptor → Execution OperationId Claimant Descriptor Decision
  private release : Handle OperationId Claimant Descriptor → IO Bool
  private execute : Handle OperationId Claimant Descriptor → IO Output
  private attestQuiescence : Handle OperationId Claimant Descriptor → Bool → IO Bool
  private launches : Option (Recovery.Journal OperationId Claimant Descriptor)
  private managed : Option (Recovery.ManagedJournal OperationId Claimant Descriptor ×
    ManagedExecution OperationId Claimant Descriptor Output)
  private entries : Std.Mutex (Array (Entry OperationId Claimant Descriptor Output))
  private launchCheck : Option (Handle OperationId Claimant Descriptor → IO Bool)
  private terminalFailure : Option (Claimant × Decision)

variable {OperationId Claimant Descriptor Output Decision Read : Type}

/-- Replace the completion-time quiescence callback without opening the private constructor. -/
public def Worker.withAttestQuiescence
    (worker : Worker OperationId Claimant Descriptor Output Decision)
    (attest : Handle OperationId Claimant Descriptor → Bool → IO Bool) :
    Worker OperationId Claimant Descriptor Output Decision :=
  { worker with attestQuiescence := attest }

/-- Recover the same identity used to register this dispatch and scope. -/
public def ManagedExecution.identity (boundary : ManagedExecution OperationId Claimant Descriptor Output)
    (handle : Handle OperationId Claimant Descriptor) : Recovery.ExecutionIdentity :=
  ⟨boundary.scope, boundary.occurrence handle⟩

/-- The cache is private to one ledger for the lifetime of this worker.
A mutable route address cannot change this identity. -/
public def Worker.ledgerIdentity (worker : Worker OperationId Claimant Descriptor Output Decision) :
    Option String :=
  worker.lineage.map (·.identity)

private def Worker.verify (worker : Worker OperationId Claimant Descriptor Output Decision) : IO Unit :=
  worker.lineage.forM (·.verify)

private def checkLedger (ledger : Option LedgerLineage)
    (launches : Option (Recovery.Journal OperationId Claimant Descriptor)) : IO Unit := do
  if let some journal := launches then
    let origin := fun p : LedgerLineage => (p.domain, p.identity)
    unless ledger.map origin == journal.lineage.map origin do
      throw (IO.userError "worker launch journal and reservation histories differ")
    journal.lineage.forM (·.verify)
  ledger.forM (·.verify)

/-- Open a direct worker with only the authority needed after assignment.
Each operation receives the original handle so a remote implementation can
validate the full dispatch before acting on the narrower ledger keys. -/
public def openDirectWorker (lineage : Option LedgerLineage)
    (execution : Handle OperationId Claimant Descriptor → Execution OperationId Claimant Descriptor Decision)
    (release : Handle OperationId Claimant Descriptor → IO Bool)
    (execute : Handle OperationId Claimant Descriptor → IO Output)
    (attest : Handle OperationId Claimant Descriptor → Bool → IO Bool)
    (launches : Option (Recovery.Journal OperationId Claimant Descriptor)) :
    IO (Worker OperationId Claimant Descriptor Output Decision) := do
  checkLedger lineage launches
  return ⟨lineage, execution, release, execute, attest, launches, none, ← Std.Mutex.new #[], none, none⟩

/-- Create the live worker. The action executes the supplied handle's work.
Quiescence evidence covers all physical work for exactly that handle, including
work delegated outside the local client, and may follow a failed local reply.
With durable launches, every worker for the ledger uses the same launch journal. -/
public def openWorker (ledger : ReservedStore OperationId Claimant Descriptor Decision Read)
    (execute : Handle OperationId Claimant Descriptor → IO Output)
    (attestQuiescence : Handle OperationId Claimant Descriptor → IO Bool)
    (launches : Option (Recovery.Journal OperationId Claimant Descriptor) := none) :
    IO (Worker OperationId Claimant Descriptor Output Decision) :=
  openDirectWorker ledger.lineage (fun _ => ledger.execution)
    (fun h => ledger.release h.key h.dispatch.assignment) execute (fun h _ => attestQuiescence h) launches

/-- Bind the same protected launch history to a provider that needs the full
dispatch to authorize execution, completion and release. -/
public def openManagedWorkerAt (lineage : Option LedgerLineage)
    (execution : Handle OperationId Claimant Descriptor → Execution OperationId Claimant Descriptor Decision)
    (release : Handle OperationId Claimant Descriptor → IO Bool)
    (launches : Recovery.Journal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output) :
    IO (Worker OperationId Claimant Descriptor Output Decision) := do
  checkLedger lineage (some launches)
  let some journal := launches.managed
    | throw (IO.userError "worker launch journal does not support managed execution")
  boundary.pinLedger lineage
  return ⟨lineage, execution, release, (fun h => boundary.execute (boundary.identity h) h),
    (fun _ _ => pure false), some launches, some (journal, boundary), ← Std.Mutex.new #[], none, none⟩

/-- Create a worker whose exact execution occurrences survive supervisor
replacement. The journal and the boundary must be shared by every managed
worker in this scope. Ordinary launch claims carry no such boundary identity. -/
public def openManagedWorker (ledger : ReservedStore OperationId Claimant Descriptor Decision Read)
    (launches : Recovery.Journal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output) :
    IO (Worker OperationId Claimant Descriptor Output Decision) :=
  openManagedWorkerAt ledger.lineage (fun _ => ledger.execution)
    (fun h => ledger.release h.key h.dispatch.assignment) launches boundary

/-- Check work-specific eligibility before a fresh launch consumes its exact
permission. The check can observe metadata and may decline or fail. Replays
and evidence recovery use the retained handle. -/
public def Worker.withLaunchCheck (worker : Worker OperationId Claimant Descriptor Output Decision)
    (check : Handle OperationId Claimant Descriptor → IO Bool) :
    Worker OperationId Claimant Descriptor Output Decision :=
  { worker with launchCheck := some check }

/-- Authorize the bounded managed sweep to propose failure for this
claimant's current dispatch on positive retained joined-command evidence.
All workers serving the protected boundary must agree on this policy.
A local action error or transport failure alone supplies no such evidence. -/
public def Worker.withTerminalJoinedFailure (worker : Worker OperationId Claimant Descriptor Output)
    (claimant : Claimant) : Worker OperationId Claimant Descriptor Output :=
  { worker with terminalFailure := some (claimant, .failed) }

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

private def managedPermission (journal : Recovery.ManagedJournal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output)
    (handle : Handle OperationId Claimant Descriptor) : IO (Option Recovery.ManagedPermission) := do
  return (← journal.read handle.key handle.dispatch).filter fun permission =>
    decide (permission.identity = boundary.identity handle)

/-- Bind the exact current held dispatch. Exact repeats recover the live
binding before consulting current authority. A durable retired-unused marker
can restore a quiescent binding after process replacement. Managed claims can
restore a potentially live binding and retained evidence can restore a
quiescent binding. A result can be observed separately when the execution
boundary implements recovery. -/
public def bind (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) : IO BindResult := worker.entries.atomically do
  worker.verify
  let entries ← get
  if let some (_, row) := findEntry entries handle then
    return if row.handle = handle then .bound else .conflict
  let permission : Option Recovery.Permission ←
    worker.launches.mapM fun journal => journal.read handle.key handle.dispatch
  let phase : Option Phase ← match permission with
    | some .retiredUnused => pure (some .quiescent)
    | none | some .unrecorded =>
      let current ← (worker.execution handle).dispatch handle.key
      pure <| if current = some handle.dispatch then some .pending else none
    | some .claimed | some .retiredClaimed =>
      let some (journal, boundary) := worker.managed | pure none
      let managed ← managedPermission journal boundary handle
      pure <| managed.map fun claim =>
        if claim.quiescence.isSome then .quiescent else .active
    | some .unknown => pure none
  let some phase := phase | return .unavailable
  set (entries.push ⟨handle, phase, none⟩)
  return .bound

private def checkFreshLaunch (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) : IO Bool := do
  let some check := worker.launchCheck | return true
  let pending ← worker.entries.atomically do
    return (findExact (← get) handle).any fun (_, row) => row.phase == .pending
  unless pending do return false
  unless (← (worker.execution handle).dispatch handle.key) = some handle.dispatch do return false
  check handle

/-- Hand off an exact bound handle to one local action. Optional fresh-launch
eligibility checks run outside the local lock. The guarded start then rereads
the local phase and acquires single-use authority under the exact dispatch.
A duplicate start observes the recorded action. An uncertain claim supplies
no authority to launch. -/
public def start (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) : IO StartResult := do
  worker.verify
  let ready ← checkFreshLaunch worker handle
  worker.entries.atomically do
    let entries ← get
    let some (index, row) := findExact entries handle | return .unavailable
    if row.phase = .active && row.action.isNone then return .unavailable
    let (reply, next) := row.phase.start
    match reply with
    | .started =>
      unless ready do return .unavailable
      if let some (journal, boundary) := worker.managed then
        unless (← journal.claim handle.key handle.dispatch (boundary.identity handle)) = .acquired do
          return .unavailable
      else if let some journal := worker.launches then
        unless (← journal.claim handle.key handle.dispatch) = .acquired do return .unavailable
      else
        let current ← (worker.execution handle).dispatch handle.key
        unless current = some handle.dispatch do return .unavailable
      let action ← IO.asTask (worker.execute handle) (prio := .dedicated)
      set (entries.setIfInBounds index { row with phase := next, action := some action })
      return .started
    | .existing | .unavailable => return reply

private def observeLocal (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) : BaseIO (Option (Observation Output)) :=
    worker.entries.atomically do
  let some (_, row) := findExact (← get) handle | return none
  some <$> row.observe

/-- Read one exact handle at this live worker. With a recoverable execution
boundary, an unavailable local success can be recovered from the exact
retained occurrence. The execution phase is observed independently. -/
public def observe (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) : IO (Option (Observation Output)) := do
  worker.verify
  let some observed ← worker.observeLocal handle | return none
  if observed.reply.any (·.isOk) || observed.phase == .pending || observed.phase == .held then
    return some observed
  let some (journal, boundary) := worker.managed | return some observed
  let some recover := boundary.recoverResult | return some observed
  let recovered ← (OptionT.run do
    let claim ← OptionT.mk (managedPermission journal boundary handle)
    OptionT.mk (recover claim.identity handle)).toBaseIO
  if let .ok (some output) := recovered then
    return some { observed with reply := some (.ok output) }
  return some observed

/-- Recover the observation of a retired managed winner in a private,
one-read attachment. The same journal and boundary as the serving worker
supply the quiescence and checked result. A retired claim alone says
nothing about quiescence, and quiescence does not establish release.
The caller supplies a successful dispatch reader for this ledger and scope. -/
public def observeRetired (worker : Worker OperationId Claimant Descriptor Output Decision)
    (winner : Key → IO (Option (Dispatch OperationId Claimant Descriptor)))
    (handle : Handle OperationId Claimant Descriptor) : IO (Option (Observation Output)) :=
  OptionT.run do
    let (journal, boundary) ← OptionT.mk (pure worker.managed)
    let launches ← OptionT.mk (pure worker.launches)
    OptionT.lift worker.verify
    guard ((← OptionT.lift (winner handle.key)) = some handle.dispatch)
    guard ((← OptionT.lift (launches.read handle.key handle.dispatch)) = .retiredClaimed)
    let claim ← OptionT.mk (managedPermission journal boundary handle)
    guard claim.quiescence.isSome
    let entries ← OptionT.lift (Std.Mutex.new #[⟨handle, .quiescent, none⟩])
    let attached := { worker with entries }
    let value ← OptionT.mk (attached.observe handle)
    guard (value.reply.any (·.isOk))
    return value

/-- Recover the live worker's unsettled bindings without remembered handles.
The inventory includes bindings whose logical request has already completed. -/
public def inventory (worker : Worker OperationId Claimant Descriptor Output Decision) :
    IO (Array (Handle OperationId Claimant Descriptor × Observation Output)) := do
  worker.verify
  worker.entries.atomically do
    let entries ← get
    (entries.filter (fun row => decide (row.phase ≠ .settled))).mapM fun row =>
      return (row.handle, ← row.observe)

/-- Disable future local launches under the exact handle. A pending local
binding can certify quiescence only when durable retirement finds no prior
claim. A different worker's claim may still account for execution. -/
public def revoke (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) : IO (Option Phase) := worker.entries.atomically do
  worker.verify
  let entries ← get
  let some (index, row) := findExact entries handle | return none
  if let some journal := worker.launches then
    match ← journal.retire handle.key handle.dispatch with
    | .unavailable => return none
    | .claimed =>
      -- Journal retirement alone cannot close a handoff already authorized by the durable claim.
      if worker.managed.isSome then return some row.phase
      if row.phase = .pending then return none
    | .unused => pure ()
  let next := row.phase.advance (.revoke : Event Unit)
  set (entries.setIfInBounds index { row with phase := next })
  return some next

private def recordManagedQuiescence (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor)
    (journal : Recovery.ManagedJournal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output) : OptionT IO Unit := do
  let launches ← OptionT.mk (pure worker.launches)
  let managed ← OptionT.mk (managedPermission journal boundary handle)
  if managed.quiescence.isNone then
    guard ((← OptionT.lift (launches.retire handle.key handle.dispatch)) = .claimed)
    let evidence ← OptionT.mk (boundary.quiesce managed.identity handle)
    guard (evidence.identity = managed.identity)
    guard (← OptionT.lift (journal.recordQuiet handle.key handle.dispatch evidence))

private def confirmManaged (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor)
    (journal : Recovery.ManagedJournal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output)
    (previous : Phase) : IO (Option Phase) := do
  if previous = .settled || previous = .quiescent then return some previous
  if (← (recordManagedQuiescence worker handle journal boundary).run).isNone then
    return some previous
  worker.entries.atomically do
    let entries ← get
    let some (index, row) := findExact entries handle | return none
    if row.phase = .settled then return some .settled
    set (entries.setIfInBounds index { row with phase := .quiescent })
    return some .quiescent

/-- Seek positive whole-attempt evidence. Ordinary workers observe the
boundary only after a local action returns. Managed workers can recover
evidence for the exact immutable occurrence without observing a local reply.
They retain it before reaching the phase that authorizes capacity release. -/
public def confirmQuiescence (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) : IO (Option Phase) := do
  worker.verify
  let some observed ← worker.observeLocal handle | return none
  if let some (journal, boundary) := worker.managed then
    return ← confirmManaged worker handle journal boundary observed.phase
  match observed.phase, observed.reply with
  | .active, some result | .stopping, some result =>
    unless ← worker.attestQuiescence handle result.isOk do return some observed.phase
    worker.entries.atomically do
      let entries ← get
      let some (index, row) := findExact entries handle | return none
      let next := row.phase.advance (.confirmQuiescence : Event Unit)
      set (entries.setIfInBounds index { row with phase := next })
      return some next
  | _, _ => return some observed.phase

/-- Interpret the returned local evidence and propose the policy's decision
through the existing guarded completion operation. Logical completion leaves
physical retirement and settlement unchanged. -/
public def complete (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor)
    (classify : Except IO.Error Output → IO (Option Decision)) : IO (CompletionResult Decision) := do
  let some observed ← worker.observe handle | return .unknown
  let some reply := observed.reply | return .noReply
  let some outcome ← classify reply | return .abstained
  let receipt ← ((worker.execution handle).resolve handle.key handle.dispatch.claimant
    handle.dispatch.assignment outcome).toBaseIO
  return .proposed outcome receipt

/-- Release a quiescent exact handle's hold. The in-process tombstone survives
an uncertain release, so a retry can settle without permitting a new launch. -/
public def settle (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) : IO Settlement := worker.entries.atomically do
  worker.verify
  let entries ← get
  let some (index, row) := findExact entries handle | return .unknown
  match row.phase with
  | .settled => return .settled false
  | .quiescent =>
    -- A concurrent retirement command must not remove the only wake for
    -- a current consumed claim before the terminal sweep can decide it.
    -- A fenced unused permission has no physical command to classify.
    if let some (claimant, _) := worker.terminalFailure then
      unless handle.dispatch.claimant = claimant do return .unknown
      if (← (worker.execution handle).dispatch handle.key) = some handle.dispatch then
        let some launches := worker.launches | return .busy
        unless (← launches.read handle.key handle.dispatch) = .retiredUnused do return .busy
    let released ← worker.release handle
    let next := row.phase.advance (.settle : Event Unit)
    set (entries.setIfInBounds index { row with phase := next })
    return .settled released
  | _ => return .busy

private def finishRetirement (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) : IO Settlement := do
  unless (← worker.bind handle) = .bound do return .unknown
  discard <| worker.confirmQuiescence handle
  worker.settle handle

private def recoverBinding (worker : Worker OperationId Claimant Descriptor Output Decision)
    (journal : Recovery.ManagedJournal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output)
    (binding : Recovery.ManagedBinding OperationId Claimant Descriptor) (joinedFailures : Bool) :
    IO (Handle OperationId Claimant Descriptor × Except IO.Error Settlement) := do
  let handle : Handle OperationId Claimant Descriptor := ⟨binding.key, binding.dispatch⟩
  let result : IO Settlement := do
    let execution := boundary.identity handle
    unless binding.occurrence = execution.occurrence do return .unknown
    if let some (claimant, failure) := worker.terminalFailure then
      unless handle.dispatch.claimant = claimant do return .unknown
      -- Even a retired launch permission can still be the logical winner.
      -- Keep its held row discoverable until the decision is accounted for.
      if (← (worker.execution handle).dispatch handle.key) = some handle.dispatch then
        unless joinedFailures do return .busy
        let some recover := boundary.recoverJoinedFailure | return .busy
        unless (← managedPermission journal boundary handle).isSome do return .unknown
        unless ← recover execution handle do return .busy
        match ← (worker.execution handle).resolve handle.key claimant handle.dispatch.assignment failure with
        | .committed | .alreadyCommitted => pure ()
        | _ => return .unknown
    unless ← journal.retireUnsettled handle.key handle.dispatch execution do
      if worker.terminalFailure.isSome then return .busy
      unless joinedFailures do return .busy
      let some recover := boundary.recoverJoinedFailure | return .busy
      unless ← recover execution handle do return .busy
    worker.finishRetirement handle
  return (handle, ← result.toBaseIO)

/-- Reconcile durable managed claims in this worker's protected boundary scope.
A snapshot reconstructs their exact handles. The authority rechecks eligibility
for retirement before any physical fencing. Current unretired dispatches and
unconfirmed executions keep their holds. This operation never launches work,
and a raced settlement can be observed as an exact repeat. Each row reports its
own uncertain effect so a failure need not block the rest of the snapshot. -/
public def recoverUnsettled (worker : Worker OperationId Claimant Descriptor Output Decision) :
    IO (Array (Handle OperationId Claimant Descriptor × Except IO.Error Settlement)) := do
  let some (journal, boundary) := worker.managed | return #[]
  let bindings ← journal.unsettled boundary.scope
  bindings.mapM fun binding => worker.recoverBinding journal boundary binding false

/-- Revisit one bounded page throughout the worker's lifetime. The journal
authorizes retirement of already retired, resolved or superseded dispatches.
A current unretired dispatch needs a verified joined command failure to become
eligible. With the terminal policy enabled, a current dispatch also requires
guarded resolution before retirement, even when a prior revoke was recorded.
An uncertain decision leaves the hold for retry. Each row can fail independently.
A short page wraps the next sweep to the beginning of the scope. -/
public def reconcileManagedPage (worker : Worker OperationId Claimant Descriptor Output Decision)
    (after : Option Recovery.ManagedCursor) (limit : Nat) :
    IO (Option Recovery.ManagedCursor × Array (Handle OperationId Claimant Descriptor × Except IO.Error Settlement)) := do
  let some (journal, boundary) := worker.managed | return (none, #[])
  let bindings ← journal.unsettled boundary.scope { after, limit := some limit }
  let next := if bindings.size < limit then none else bindings.back?.map (·.cursor)
  let outcomes ← bindings.mapM fun binding => worker.recoverBinding journal boundary binding true
  return (next, outcomes)

/-- Reap managed holds after a positive, passive observation that the launch
ended with a command error. Even a current dispatch may retire once that exact
occurrence is joined. Confirmation still retains durable quiescence before
settlement. This sweep never proposes a logical failure or starts work. -/
public def reapJoinedFailures (worker : Worker OperationId Claimant Descriptor Output Decision) :
    IO (Array (Handle OperationId Claimant Descriptor × Except IO.Error Settlement)) := do
  let some (journal, boundary) := worker.managed | return #[]
  let some recover := boundary.recoverJoinedFailure | return #[]
  let bindings ← journal.unsettled boundary.scope
  let mut reaped := #[]
  for binding in bindings do
    let handle : Handle OperationId Claimant Descriptor := ⟨binding.key, binding.dispatch⟩
    let result : IO (Option Settlement) := OptionT.run do
      let execution := boundary.identity handle
      guard (binding.occurrence = execution.occurrence)
      guard (← OptionT.lift (recover execution handle))
      OptionT.lift (worker.finishRetirement handle)
    match ← result.toBaseIO with
    | .ok none => pure ()
    | .ok (some settlement) => reaped := reaped.push (handle, .ok settlement)
    | .error error => reaped := reaped.push (handle, .error error)
  return reaped

end Worker

end Hydra.Agent.ExecutionAuthority
