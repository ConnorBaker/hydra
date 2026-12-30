module

public import HydraAdmission.GrantProposalJournal
public import HydraQueue.DurableQueue.Capacity.Descriptor
public import HydraFoundation.Config.Derive
public import HydraQueueNix.DurableQueue.RealizationEligibility.Config
public import HydraQueue.Planning.WorkerLocality.Config
public import HydraPlacementRpc.RemotePlanner
public import HydraCompletionApi.ResourceReservation.Json

/-! Decode the complete queue configuration before using either the scheduler
or an existing named ledger. Opening a reader does not run a planning pass. -/

namespace Hydra.Controller.DurableQueue

open Hydra.GrantProposal (Call)
open Lean (FromJson Json fromJson? toJson)

/-- A trusted request to withdraw one exact first-grant proposal. -/
public structure Withdrawal where
  /-- The request generation, operation identity, and original grant inputs. -/
  call : Call UInt64 UInt64 String

public instance : FromJson Withdrawal where
  fromJson? json := do
    let identityField (field : String) : Except String UInt64 := do
      let encoded ← json.getObjValAs? String field
      let value ← fromJson? (α := UInt64) (toJson encoded)
      unless toString value == encoded do throw s!"expected a canonical decimal string for withdrawal {field}"
      return value
    let request ← identityField "request"; let generation ← identityField "generation"
    let operation ← identityField "operation"; let claimant ← identityField "claimant"
    let descriptor ← json.getObjValAs? String "descriptor"
    unless (← json.getObj?).size == 5 do throw "unexpected fields in first-grant withdrawal"
    return ⟨⟨⟨request, generation⟩, operation, ⟨claimant, none, descriptor⟩⟩⟩

/-- Permission for the named queue whose permanent history and worker activation
were reviewed together. An empty call list resumes without granting new permission. -/
public structure NamedWithdrawals where
  history : String
  scope : String
  calls : Array Withdrawal
  deriving Hydra.Config.SchemaFromJson

/-- The legacy unit policy is not permission for a named queue. The named
form is an object, so an older reader expecting an array cannot ignore its pins. -/
@[expose] public def Capacity.Mode.Withdrawals : Capacity.Mode → Type
  | .unit _ => Array Withdrawal
  | .resources .. => NamedWithdrawals

/-- Decode only the permission format of this accounting mode. -/
public def Capacity.Mode.decodeWithdrawals (mode : Capacity.Mode) (json : Json) : Except String mode.Withdrawals :=
  match mode with
  | .unit _ => fromJson? (α := Array Withdrawal) json
  | .resources .. => do
    if json.getArr?.isOk then
      throw "named capacity requires a queue without unit slots or retirement policy arrays; supply history, scope and calls"
    fromJson? (α := NamedWithdrawals) json

/-- An external placement service speaking Hydra's native scheduler protocol. -/
public abbrev RemotePlanner := Hydra.Scheduler.RemotePlanner

/-- Which missing-input estimate must support a proposed move. -/
public inductive Accounting where
  /-- Sum the observations for the selected offers. -/
  | perOffer
  /-- Additionally require a strict improvement counting shared inputs once per receiving store. -/
  | perStore
  deriving Hydra.Config.JsonEnumCamel

/-- Worker comparison limits and the queue's choice of accounting. -/
public structure WorkerComparison extends Planning.WorkerLocality.Config where
  /-- Existing configurations use the additive comparison. -/
  accounting : Accounting := .perOffer

public instance : FromJson WorkerComparison where
  fromJson? json := do
    let limits ← fromJson? (α := Planning.WorkerLocality.Config) json
    let fields ← json.getObj?
    let accounting ← match fields.get? "accounting" with
      | none => pure Accounting.perOffer
      | some v =>
        match fromJson? (α := Accounting) v with
        | .ok a => pure a
        | .error _ => throw "workerLocality.accounting must be perOffer or perStore"
    unless fields.size == (if fields.contains "accounting" then 3 else 2) do throw "unexpected fields in workerLocality"
    return ⟨limits, accounting⟩

/-- Source and admission authority configuration for one dedicated queue. -/
public structure Config where
  /-- An explicitly configured SQLite executable. The Nix app supplies a default. -/
  sqlite : Option System.FilePath := none
  /-- The shared durable trigger and intent registration file. -/
  registrations : System.FilePath
  /-- The reserved grant and caller journal file shared by all queue replicas. -/
  ledger : System.FilePath
  /-- The retained resource name used by the scoped authority. -/
  pool : String
  /-- Exactly one source of charges, also selecting the form of retirement permission. -/
  mode : Capacity.Mode
  /-- Enable or resume durable retirement under that mode's policy. -/
  withdrawals : Option mode.Withdrawals := none
  /-- Optional system check at proposal and submission for named realizations. -/
  realizationEligibility : Option RealizationEligibility.Policy := none
  /-- UTF-8 encodings of the evaluation registration scopes served here. -/
  evaluationScopes : Array String
  /-- Optional maximum registrations per fresh sweep from one cyclic source. -/
  registrationPageSize : Option Nat := none
  /-- Optional file supplying fresh placement estimates on each planning pass. -/
  forecast : Option System.FilePath := none
  /-- Protected recording forecast manifest with local grant bindings.
  Its reader has the same file access as the queue. -/
  recordingForecast : Option System.FilePath := none
  /-- Protected transfer estimates for one cheaper placement attempt. -/
  localityForecast : Option System.FilePath := none
  /-- Observe missing derivation data on the eligible workers before comparison. -/
  workerLocality : Option WorkerComparison := none
  /-- Optional remote placement service in place of the inline planner. -/
  remotePlanner : Option RemotePlanner := none
  /-- Optional protobuf window size for the remote queue, within the client request limit. -/
  plannerWindowBytes : Option Nat := none
  /-- Delay in milliseconds between observations, defaulting to one second. -/
  interval : Option Nat := none
  /-- Skip at most one delay on a changed registration file timestamp.
  Suitable for fast local metadata reads. Normal polling remains required. -/
  wakeOnRegistrationChange : Bool := false
  /-- Emit structured diagnostics to stdout under this logical authority label. -/
  reportAuthority : Option String := none
  /-- Private directory for the last observed nonempty named proposal. -/
  proposalDirectory : Option System.FilePath := none
  /-- Fail closed when a configured directory has no adapter. -/
  requiresDirectory : Bool := false

/-- The original configured limits, preserving their order for named consumers. -/
public def Config.resourceLimits (config : Config) : Option (Array Hydra.Completion.ResourceReservation.Limit) :=
  match config.mode with
  | .unit _ => none
  | .resources limits .. => some limits

public instance : FromJson Config where
  fromJson? json := do
    let fields ← json.getObj?
    let get (α : Type) [FromJson α] (k : String) : Except String α := json.getObjValAs? α k
    let slots ← get (Option Nat) "slots"
    let resourceLimits ← get (Option (Array Hydra.Completion.ResourceReservation.Limit)) "resourceLimits"
    let mode ← match slots, resourceLimits with
      | some n, none => pure (Capacity.Mode.unit n)
      | none, some limits => pure (Capacity.Mode.named limits)
      | _, _ => throw "configure exactly one of slots and resourceLimits"
    return {
      sqlite := ← get _ "sqlite", registrations := ← get _ "registrations", ledger := ← get _ "ledger"
      pool := ← get _ "pool", mode
      realizationEligibility := ← RealizationEligibility.read json
      evaluationScopes := ← get _ "evaluationScopes", registrationPageSize := ← get _ "registrationPageSize"
      forecast := ← get _ "forecast", recordingForecast := ← get _ "recordingForecast"
      localityForecast := ← get _ "localityForecast"
      workerLocality := ← (fields.get? "workerLocality").mapM fromJson?
      remotePlanner := ← get _ "remotePlanner", plannerWindowBytes := ← get _ "plannerWindowBytes"
      interval := ← get _ "interval"
      wakeOnRegistrationChange := (← get (Option Bool) "wakeOnRegistrationChange").getD false
      withdrawals := ← (fields.get? "withdrawals").mapM mode.decodeWithdrawals
      requiresDirectory := fields.contains "executorDirectory"
      proposalDirectory := ← get _ "proposalDirectory", reportAuthority := ← get _ "reportAuthority" }

end Hydra.Controller.DurableQueue
