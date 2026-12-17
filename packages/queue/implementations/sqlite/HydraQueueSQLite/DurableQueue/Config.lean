module

public import HydraAdmission.GrantProposalJournal
public import HydraQueueNix.DurableQueue.RealizationEligibility.Config
public import HydraQueue.Planning.WorkerLocality.Config
public import HydraPlacementRpcConfig.RemotePlanner
public import HydraCompletionApi.ResourceReservation.Json

/-! Decode the complete queue configuration before using either the scheduler
or an existing named ledger. Opening a reader does not run a planning pass. -/

namespace Hydra.Controller.DurableQueue

open Hydra.GrantProposal (Call)
open Lean (FromJson fromJson? toJson)

/-- A trusted request to withdraw one exact first-grant proposal. -/
public structure Withdrawal where
  /-- The request generation, operation identity, and original grant inputs. -/
  call : Call UInt64 UInt64 String

public instance : FromJson Withdrawal where
  fromJson? json := do
    let identityField (field : String) : Except String UInt64 := do
      let encoded ← json.getObjValAs? String field
      let value ← fromJson? (α := UInt64) (toJson encoded)
      unless toString value == encoded do
        throw s!"expected a canonical decimal string for withdrawal {field}"
      return value
    let request ← identityField "request"
    let generation ← identityField "generation"
    let operation ← identityField "operation"
    let claimant ← identityField "claimant"
    let descriptor ← json.getObjValAs? String "descriptor"
    unless (← json.getObj?).size == 5 do
      throw "unexpected fields in first-grant withdrawal"
    return ⟨⟨⟨request, generation⟩, operation, ⟨claimant, none, descriptor⟩⟩⟩

/-- An external placement service speaking Hydra's native scheduler protocol. -/
public abbrev RemotePlanner := Hydra.Scheduler.RemotePlanner

/-- Which missing-input estimate must support a proposed move. -/
public inductive Accounting where
  /-- Sum the observations for the selected offers. -/
  | perOffer
  /-- Additionally require a strict improvement counting shared inputs once per receiving store. -/
  | perStore

/-- Worker comparison limits and the queue's choice of accounting. -/
public structure WorkerComparison extends Planning.WorkerLocality.Config where
  /-- Existing configurations use the additive comparison. -/
  accounting : Accounting := .perOffer

public instance : FromJson WorkerComparison where
  fromJson? json := do
    let limits ← fromJson? (α := Planning.WorkerLocality.Config) json
    let fields ← json.getObj?
    let accounting ← match fields.get? "accounting" with
      | none | some (.str "perOffer") => pure Accounting.perOffer
      | some (.str "perStore") => pure Accounting.perStore
      | _ => throw "workerLocality.accounting must be perOffer or perStore"
    unless fields.size == (if fields.contains "accounting" then 3 else 2) do
      throw "unexpected fields in workerLocality"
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
  /-- The immutable unit pool limit, when named resource limits are absent. -/
  slots : Nat := 0
  /-- Immutable named capacity bounds, in place of `slots`. -/
  resourceLimits : Option (Array Hydra.Completion.ResourceReservation.Limit) := none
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
  /-- Enable or resume durable retirement, with permission for these exact calls. -/
  withdrawals : Option (Array Withdrawal) := none
  /-- Emit structured diagnostics to stdout under this logical authority label. -/
  reportAuthority : Option String := none
  /-- Private directory for the last observed nonempty named proposal. -/
  proposalDirectory : Option System.FilePath := none
  /-- Fail closed when a configured directory has no adapter. -/
  requiresDirectory : Bool := false

public instance : FromJson Config where
  fromJson? json := do
    let fields ← json.getObj?
    let slots ← json.getObjValAs? (Option Nat) "slots"
    let resourceLimits ← json.getObjValAs?
      (Option (Array Hydra.Completion.ResourceReservation.Limit)) "resourceLimits"
    unless slots.isSome != resourceLimits.isSome do
      throw "configure exactly one of slots and resourceLimits"
    return {
      sqlite := ← json.getObjValAs? (Option System.FilePath) "sqlite"
      registrations := ← json.getObjValAs? System.FilePath "registrations"
      ledger := ← json.getObjValAs? System.FilePath "ledger"
      pool := ← json.getObjValAs? String "pool"
      slots := slots.getD 0
      resourceLimits
      realizationEligibility := ← RealizationEligibility.read json
      evaluationScopes := ← json.getObjValAs? (Array String) "evaluationScopes"
      registrationPageSize := ← json.getObjValAs? (Option Nat) "registrationPageSize"
      forecast := ← json.getObjValAs? (Option System.FilePath) "forecast"
      recordingForecast := ← json.getObjValAs? (Option System.FilePath) "recordingForecast"
      localityForecast := ← json.getObjValAs? (Option System.FilePath) "localityForecast"
      workerLocality := ← (fields.get? "workerLocality").mapM fromJson?
      remotePlanner := ← json.getObjValAs? (Option RemotePlanner) "remotePlanner"
      plannerWindowBytes := ← json.getObjValAs? (Option Nat) "plannerWindowBytes"
      interval := ← json.getObjValAs? (Option Nat) "interval"
      wakeOnRegistrationChange := (← json.getObjValAs? (Option Bool) "wakeOnRegistrationChange").getD false
      withdrawals := ← (fields.get? "withdrawals").mapM fromJson?
      requiresDirectory := fields.contains "executorDirectory"
      proposalDirectory := ← json.getObjValAs? (Option System.FilePath) "proposalDirectory"
      reportAuthority := ← json.getObjValAs? (Option String) "reportAuthority" }

end Hydra.Controller.DurableQueue
