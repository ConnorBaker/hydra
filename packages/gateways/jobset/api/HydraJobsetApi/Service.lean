module

public import HydraJobsetApi.Service.Types
public import HydraJobsetApi.Store.Realization.Activity
public import Lean.Data.Json

/-! JSON codecs for the jobset service and retained submissions. -/

namespace Hydra.Jobset

open Lean

public section

deriving instance FromJson, ToJson for Selection

instance : ToJson Status := ⟨fun status => toJson (match status with
  | .pending => "pending"
  | .running => "running"
  | .succeeded => "succeeded"
  | .failed => "failed"
  | .unconfirmed => "unconfirmed"
  | .cancelled => "cancelled")⟩

deriving instance ToJson for EvaluationStatus

deriving instance ToJson for Publication

instance : ToJson Timing := ⟨fun sample =>
  let (start, stop, elapsed) := match sample with
    | .started start => (start, none, none)
    | .finished start stop elapsed => (start, some stop, elapsed)
  Json.mkObj [("startedAtMs", toJson start), ("finishedAtMs", toJson stop),
    ("elapsedMs", toJson elapsed)]⟩

deriving instance ToJson for InputKey
deriving instance ToJson for InputDerivation
deriving instance ToJson for DeclaredInputs

-- Keep the existing jobset and run payloads independent of input retention.
instance : ToJson Build := ⟨fun b => Json.mkObj [
  ("selection", toJson b.selection), ("status", toJson b.status),
  ("derivationPath", toJson b.derivationPath), ("outputPath", toJson b.outputPath),
  ("message", toJson b.message), ("worker", toJson b.worker),
  ("publication", toJson b.publication), ("reportedPath", toJson b.reportedPath),
  ("activities", toJson b.activities), ("timing", toJson b.timing)]⟩

deriving instance ToJson for Run

deriving instance ToJson for BuildSummary

deriving instance ToJson for RunSummary

instance : ToJson Summary := ⟨fun row => Json.mkObj [
  ("project", toJson row.project), ("name", toJson row.name), ("enabled", toJson row.enabled),
  ("runId", toJson row.runId), ("epoch", toJson row.epoch), ("activity", toJson row.activity)]⟩

deriving instance ToJson for BuildSteps

deriving instance ToJson for StepSummary

deriving instance ToJson for Detail

deriving instance ToJson for RunHandle

deriving instance ToJson for HistoryCursor

deriving instance ToJson for HistoryPage

deriving instance ToJson for JobBuild

deriving instance ToJson for JobObservation

deriving instance ToJson for JobRun

deriving instance ToJson for JobPage

deriving instance ToJson for History

/-- Preserve the original response shape for runs without a restart parent. -/
instance : ToJson RunDetail := ⟨fun d => Json.mkObj ([
  ("project", toJson d.project), ("name", toJson d.name), ("epoch", toJson d.epoch),
  ("selections", toJson d.selections), ("run", toJson d.run)] ++
  d.parent.toList.map fun parent => ("parent", toJson parent))⟩

deriving instance FromJson, ToJson for LogStep

deriving instance ToJson for LogKey

deriving instance ToJson for BuildLog

deriving instance ToJson for LogAttempt

instance : ToJson LogScope := ⟨fun
  | .derivation => .str "derivation"
  | .attempt id => Json.mkObj [("attempt", toJson id)]⟩

deriving instance ToJson for LogObservation

instance : ToJson OperationMode := ⟨fun mode => toJson (match mode with
  | .local => "local"
  | .remote => "remote"
  | .headless => "headless"
  | .scheduled => "scheduled")⟩

instance : ToJson MachineRole := ⟨fun role => toJson (match role with
  | .evaluation => "evaluation"
  | .realization => "realization")⟩

deriving instance ToJson for Machine

deriving instance ToJson for EvaluationPath

deriving instance ToJson for RealizationPath

deriving instance ToJson for Placement

deriving instance ToJson for Topology

instance : ToJson PoolResource := ⟨fun r => Json.mkObj [
  ("name", toJson r.name), ("capacity", toJson r.capacity),
  ("charged", toJson r.charged), ("free", toJson r.free)]⟩

deriving instance ToJson for RouteResponse
deriving instance ToJson for RouteObservation
deriving instance ToJson for RouteHold
deriving instance ToJson for LoadDomain

instance : ToJson LoadMemory := ⟨fun gauge => match gauge with
  | .charged n => Json.mkObj [("basis", toJson "charged"), ("bytes", toJson (toString n))]
  | .physicalFootprint n => Json.mkObj [("basis", toJson "physicalFootprint"), ("bytes", toJson (toString n))]⟩

instance : ToJson LoadSample := ⟨fun sample => match sample with
  | .unavailable => Json.mkObj [("status", toJson "unavailable")]
  | .rejected => Json.mkObj [("status", toJson "rejected")]
  | .stale last => Json.mkObj [("status", toJson "stale"), ("lastAtMs", toJson (toString last))]
  | .recent last elapsed cpu rate memory => Json.mkObj [
      ("status", toJson "recent"), ("lastAtMs", toJson (toString last)),
      ("elapsedUsec", toJson (toString elapsed)), ("cpuUsec", toJson (toString cpu)),
      ("cpuMilli", toJson (toString rate)), ("memory", toJson memory)]⟩

instance : ToJson RouteLoad := ⟨fun row => Json.mkObj [
  ("claimant", toJson row.claimant), ("population", toJson row.population),
  ("domain", toJson row.domain), ("cutMs", toJson (row.cutMs.map toString)),
  ("sample", toJson row.sample)]⟩

deriving instance ToJson for Operations

deriving instance ToJson for CatalogSource

deriving instance ToJson for WorkStatus

deriving instance ToJson for WorkKey

instance : ToJson GrantObservation := ⟨fun g => Json.mkObj [
  ("operation", toJson (toString g.operation)), ("claimant", toJson (toString g.claimant)),
  ("assignment", toJson (toString g.assignment)), ("held", toJson g.held)]⟩

deriving instance ToJson for ProposalObservation

-- Preserve the original wire shape when disclosure is absent.
instance : ToJson Work := ⟨fun w => Json.mkObj ([
  ("status", toJson w.status), ("assigned", toJson w.assigned), ("request", toJson w.request)] ++
  (w.grant.toList.map fun g => ("grant", toJson g)) ++
  w.proposal.toList.map fun p => ("proposal", toJson p))⟩

deriving instance ToJson for CatalogBuild

deriving instance ToJson for CatalogRun

deriving instance ToJson for CatalogCursor

deriving instance ToJson for Catalog

deriving instance FromJson, ToJson for Restart

/-- Preserve the original wire shape when a durable trigger receipt carries no epoch. -/
instance : ToJson TriggerResult := ⟨fun
  | .unknown => Json.mkObj [("status", toJson "unknown")]
  | .disabled => Json.mkObj [("status", toJson "disabled")]
  | .identityRequired => Json.mkObj [("status", toJson "identityRequired")]
  | .triggerConflict => Json.mkObj [("status", toJson "triggerConflict")]
  | .exhausted => Json.mkObj [("status", toJson "exhausted")]
  | .accepted runId reused =>
    Json.mkObj [("accepted", toJson true), ("runId", toJson runId), ("reused", toJson reused)]
  | .registered runId replayed epoch =>
    Json.mkObj ([("accepted", toJson true), ("runId", toJson runId),
      ("durable", toJson true), ("replayed", toJson replayed)] ++
      epoch.toList.map fun e => ("epoch", toJson e))⟩

-- ============================================================================
-- Parity JSON codecs (additive; existing wire payloads above are untouched)
-- ============================================================================

deriving instance FromJson, ToJson for ProjectInfo
deriving instance FromJson, ToJson for ProjectUpsert
deriving instance FromJson, ToJson for JobsetInput
deriving instance FromJson, ToJson for JobsetConfig
deriving instance FromJson, ToJson for JobsetCloneRequest

deriving instance ToJson for PendingReason
deriving instance ToJson for RunDiagnostics
deriving instance ToJson for SelectionDiffKind
deriving instance ToJson for SelectionDiff
deriving instance ToJson for InputDiff
deriving instance ToJson for RunComparison
deriving instance ToJson for EvaluatedJobRow
deriving instance ToJson for AggregateConstituents
deriving instance ToJson for JobSeriesPoint
deriving instance ToJson for JobAnalytics
deriving instance ToJson for StepProgress
deriving instance ToJson for StepDelta
deriving instance ToJson for StepComparison
deriving instance ToJson for GlobalQueueEntry
deriving instance ToJson for WorkerHealth
deriving instance ToJson for GlobalQueueStatus
deriving instance ToJson for DependencyKind
deriving instance ToJson for DependencyEdge
deriving instance ToJson for DependencyGraph
deriving instance ToJson for BuildReproduction

instance : ToJson BuildControlAction := ⟨fun
  | .cancel => Json.mkObj [("action", toJson "cancel")]
  | .restart => Json.mkObj [("action", toJson "restart")]
  | .reprioritize p => Json.mkObj [("action", toJson "reprioritize"), ("priority", toJson p)]⟩

instance : FromJson BuildControlAction := ⟨fun json => do
  let action ← json.getObjValAs? String "action"
  match action with
  | "cancel" => return .cancel
  | "restart" => return .restart
  | "reprioritize" => return .reprioritize (← json.getObjValAs? Int "priority")
  | other => throw s!"unknown build control action: {other}"⟩
deriving instance ToJson for BuildProduct
deriving instance ToJson for ChannelEntry
deriving instance ToJson for NixCacheInfo
deriving instance ToJson for NarInfoObservation
deriving instance FromJson, ToJson for AdminAccount
deriving instance ToJson for AdminStatus

instance : ToJson SubscriberState := ⟨fun
  | .active => toJson "active"
  | .withdrawn => toJson "withdrawn"⟩

instance : FromJson SubscriberState := ⟨fun json => do
  match ← json.getStr? with
  | "active" => return .active
  | "withdrawn" => return .withdrawn
  | other => throw s!"unknown subscriber state: {other}"⟩

deriving instance FromJson, ToJson for SubscriberEntry
deriving instance FromJson, ToJson for BuildSubscribers
deriving instance ToJson for ParityResponse
deriving instance ToJson for ParityControlResult

end

end Hydra.Jobset
