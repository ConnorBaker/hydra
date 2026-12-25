module

public import HydraEvaluation.IetsJournal.Reader
public import HydraFoundation.Cli
public import HydraFoundation.Config
public import HydraFoundation.Distinct
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraSqlPostgres.Service
public import HydraWorker.ReservationScope.Core

/-! Configuration types and strict JSON validation for the PostgreSQL
evaluation reconciler, joined retry commands, and managed successors. -/

@[expose] public section

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconciler

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Evaluator RemoteEvaluationWork
open NamedEvaluationConsumer NamedEvaluationConsumer.Postgres
open NamedEvaluationMaterialization.Postgres

structure Route where
  host : String
  port : Nat
  deadlineMs : Option Nat
  reportReconstructionBytes : Option Nat
  deriving FromJson

def Route.resolveEndpoint (validHost : String → Bool) (defaultMaxBytes : Nat)
    (r : Route) : IO (String × UInt16 × Nat × Nat) := do
  let deadline := r.deadlineMs.getD 10000
  unless validHost r.host && 0 < r.port && r.port < UInt16.size && 0 < deadline do
    throw (IO.userError "invalid evaluator route")
  return (r.host, r.port.toUInt16, deadline, r.reportReconstructionBytes.getD defaultMaxBytes)

inductive RetryAction where
  | retry
  | visit
  | cancel

def RetryAction.field : RetryAction → String
  | .retry => "retry"
  | .visit => "visit"
  | .cancel => "cancel"

structure RetryConfig extends Route where
  evaluator : ScheduledConfig.History
  scope : String
  authority : String
  claimant : UInt64
  joinDirectory : System.FilePath
  deriving FromJson

structure RetryInstruction where
  action : String
  ledgerHistory : String
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  descriptor : String
  assignment : Nat
  nextAttempt : UInt64
  nextOperation : UInt64
  nextToken : Array Nat
  unit : String
  reportCount : Nat
  exitCode : Nat
  stderr : String
  deriving FromJson

def readStrictRetry {α : Type} [FromJson α] (file : System.FilePath) (fields : Array String) : IO α := do
  let json ← Hydra.Cli.readStrictJsonObject file fields (fun _ => "unrecognized evaluator retry field")
  IO.ofExcept (fromJson? json)

def RetryInstruction.intent (command : RetryInstruction) (config : RetryConfig) (action : RetryAction) :
    Except String JoinedRetry.Intent := do
  unless command.action == action.field && command.ledgerHistory == config.evaluator.ledgerHistory &&
      command.claimant == config.claimant && 0 < command.request && command.request ≤ DurableQueue.lastEvaluation &&
      command.generation == 0 && command.assignment == 0 && command.nextAttempt > 0 &&
      command.nextToken.size == 32 && command.nextToken.all (· < 256) &&
      (IetsJournal.commandNonce? command.unit).isSome && 0 < command.exitCode && command.exitCode < UInt32.size do
    throw "invalid evaluator retry instruction or deployment pin"
  let original : GrantCall := ⟨⟨command.request, 0⟩, command.operation, ⟨command.claimant, none, command.descriptor⟩⟩
  let prior ← NamedCapacity.interpret original.request.descriptor
  unless prior.authority == config.authority && prior.attempt == ⟨command.request, 0⟩ && prior.requiresAuthority do
    throw "retry instruction does not match the selected protected evaluator"
  return ⟨original, command.assignment, command.nextAttempt, command.nextOperation,
    ⟨command.nextToken.map UInt8.ofNat⟩⟩

def RetryInstruction.matches (command : RetryInstruction) (evidence : Seal) : Bool :=
  match evidence.terminal.outcome, evidence.joined with
  | .commandFailed code diagnostic, some joined =>
    code.toNat == command.exitCode && diagnostic == command.stderr &&
      evidence.terminal.reportCount == command.reportCount && joined.unit == command.unit
  | _, _ => false

structure ReconcilerConfig where
  project : String
  jobset : String
  managedWarmQueue : ScheduledConfig.Config
  trustDirectSuccess : Option Bool
  deriving FromJson

inductive SuccessorDelivery where
  | select
  | repair

inductive PredecessorEvidenceSpec where
  | journalQuiescent
  | host (provider instanceId proof : String)
  | raw (evidence : String)

inductive SuccessorAction where
  | delivery (action : SuccessorDelivery) (token : String)
  | resumeGroup (token : String)
  | installSelection
  | install
  | installRetirement
  | reserve (file : System.FilePath)
  | visit (file : System.FilePath)
  | autoRoute (token : String)
  | settleGroup (token : String)
  | retirePredecessor (token : String) (evidence : PredecessorEvidenceSpec)
  | disposeAbandoned (token : String) (evidence : PredecessorEvidenceSpec)
  | takeoverGroup (token : String) (evidence : PredecessorEvidenceSpec)

structure SuccessorDestination extends Route where
  authority : String
  maxConcurrent : Nat
  deriving FromJson

structure SuccessorEntry where
  trigger : String
  request : UInt64
  generation : UInt64
  frontier : Nat
  nextAttempt : UInt64
  nextOperation : UInt64
  nextToken : Array Nat
  deriving FromJson, ToJson

structure SuccessorRequests where
  action : String
  project : String
  jobset : String
  evaluatorHistory : String
  destinationHistory : String
  originalAuthority : String
  successorAuthority : String
  claimant : UInt64
  operation : UInt64
  entries : Array SuccessorEntry
  deriving FromJson, ToJson

-- Check the complete roster before starting any remote work. The command
-- supplies no address. The protected configuration selects the transport.
def validateSuccessorRequests (cfg : ReconcilerConfig) (destination : SuccessorDestination)
    (action : String) (raw : Json) : Except String (Array Successor.Request) := do
  let requests : SuccessorRequests ← fromJson? raw
  let c := cfg.managedWarmQueue
  let placement := c.evaluationPlacement
  unless toJson requests == raw && requests.action == action &&
      requests.project == cfg.project && requests.jobset == cfg.jobset &&
      requests.evaluatorHistory == c.evaluator.ledgerHistory &&
      requests.destinationHistory == c.destination.ledgerHistory &&
      requests.originalAuthority == c.rule.authority && requests.successorAuthority == destination.authority &&
      requests.claimant == placement.claimant && requests.operation == placement.operation do
    throw "invalid or crossed managed successor configuration"
  let entries := requests.entries
  unless !entries.isEmpty && entries.allDistinctBy (·.trigger) &&
      entries.allDistinctBy (·.request) && entries.allDistinctBy (·.nextToken) do
    throw "empty or duplicate managed successor instruction"
  entries.mapM fun entry => do
    unless !entry.trigger.isEmpty && 0 < entry.request && entry.request ≤ DurableQueue.lastEvaluation &&
        entry.generation == 0 && entry.frontier ≤ 256 &&
        0 < entry.nextAttempt && entry.nextOperation != requests.operation &&
        entry.nextToken.size == 32 && entry.nextToken.all (· < 256) do
      throw "invalid managed successor instruction"
    return ⟨entry.trigger.toUTF8, entry.request, entry.generation, requests.operation, entry.frontier, entry.nextAttempt,
      entry.nextOperation, ⟨entry.nextToken.map UInt8.ofNat⟩⟩

def decodeSuccessorEndpoint (validHost : String → Bool) (defaultMaxBytes : Nat)
    (json : Json) (original : JournalAuthority.Id) :
    IO (SuccessorDestination × JournalAuthority.Id × String × UInt16 × Nat × Nat) := do
  let destination : SuccessorDestination ← IO.ofExcept <| Hydra.Config.decodeObj json fun obj =>
    Hydra.Config.fieldWith obj "managedSuccessor" fun settings =>
      Hydra.Config.onlyFieldsJson settings #["authority", "host", "port", "deadlineMs",
        "reportReconstructionBytes", "maxConcurrent"] (fun _ => "unexpected managed successor route field") *>
      Hydra.Config.Validate.ofExcept (fromJson? settings)
  unless destination.authority != original.val && 0 < destination.maxConcurrent &&
      destination.maxConcurrent ≤ 256 do throw (IO.userError "invalid managed successor configuration")
  let id ← IO.ofExcept (JournalAuthority.parse destination.authority)
  let (host, port, deadline, budget) ← destination.toRoute.resolveEndpoint validHost defaultMaxBytes
  return (destination, id, host, port, deadline, budget)

structure SuccessorPolicy where
  repair : Bool := true
  autoSelect : Bool := false
  autoSettle : Bool := false
  deriving DecidableEq

instance : FromJson SuccessorPolicy where
  fromJson? json := do
    let obj ← json.getObj?
    for (k, _) in obj.toList do
      unless k == "repair" || k == "autoSelect" || k == "autoSettle" do
        throw s!"unexpected managedSuccessorPolicy field: {k}"
    let repair ← match obj.get? "repair" with
      | none => pure true
      | some v => fromJson? v
    let autoSelect ← match obj.get? "autoSelect" with
      | none => pure false
      | some v => fromJson? v
    let autoSettle ← match obj.get? "autoSettle" with
      | none => pure false
      | some v => fromJson? v
    return ⟨repair, autoSelect, autoSettle⟩

def decodeSuccessorPolicy (json : Json) : Except String (Option SuccessorPolicy) := do
  let obj ← json.getObj?
  if obj.contains "managedSuccessorPolling" then
    throw "managedSuccessorPolling has been removed; use managedSuccessorPolicy: { repair, autoSelect, autoSettle }"
  match obj.get? "managedSuccessorPolicy" with
  | none => return none
  | some value => return some (← fromJson? value)

def decodeSuccessorPolling (validHost : String → Bool) (defaultMaxBytes : Nat)
    (json : Json) (original : JournalAuthority.Id) :
    IO (Option (JournalAuthority.Id × Bool × String × UInt16 × Nat × Nat)) := OptionT.run do
  let policy ← OptionT.mk <| IO.ofExcept (decodeSuccessorPolicy json)
  if policy.autoSelect || policy.autoSettle then
    OptionT.lift <| throw (IO.userError "autoSelect and autoSettle require groupedManaged")
  let (_, id, host, port, deadline, budget) ← OptionT.lift <|
    decodeSuccessorEndpoint validHost defaultMaxBytes json original
  return (id, policy.repair, host, port, deadline, budget)

inductive Visit where
  | poll
  | scan
  | exact (token : String)

inductive Command where
  | visit (action : Visit)
  | install
  | recover (token : String)
  | successors (action : SuccessorAction)

def groupedConfig (command : Command) (json : Json) (c : ScheduledConfig.Config) : Except String Bool :=
  Hydra.Config.decodeObj json fun obj =>
    match obj.get? "groupedManaged" with
    | none => .ok false
    | some value =>
      (Hydra.Config.Validate.ofExcept (fromJson? (α := Bool) value)).andThen fun isGrouped =>
        if !isGrouped then .ok false
        else
          let unsupported := (s!"unsupported grouped field: {·}")
          let extraCheck : Hydra.Config.Validate String (Array String) :=
            if obj.contains "managedSuccessorPolling" then
              .fail "managedSuccessorPolling has been removed; use managedSuccessorPolicy: { repair, autoSelect, autoSettle }"
            else match command with
            | .successors _ => .ok #["managedSuccessor"]
            | .install | .visit .scan | .visit .poll =>
              match obj.get? "managedSuccessorPolicy" with
              | none => .ok #[]
              | some v =>
                (Hydra.Config.Validate.ofExcept (fromJson? (α := SuccessorPolicy) v)).andThen fun _ =>
                  .ok #["managedSuccessorPolicy", "managedSuccessor"]
            | _ => .ok #[]
          extraCheck.andThen fun extra =>
            let topFields := Hydra.Config.checkFields obj (extra ++ #["project", "jobset", "host", "port",
              "deadlineMs", "reportReconstructionBytes", "interval", "trustDirectSuccess",
              "managedWarmQueue", "groupedManaged", "scalerElection", "controlledIntake",
              "reserveWhileCold"]) unsupported
            let compatCheck := #["controlledIntake", "reserveWhileCold", "scalerElection"].foldl
              (init := .ok ()) fun acc key =>
                match obj.get? key with
                | none => acc
                | some v =>
                  acc *> (Hydra.Config.Validate.ofExcept (fromJson? (α := Bool) v)).andThen fun b =>
                    if b && key == "controlledIntake" then .fail s!"incompatible grouped field: {key}"
                    else .ok ()
            let queueCheck := Hydra.Config.fieldWith obj "managedWarmQueue" fun queueJson =>
              match queueJson.getObj? with
              | .error err => .fail err
              | .ok queue =>
                let qFields := Hydra.Config.checkFields queue #["evaluator", "destination", "scope",
                  "wireHistory", "evaluationPlacement", "rule", "evaluationGroupBudget"] unsupported
                let histCheck (key : String) :=
                  let extraHist := if key == "evaluator" then #["invocationRange"] else #[]
                  Hydra.Config.fieldWith queue key fun histJson =>
                    match histJson.getObj? with
                    | .error err => .fail err
                    | .ok hist =>
                      Hydra.Config.checkFields hist (extraHist ++ #["registry", "ledger",
                        "evaluationOrigin", "realizationOrigin", "ledgerHistory", "pool",
                        "resourceLimits"]) unsupported *>
                      Hydra.Config.fieldWith hist "registry"
                        (Hydra.Config.onlyFieldsJson · #["service", "serviceFile"] unsupported) *>
                      Hydra.Config.fieldWith hist "ledger"
                        (Hydra.Config.onlyFieldsJson · #["service", "serviceFile"] unsupported)
                let canonCheck :=
                  ((fun r p => 0 < c.rule.placements.size &&
                      toJson c.destination.registry == toJson c.destination.ledger &&
                      r == toJson c.rule && p == toJson c.evaluationPlacement) <$>
                    Hydra.Config.field (α := Json) queue "rule" <*>
                    Hydra.Config.field (α := Json) queue "evaluationPlacement").andThen fun ok =>
                      Hydra.Config.Validate.guard ok
                        "expected a canonical grouped rule and co-located destination"
                qFields *> histCheck "evaluator" *> histCheck "destination" *> canonCheck
            topFields *> compatCheck *> queueCheck *> .ok true

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconciler
