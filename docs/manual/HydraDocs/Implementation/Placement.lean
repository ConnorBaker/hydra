import HydraPlacementRpcLaws.Grpc.Upload.Delivery
import HydraPlacementRpcLaws.Grpc.Upload.Response
import HydraPlacementRpcLaws.Grpc.Upload.Lifetime
import Grpc.Health
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.Grpc.Footprint
import HydraWorkerRpc.Grpc.Footprint.Group
import HydraWorkerRpcLaws.Grpc.Footprint
import HydraPlacementHighsLaws.Highs
import HydraNixExecution.LaunchScope.Footprint
import HydraNixExecution.LaunchScope.Preparation
import HydraNixExecution.NixExecutionBoundary.SystemdUnit
import HydraNixExecution.RealizationTelemetry
import HydraQueueSQLite.DurableQueue
import HydraDirectoryApi.ExecutorDirectory
import HydraDirectoryLaws.ExecutorDirectory
import HydraDirectoryScheduler.ExecutorDirectory.Admission
import HydraDirectoryScheduler.ExecutorDirectory.Command
import HydraElasticityKubernetesLaws.Directory.ExecutorDirectory.Drain
import HydraDirectoryMemoryLaws.ExecutorDirectory.Memory
import HydraDirectoryPostgresLaws.ExecutorDirectory.Registration
import HydraElasticityKubernetes.Directory.ExecutorDirectory
import HydraElasticityKubernetesLaws.Directory.ExecutorDirectory
import HydraElasticityKubernetesLaws.Directory.ExecutorDirectory.Kubernetes.Admission
import HydraDirectorySchedulerLaws.ExecutorDirectory.Kubernetes.Command
import HydraDirectoryScheduler.ExecutorDirectory.Kubernetes.Command
import HydraDirectoryMemory.ExecutorDirectory.Memory
import HydraQueue.Directory.ExecutorDirectory
import HydraDirectoryApi.ExecutorDirectory.Observation
import HydraDirectoryPostgres.ExecutorDirectory
import HydraDirect.JobsetDispatch
import HydraAdmission.LiveAdmission
import HydraPlanning.Planning
import HydraPlanning.Planning.Baseline
import HydraPlanningFiles.Planning.Baseline.File
import HydraPlanningFiles.Planning.LocalityFile
import HydraPlanning.Planning.Measured
import HydraPlanning.PhaseTelemetry.Advice
import HydraSystemLaws.Placement.Planning.Measured.Trace
import HydraSystemLaws.Placement.Planning.RecordingFile.RetainedCpu
import HydraSystemLaws.Placement.Planning.RecordingFile.SettledCpu
import HydraSystemLaws.Placement.Planning.RecordingFile.Trace
import HydraPlanningFiles.Planning.RecordingFile
import HydraPlanning.Planning.Scope
import HydraQueueNix.Planning.WorkerLocality
import HydraSystemLaws.Queue.Planning.WorkerLocality.Alignment
import HydraSystemLaws.Queue.Planning.WorkerLocality.Manifest
import HydraQueueNix.Planning.WorkerLocality.Grouped
import HydraQueueNixLaws.Planning.WorkerLocality.Grouped.Cost
import HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
import HydraQueueNixLaws.Planning.WorkerLocality.Roster
import HydraQueueNixLaws.Planning.WorkerLocality.Roster.Selection
import HydraQueueNixLaws.Planning.WorkerLocality.Roster.Price
import HydraQueueNixLaws.Planning.WorkerLocality.Roster.Window
import HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import HydraStore.DerivationFootprint
import HydraQueueNixLaws.Planning.WorkerLocality.Grouped.Groups
import HydraQueueNixLaws.Planning.WorkerLocality.Grouped.Trace
import HydraQueueRpc.Planning.WorkerLocality
import HydraSystemLaws.Queue.Planning.WorkerLocality.Grpc.Exchange
import HydraSystemLaws.Queue.Planning.WorkerLocality.Grpc.Group
import HydraStoreNixLaws.DerivationFootprint
import HydraQueueNixLaws.Planning.WorkerLocality.Trace
import HydraElasticityScheduler.WarmPool.Config
import HydraEvaluationLinux.ManagedIets
import HydraEvaluation.ManagedIets.Descriptor
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationLinux.ManagedIets.Telemetry
import HydraEvaluationLinuxLaws.ManagedIets.Telemetry
import HydraEvaluationLaws.PhaseTelemetry
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Telemetry.Usage
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Telemetry.Report
import HydraEvaluation.PhaseTelemetry
import HydraEvaluationNixCache.Profiles
import HydraEvaluation.Usage.Execution
import HydraEvaluationSQLite.InputQuote
import HydraEvaluationSQLiteLaws.InputQuote
import HydraFoundationProof.Hex
import HydraPlacementLaws.Protocol.Placement.Advice
import HydraPlacementSession.Protocol.Placement.Service
import HydraPlacementSession.Protocol.PlacementUpload
import HydraPlacement.CommonDimensions
import HydraPlacementRpc.Envelope
import HydraPlanning.ForecastGuard
import HydraPlacementRpc.Grpc
import HydraPlacementRpcLaws.Grpc.Channel
import HydraPlacementRpcLaws.Grpc.Routes
import HydraPlacementRpcLaws.Grpc.Status
import HydraPlacementRpcLaws.Grpc.Unary
import HydraPlacementRpc.Grpc.Upload
import HydraPlacementRpcLaws.Grpc.Upload.Allocation
import HydraPlacementRpcLaws.Grpc.Upload.Correspondence
import HydraPlacementRpc.Grpc.Upload.Delivery
import HydraPlacementRpcLaws.Grpc.Upload.Edits
import HydraPlacementRpcLaws.Grpc.Upload.Finish
import HydraPlacementRpcLaws.Grpc.Upload.FinishReceipt
import HydraPlacementRpcLaws.Grpc.Upload.Global
import HydraPlacementRpcLaws.Grpc.Upload.History
import HydraPlacementRpcLaws.Grpc.Upload.Input
import HydraPlacementRpc.Grpc.Upload.Lifetime
import HydraPlacementRpcLaws.Grpc.Upload.Ordered
import HydraPlacementRpcLaws.Grpc.Upload.Provenance
import HydraPlacementRpc.Grpc.Upload.Read
import HydraPlacementRpcLaws.Grpc.Upload.Read
import HydraPlacementRpcLaws.Grpc.Upload.ReceiptSize
import HydraPlacementRpcLaws.Grpc.Upload.Receipts
import HydraPlacementRpc.Grpc.Upload.Response
import HydraPlacementRpc.Grpc.Upload.Server
import HydraPlacementRpcLaws.Grpc.Upload.Session
import HydraPlacementRpc.Grpc.Upload.Table
import HydraPlacementRpcLaws.Grpc.Upload.Trace
import HydraPlacementRpcLaws.Grpc.Upload.FinishFields
import HydraPlacementRpcLaws.Grpc.Upload.Reconnect
import HydraPlacementRpcLaws.Grpc.Upload.Association
import HydraPlacementRpcLaws.Grpc.Upload.Cleanup
import HydraPlacementRpcLaws.Grpc.Upload.Release
import HydraPlacementRpc.Grpc.Upload.Transaction
import HydraPlanning.HeldLoad
import HydraSystemLaws.Placement.HeldLoad
import HydraPlanningLaws.Forecast.PhaseCollection
import HydraPlanningLaws.Forecast.PhaseCollection.Recording
import HydraSystemLaws.RealizationTelemetry
import HydraPlacementHighs.Highs
import HydraPlanning.Locality
import HydraPlanningLaws.Forecast.Locality.Coverage
import HydraPlanning.Locality.Grouped
import HydraPlanningLaws.Forecast.Locality.Grouped.Cost
import HydraPlanningLaws.Forecast.Locality.Grouped.Coverage
import HydraPlanning.PhaseAdvice
import HydraPlanningFiles.PhaseTelemetry
import HydraPlacementLaws.Placement.Refinement
import HydraPlacementLaws.PlacementComposition
import HydraPlanningFiles.RecordingForecast
import HydraPlanning.RecordingForecast.Coverage
import HydraSystemLaws.Placement.RecordingForecast.Duration
import HydraSystemLaws.Placement.RecordingForecast.Lag
import HydraSystemLaws.Placement.RecordingForecast.Rate
import HydraSystemLaws.Placement.RecordingForecast.Cpu
import HydraSystemLaws.Placement.RecordingForecast.RetainedCpu
import HydraSystemLaws.Placement.RecordingForecast.Selection
import HydraPlacement.Snapshot
import HydraSystemLaws.Placement.Pause
import HydraMetering.PhaseAccounting
import HydraMetering.PhaseAlignment
import HydraMetering.PhaseProfile
import HydraMeteringLaws.PhaseProjection
import HydraMetering.PhaseRecording
import HydraMeteringDarwin.ProcessTelemetry
import HydraMeteringLinux.SystemdTelemetry
import HydraPlacementLaws.Planning.Binding
import VersoBlueprint
import VersoManual
import HydraEvaluationNixCacheLaws.Profiles
import HydraMeteringLaws.PhaseAccounting
import HydraMeteringDarwinLaws.ProcessTelemetry
import HydraMeteringLinuxLaws.SystemdTelemetry
import HydraNixExecutionLaws.RealizationTelemetry
import HydraAdmissionLaws.LiveAdmission
import HydraQueueLaws.Directory.ExecutorDirectory

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Placement advice" =>
%%%
tag := "placement-implementations"
%%%

A planner selects offers from one {ref "placement-snapshots"}[snapshot]. Validation establishes feasibility for its stated limits and charges. The {ref "check-planner"}[planner checks] exercise this boundary.

:::table +header
* * Operation
  * Implementation
  * Limit
* * Validate a plan
  * {bpref "snapshot-placement-validation"}[Snapshot validator]
  * Supplied inventory
* * Choose offers
  * {bpref "highs-snapshot-advice"}[HiGHS] or {bpref "finite-placement-validation"}[first fit]
  * Advisory only
* * Exchange a plan
  * {ref "planner-rpc-adapters"}[Unary `Plan`] on both servers
  * One bounded snapshot per call
* * Project demand
  * {ref "forecast-adapters"}[Worker measurements]
  * Comparable measurements
* * Compare inputs
  * {ref "store-comparison-adapters"}[Store probes]
  * Estimated NAR bytes
:::

The {bpref "remote-queue-placement"}[remote queue client] sends bounded windows through `Plan`. Only the reference server offers positional uploads, enabled by `--upload-bytes`. The placement API supplies snapshots and plans. The `placement-rpc-config` package owns the adapter’s endpoint configuration and byte limits.

# Build placement and worker supervision
%%%
tag := "build-placement-and-supervision"
%%%

:::group "placement-implementation"
Placement advice and validation
:::

The {ref "queue-admission-adapters"}[queue] reserves capacity. A grant may precede {ref "pool-scaling-adapters"}[activation]. The {bpref "named-instance-claim"}[worker] still needs launch permission.

:::theorem "greedy-placement-order" (parent := "placement-implementation") (uses := "finite-placement-validation") (lean := "Hydra.Scheduler.Placement.reordered_plans_admit_different_work")
On two one-slot workers, a flexible job can take a restricted job’s only slot. Scheduling the restricted job first fits both.
:::

:::theorem "executable-placement-grant" (parent := "placement-implementation") (uses := "finite-placement-validation, validated-placement-grant") (lean := "Hydra.PlacementAuthority.fresh_grant_of_validated_choice")
A singleton validated against current authority state supplies the placement premise for that exact fresh grant. Successful comparison installs the assignment. The {bpref "sql-unit-reserved-grants"}[SQL unit pool] rechecks holds and charges one slot transactionally.
:::

## Snapshot planning service

The indexed implementation uses the {bpref "snapshot-placement-validation"}[reference validator] as its specification.

:::theorem "snapshot-validation-equivalence" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Snapshot.validateFast, Hydra.Scheduler.Snapshot.validate_eq_fast")
For every input, indexed validation equals reservation replay, including errors for malformed snapshots, wrong identifiers and invalid selections. Lean uses this equality as a compiler simplification.

After snapshot and identifier checks, hash sets enforce distinct requests and exact offers. Nonnegative charges make the final resource bounds sufficient for every prefix.
:::

:::theorem "snapshot-planner-equivalence" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Snapshot.planFast, Hydra.Scheduler.Snapshot.plan_eq_fast")
The indexed planner tracks selected IDs and cumulative loads from the initial holds. Lean’s compiler simplification preserves the entire reference result, including first fit, skips, order and errors.
:::

Both equalities preserve the {bpref "greedy-placement-order"}[order dependence]. Neither establishes runtime bounds or inventory freshness.

:::theorem "snapshot-restricted-placements" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Snapshot.validate_of_restriction")
An accepted plan for a request subset validates on the full well-formed snapshot after restoring its identifier. Each included request keeps all offers. Limits and holds stay fixed. Consecutive windows may need fresh capacity observations.
:::

## When may advice change a plan?

:::theorem "phase-advice-preserves-hard-plan" (parent := "placement-implementation") (uses := "snapshot-placement-validation, aligned-memory-samples") (lean := "Hydra.Scheduler.PhaseAdvice.Comparison, Hydra.Scheduler.PhaseAdvice.prepare, Hydra.Scheduler.PhaseAdvice.finish, Hydra.Scheduler.PhaseAdvice.finish_refines, Hydra.Scheduler.PhaseAdvice.prepare_finish_refines, Hydra.Scheduler.PhaseAdvice.plan, Hydra.Scheduler.PhaseAdvice.plan_refines")
Given successful preparation of a snapshot, first plan and forecast, every comparison outcome preserves the ordered request IDs and original feasibility. Machines and offers may change. The built-in planner satisfies the same guarantee when both calls succeed.

The bound covers declared limits, holds and charges. Actual usage, forecast accuracy and current grant availability require independent evidence.
:::

:::theorem "phase-advice-fallback" (parent := "placement-implementation") (uses := "phase-advice-preserves-hard-plan") (lean := "Hydra.Scheduler.PhaseAdvice.finish_none, Hydra.Scheduler.PhaseAdvice.finish_unavailable, Hydra.Scheduler.PhaseAdvice.finish_rejected")
Preparation retains the first plan on a missing reply, ignores unsolicited replies without a comparison snapshot and rejects invalid comparison plans before restoring charges.
:::

:::theorem "phase-advice-effect" (parent := "placement-implementation") (uses := "phase-advice-fallback") (lean := "Hydra.Scheduler.PhaseAdvice.Effect, Hydra.Scheduler.PhaseAdvice.finishObserved, Hydra.Scheduler.PhaseAdvice.finishObserved_changed_iff, Hydra.Scheduler.PhaseAdvice.Advice, Hydra.Scheduler.PhaseAdvice.Advice.result, Hydra.Scheduler.PhaseAdvice.Advice.result_refines, Hydra.Scheduler.PhaseAdvice.Advice.changed_iff, Hydra.Scheduler.PhaseAdvice.Advice.omitted_iff, Hydra.Scheduler.PhaseAdvice.checkProposal_eq, Hydra.Scheduler.PhaseAdvice.Advice.direct_result")
Advice depends on the snapshot and first plan. Hard validation of the first implies hard validation and ordered request preservation for the result. Only an empty selection or disabled comparison omits the effect, and both do.

`changed` means the proposed plan differs on the original hard offers after any charge restoration. A policy can propose directly without building a forecast projection. Direct proposals and restored forecast proposals must both validate on the original snapshot with the same ordered requests. An accepted comparison returning the original offers yields `preserved`.

Both fallback results keep the first plan. `unavailable` covers missing forecasts, unusable projections and absent plans. `declined` covers failed validation, restoration or request order. Neither advice path authorizes a grant.
:::

In `lean-tests/compute/PhaseAdvice.lean`, reversing request order passes projected validation but yields `declined`. Even zero forecasts permit a different offer on the same machine. A change identifies neither its cause nor a speedup.

## Choosing and checking a planner

The {ref "local-planner-deployment"}[launcher] supports reference and HiGHS planners.

:::definition "direct-gateway-placement" (parent := "placement-implementation") (uses := "grpc-snapshot-planner, snapshot-placement-validation, snapshot-planner-equivalence, snapshot-validation-equivalence") (lean := "Hydra.Controller.JobsetDispatch.Planner, Hydra.Controller.JobsetDispatch.Pool.open, Hydra.Controller.JobsetDispatch.Pool.openWith, Hydra.Controller.JobsetDispatch.Pool.run, Hydra.Scheduler.Grpc.configuredPlanner")
With a configured pool for process-local jobsets, the dispatcher trusts the roster to identify workers that support the observed derivation system. It supplies their slot limits and current pool charges. Both gateways default to the indexed finite planner. The full gateway can instead request advice over gRPC.

The dispatcher plans outside the pool lock, checks the reply with the indexed validator, then rechecks and charges the selected worker under lock. Contention can require replanning. A planner failure, invalid reply or empty selection prevents a worker call. Durable admission requires a route fixed before grant and recoverable from it.
:::

:::theorem "maximum-cardinality-advice" (parent := "placement-implementation") (uses := "phase-advice-effect, snapshot-placement-service") (lean := "Hydra.Protocol.Placement.Service.maximumCardinality, Hydra.Protocol.Placement.Service.exists_maximumCardinality_iff, Hydra.Protocol.Placement.Service.maximumCardinality_advice_iff, Hydra.Protocol.Placement.Service.excludes_maximumCardinality")
A maximum-count exchange exists exactly when the snapshot accepts an empty selection. A valid plan uses only offered request IDs and uses each at most once. This bounds the count by the number of requests, so the attainable counts have a greatest element whenever zero is attainable. The service relation allows every feasible plan at that count, including ties. This gives no deadline or guarantee that a solver finds the maximum.

For any checked incumbent and any phase advice, the restored plan admits such an exchange iff the incumbent does. The ordered work stays fixed, including on partial or missing forecasts. A larger feasible plan rules out this exchange before and after comparison. This result identifies no particular producer.
:::

:::definition "highs-snapshot-advice" (parent := "placement-implementation") (uses := "grpc-snapshot-planner, snapshot-placement-validation, maximum-cardinality-advice") (lean := "Hydra.Scheduler.Highs.solve, Hydra.Scheduler.Highs.Outcome, Hydra.Scheduler.Highs.interpretSolution")
The HiGHS model maximizes placed requests with one binary variable per offer, at most one per request, subject to remaining capacity. Each active resource row requires residual capacity and coefficient sum at most `2^53 - 1`.

The adapter checks one binary value per offer, restores original offers and validates natural-number charges. A solver time limit can leave a checked incumbent, including an empty one. Without an incumbent the service returns an error.

The diagnostic records `termination` separately from `optimalityVerified: false`. The shared RPC returns only the checked plan. Admission rechecks current capacity and eligibility.
:::

:::theorem "highs-primal-section" (parent := "placement-implementation") (uses := "highs-snapshot-advice") (lean := "Hydra.Scheduler.Highs.candidate_primal")
Every interpreted candidate has a feasible primal header with objective equal to its selected count. The column heading gives the number of offers. Only the optional bound and gap lines can intervene. A missing primal section cannot borrow columns from a later dual section. Row activities, bounds and solver tolerances remain unchecked.
:::

In `lean-tests/compute/SchedulerHighs.lean`, the pinned solver reported `Optimal` at 10,062 requests while a plan for 10,063 validated on the same input. The remaining gap fits the solver’s tolerance. The fixture records the observed count so a better solve can also pass.

:::theorem "validated-placement-candidates" (parent := "placement-implementation") (uses := "snapshot-placement-validation, phase-advice-effect") (lean := "Hydra.Controller.Planning.OfferedAlternative, Hydra.Controller.Planning.Offers.capture, Hydra.Controller.Planning.Offers.callFor, Hydra.Controller.Planning.candidates, Hydra.Controller.Planning.Bound, Hydra.Controller.Planning.Bound.keys, Hydra.Controller.Planning.candidates_bound")
On success the planner returned a valid plan for the captured snapshot. Optional refinement receives that capture and plan. The final plan passes the same checks and preserves the ordered request IDs. Each grant call comes from the capture’s lookup for the final request and alternative, in that order.
:::

In `LiveAdmission.lean`, identical snapshots and replies recover different operations, claimants, assignment expectations and descriptors from two captures. Changing only the generation, machine or charge invalidates the typed reply. Producer identity, fresh worker capabilities and grant authorization require separate evidence.

:::theorem "full-candidate-comparison" (parent := "placement-implementation") (uses := "validated-placement-candidates") (lean := "Hydra.Controller.Planning.candidates_subperm, Hydra.Controller.Planning.compare_full_candidates")
Compare two successful `Planning.candidates` calls on equal public snapshots. Their local bindings, planners and refinements can differ. Validation excludes duplicate request IDs. Each batch of recovered calls therefore names a subset of the offered request generations, in any order.

Suppose one batch has as many calls as the snapshot has requests. Every ID in the other batch occurs in that full batch. Equal counts give the same IDs up to permutation. A smaller batch omits the ID of at least one concrete call from the full batch.

A two-slot check passed first fit and HiGHS replies through candidate recovery. First fit placed evaluation `1/0` on A. HiGHS placed it on B and realization `2/0` on A. When both requests offered both slots, swapping the placements preserved both IDs. Duplicating a request, changing a charge or changing an alternative ID failed validation. With B already held, two maximum plans could select different requests for A.

Apply the comparison at the captured batch in `LiveAdmission.runUsing`. Equal snapshot IDs alone can hide different requests. Compare the entire public snapshot, including held loads, even if a remote planner saw a smaller window. Route checks, grant outcomes and execution times require separate observations.
:::

## Placement inputs and alternatives

:::theorem "routed-placement-offers" (parent := "placement-implementation") (uses := "validated-placement-candidates, durable-queue-admission") (lean := "Hydra.Controller.LiveAdmission.Placement.firstCall, Hydra.Controller.LiveAdmission.Routes, Hydra.Controller.LiveAdmission.Routes.observe, Hydra.Controller.LiveAdmission.Work.routed, Hydra.Controller.LiveAdmission.Work.mem_routed_iff, Hydra.Controller.LiveAdmission.Routes.guard, Hydra.Controller.LiveAdmission.Routes.guard_run, Hydra.Controller.LiveAdmission.Routes.guard_some_iff")
A registered placement passes the routing filter exactly when its original first-grant call passes the batch exclusions and has an available route. Both evaluation and realization use this filter before further eligibility checks. Placements sharing a call share its routing decision.

The guard reads routes again before authorization, including on pending retry. It reports a submission result iff that read admits this call and the original authorization returns that result for the same action. Absence or read failure defers the call. Receipt recovery and held charges remain independent of routing.
:::

`DurableQueue.run` invokes its optional `routes` reader each batch. The caller determines how current the data are. A failed read offers no routes and can leave a successful sweep empty. The default permits every route. Callers identify executors from the original calls in one authority scope. A route can disappear after the check. Execution, grant authority and capacity still require their own checks.

In `lean-tests/control/LiveAdmission.lean` the evaluator’s route disappears during planning. Replanning finds a builder whose route then disappears too. Neither call is prepared. In a separate case a grant with a lost reply stays charged through receipt recovery even with its evaluator offline.

:::definition "memory-executor-directory" (parent := "placement-implementation") (uses := "executor-directory, executor-directory-observation") (lean := "Hydra.Controller.ExecutorDirectory.Provider.localMemory")
The in-process provider serializes trusted updates. Restart with an empty directory only under a fresh history so old comparison tokens cannot match.
:::

:::theorem "executor-registration-memory" (parent := "placement-implementation") (uses := "memory-executor-directory, executor-registration-effect") (lean := "Hydra.Controller.ExecutorDirectory.Provider.LocalComparison, Hydra.Controller.ExecutorDirectory.Provider.localMemory_projected")
For an authorized call that returns a Boolean, the in-process provider reads a snapshot under its mutex. The comparison on that snapshot gives both the caller’s projected reply and the exact snapshot passed to the setter before unlocking. A rejected comparison passes the unchanged snapshot.
:::

This result relies on the runtime for exclusion and reference storage. In `lean-tests/gateways/ExecutorDirectory.lean`, a fresh provider with the same directory identity and an empty snapshot can accept a revision-zero registration again. The original provider rejects that exact retry.

:::definition "postgres-executor-directory" (parent := "placement-implementation") (uses := "executor-directory") (lean := "Hydra.Controller.ExecutorDirectory.Postgres.provision, Hydra.Controller.ExecutorDirectory.Postgres.openWith, Hydra.Controller.ExecutorDirectory.Postgres.openProvider")
Provision one PostgreSQL directory for a named reservation history and activation. Controllers open the existing directory. A mismatched identity is refused locally. Each database read or change locks the matching identity through commit. A registration at revision zero competes to insert the role. Later changes compare the stored revision. Withdrawal removes the address and keeps the row.

In `lean-tests/control/ExecutorDirectoryPostgres.lean` two controllers compete to register one worker, then to drain or withdraw it. A fresh process recovers the other role’s withdrawal after a lost reply. Provisioning the same identity leaves both revisions intact.

All controllers must use one protected writer history. Recovery must preserve the identity and all committed revisions, including withdrawals. Restoring an older copy under the same identity could make a stale registration succeed.
:::

:::theorem "named-executor-routes" (parent := "placement-implementation") (uses := "executor-directory, executor-directory-observation, routed-placement-offers") (lean := "Hydra.Controller.ExecutorDirectory.Role.ofCall, Hydra.Controller.ExecutorDirectory.Snapshot.routes, Hydra.Controller.ExecutorDirectory.Snapshot.routes_iff, Hydra.Controller.ExecutorDirectory.Snapshot.routes_eq, Hydra.Controller.ExecutorDirectory.observe, Hydra.Controller.ExecutorDirectory.guard_some_iff")
The optional Lean admission reader uses a fixed snapshot or a provider read. A successful recheck needs the configured history and activation, an active route for the claimant and decoded role, approval of that entry and the original authorization. Callers pin the actual ledger and check route compatibility, including one configured claimant per evaluator journal. A reader that sees a drain keeps the address for recovery and withholds the route from new offers and pending retries. A grant can race the last read. Draining leaves prior grants intact, so work already admitted can still start.
:::

In `lean-tests/gateways/ExecutorDirectory.lean`, an evaluator drains during planning. The builder can take the same machine’s only slot. Withdrawing the builder leaves its charge intact. Every placement using that slot must charge it at one authority or use a disjoint budget. Requiring a running replica before granting work would stall a pool that wakes only on grants.

The SQLite queue fixture in `ExecutorDirectory.lean` also gives the two roles separate named units. A controlled planner drains the proposed builder and registers a configured spare before returning. The evaluation still acquires its unit. The first builder stays unprepared. A second batch sees the spare and the evaluator’s charge. Withdrawing the spare after admission leaves both exact dispatches and charges intact. Capturing the directory only at startup allowed the stale builder to win. This fixture uses an in-memory directory. Changes after the final route check can still race admission.

:::theorem "fixed-executor-admission" (parent := "placement-implementation") (uses := "named-executor-routes, postgres-executor-directory") (lean := "Hydra.Controller.ExecutorDirectory.Admission.approves, Hydra.Controller.ExecutorDirectory.Admission.approved_iff")
A route passes exactly when the directory matches the reservation identity and the call names a matching active entry at the configured host and port. Evaluation also needs the configured journal authority.
:::

For an initialized local named queue, set `executorDirectory.psql` to an absolute path and share the trusted `evaluators` and `realizationWorkers` configuration with the consumers. Supply at least one route. Omitting a list withholds that kind of work. Give every scheduler replica the same policy. Omitting `executorDirectory` disables the check.

`hydra-scheduler reconcile` checks the ledger history and activation, reads the directory for planning and rechecks before first-grant authorization, including retries. Failed directory reads after startup defer admission. Keep the service enrolled at zero replicas when a grant triggers startup. A later drain can race with submission. The check permits worker replacement at the same address and leaves the launch gate, existing holds and explicit evaluator replacement to their authorities. The shared directory does not replicate the SQLite queue.

:::definition "executor-directory-command" (parent := "placement-implementation") (uses := "fixed-executor-admission") (lean := "Hydra.Controller.ExecutorDirectory.Command.runFile, Hydra.Controller.ExecutorDirectory.Admission.psql, Hydra.Controller.ExecutorDirectory.Admission.roster")
The operator command reads the local `named-pins` identity and checks the directory against it. `show` records the role, revision, entry or absence, history and scope. Each change compares the saved observation with a fresh read and submits the matching revision. A saved observation grants no permission or lease. Protect it from edits and read again after any conflict or lost reply.
:::

:::theorem "operator-executor-registration" (parent := "placement-implementation") (uses := "executor-directory-command, executor-registration-effect") (lean := "Hydra.Controller.ExecutorDirectory.Command.register_submitted, Hydra.Controller.ExecutorDirectory.Command.Registration.projected, Hydra.Controller.ExecutorDirectory.Command.Registration.prior")
A successful registration traces the parsed roster entry, checked local and provider identities, saved observation, and accepted provider update. Under the atomic comparison law the installed route carries the exact worker and address at the next revision and admits the projected registration exchange.

Continuity between the saved read and the update is also required to identify the replaced worker. Providers at the same identity and revision can diverge. Route approval supplies neither current worker readiness nor an execution grant.
:::

See {ref "executor-operator"}[enroll and drain a worker] for the queue settings and commands.

:::theorem "kubernetes-executor-refresh" (parent := "placement-implementation") (uses := "executor-directory, kubernetes-activation-readiness") (lean := "Hydra.Controller.ExecutorDirectory.Kubernetes.refresh, Hydra.Controller.ExecutorDirectory.Kubernetes.Confirmed, Hydra.Controller.ExecutorDirectory.Kubernetes.refresh_ready")
A ready candidate uses the enabled realization route read before inspecting the pinned Deployment. The selected running, ready Pod supplies its UID. For an unchanged UID the directory confirms the identity and role revision again. For a replacement it acknowledges the conditional update at that revision, preserving the route.
:::

:::theorem "kubernetes-refresh-command" (parent := "placement-implementation") (uses := "kubernetes-executor-refresh, executor-directory-command, executor-registration-effect") (lean := "Hydra.Controller.ExecutorDirectory.Kubernetes.Command.runFile, Hydra.Controller.ExecutorDirectory.Kubernetes.Command.Invocation.Selected, Hydra.Controller.ExecutorDirectory.Kubernetes.Command.Invocation.observe, Hydra.Controller.ExecutorDirectory.Kubernetes.Command.Printed, Hydra.Controller.ExecutorDirectory.Kubernetes.Command.run_observed, Hydra.Controller.ExecutorDirectory.Kubernetes.Command.Invocation.ready")
A successful `refresh-kubernetes` command selects the requested claimant from the pool using the queue ledger, history and activation. It opens the directory with those pins. The typed refresh result determines the output call. Disabled and unavailable results also exit successfully.

For a ready result the directory read before the Kubernetes query returned the configured realization address for that claimant. The Pod UID and address in the output come from this invocation. If the UID differs from the enrolled instance, the acknowledged update is a registration allowed by this queue’s roster at the revision just read. An unchanged UID uses a second read.

The output omits the claimant, pins and comparison revision. It gives no scaling epoch, launch permission or guarantee that the Pod remains reachable.
:::

:::theorem "kubernetes-refresh-admission" (parent := "placement-implementation") (uses := "kubernetes-refresh-command, executor-directory-observation, executor-registration-effect, fixed-executor-admission") (lean := "Hydra.Controller.ExecutorDirectory.Kubernetes.Confirmed.readback, Hydra.Controller.ExecutorDirectory.Kubernetes.routes_active_iff, Hydra.Controller.ExecutorDirectory.Kubernetes.guard_active, Hydra.Controller.ExecutorDirectory.Kubernetes.replacement_approved")
For an unchanged UID, require the {bpref "executor-directory-observation"}[observation law] across both reads and the later lookup. For a replacement, require an {bpref "executor-registration-effect"}[atomic registration] and the same law from its result to the lookup. In either case the lookup shows the enabled UID and route at the confirmed revision or a strictly later revision.

Fix a call resolving to this role. Its route decisions agree with the refreshed entry for all policies exactly when the pinned directory shows that enabled entry. Approval passes the call to the original authorization, which can itself defer. Refusal defers immediately.

If the named roster approves a call, registering another UID at the same address preserves that approval. Route approval alone cannot establish the launching instance or grant permission to launch.
:::

:::theorem "executor-drain-readback" (parent := "placement-implementation") (uses := "kubernetes-refresh-admission, named-executor-routes, executor-registration-effect") (lean := "Hydra.Controller.ExecutorDirectory.Snapshot.Enabled, Hydra.Controller.ExecutorDirectory.Snapshot.disabled, Hydra.Controller.ExecutorDirectory.Snapshot.Registered, Hydra.Controller.ExecutorDirectory.Snapshot.enabled_origin, Hydra.Controller.ExecutorDirectory.Kubernetes.Confirmed.enabled_before, Hydra.Controller.ExecutorDirectory.Snapshot.stays_disabled, Hydra.Controller.ExecutorDirectory.guard_disabled, Hydra.Controller.ExecutorDirectory.Kubernetes.refresh_disabled")
After a successful drain or withdrawal, consider a serialized history of accepted directory changes. If the role is enabled again, some registration must have reopened it. A different registration may have installed the UID and route at the role’s latest revision.

Assume the {bpref "executor-directory-observation"}[observation law] holds from the refresh read until the atomic replacement. The entry must still be enabled immediately before that write. If every registration for this role replaces an enabled entry, the role stays disabled. The admission guard defers a call when it reads that role as disabled.

A read before the drain can still lead to submission afterward. Draining does not cancel existing grants. Registering the same UID and address again can restore eligibility.
:::

:::definition "kubernetes-directory-command" (parent := "placement-implementation") (uses := "kubernetes-executor-refresh, executor-directory-command, executor-drain-readback") (lean := "Hydra.Controller.ExecutorDirectory.Kubernetes.Command.runFile, Hydra.Controller.WarmPool.readTarget")
The {ref "warm-worker-refresh"}[refresh command] selects a claimant from the scaler configuration and checks the ledger path, history and activation against the named queue. Each directory read checks any enrolled address against the queue configuration. With valid pins and a matching route, refresh on a drained role returns `disabled` before querying Kubernetes. A ready observation can replace the Pod UID at that address. It neither registers a new route nor changes replicas, capacity or launch permission.
:::

The operator enrolls the worker and binds its route and reservation domain. Serialize refreshes per claimant and fence handoff. A shared directory must enforce the comparison across replicas. The reads cannot guarantee continued readiness or that the route reaches this Pod. Recheck launch permission. Keep the grant that wakes a cold worker independent of readiness.

In `WarmPool.py`, draining during an unchanged observation or withdrawing before a replacement denies the candidate. Zero replicas withhold it without removing enrollment. On error or conflict repeat the full observation.

Platform and features restrict eligibility. Input availability and profiled demand or duration can affect offer order and charges. Both can change before dispatch. [Worker capability reports](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/worker/caps.rs#L52-L86) [Worker input availability checks](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/worker/build.rs#L188-L233) [Profile recording](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L86-L120)

Tribuchet ranks eligible idle agents by projected load relative to cores and comparable memory, estimating demand by package name with sparse-history fallbacks. One branch logs predicted memory excess. A later branch checks known memory under running-time limits but allows an oversized build on the largest eligible idle worker. [Placement ranking](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement/rank.rs#L45-L105) [Demand history](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement/history.rs#L260-L290) [Dispatch accounting](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement.rs#L158-L163) [Memory admission](https://github.com/ConnorBaker/tribuchet/blob/69d625a24257183662ca561acf8a09acbf2f62ab/crates/tribuchet/src/hub/placement.rs#L118-L126)

`worker-speed-finish` fits relative speeds from common build keys by ridge regression and Gaussian elimination. Greedy finish-time ranking under projected load can favor slower workers for short builds. Missing timings revert to projected load. [Worker speed model](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/speed.rs#L1-L44) [Linear solve](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/speed.rs#L283-L322) [Placement using speed estimates](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/rank.rs#L148-L203)

Two {bpref "highs-snapshot-advice"}[planners] can propose the same last slot. The {bpref "authority-and-capacity"}[reservation authority] resolves contention.

Tribuchet’s Linux arbiter checks pinned memory before freezing parallel followers of an older saturated build, observes the freeze and thaws at lease expiry. Cancellation is separate. Running-time and log-silence limits exclude pauses. Charge frozen or superseded work for resources it retains. Fencing reports cannot stop a process. [CPU arbiter](https://github.com/ConnorBaker/tribuchet/blob/9770ad56ae90af452d22ef032cb28ddf6b6aed8c/crates/tribuchet/src/worker/arbiter.rs#L1-L21) [Freeze control and cleanup](https://github.com/ConnorBaker/tribuchet/blob/539430f846447008a47f31498e6b7723568a6ef8/crates/tribuchet/src/worker/agent/cgroup.rs#L88-L120) [Timeout supervision](https://github.com/ConnorBaker/tribuchet/blob/3a669231227b5638bc94f69954a38b9516341fed/crates/tribuchet/src/worker/build/agent_exec.rs#L252-L290)

Tribuchet stores up to 64 samples of running time, CPU, runnable threads and memory alongside a result. Its late-burst test distinguishes serial and parallel phases. Placement uses aggregate cores, peak memory and running time. Overlapping complementary phases remains a policy option subject to enforced reservations. [Late-burst test](https://github.com/ConnorBaker/tribuchet/blob/2fdf37e34928ea166568ccb51d67b37eafc90716/crates/tribuchet/src/worker/arbiter/profile.rs#L156-L180) [Profile recording](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L86-L117) [Aggregate placement](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/placement.rs#L409-L465)

Tribuchet tests memory and timeout behavior during freezes and tags staging diagnostics by build ID. Late reports still need assignment checks. Hydra uses {bpref "phase-forecast-feed"}[profiles] and an {ref "cpu-arbitration-deployment"}[optional arbiter] with the pinned policy for {bpref "managed-local-nix-execution"}[managed builds]. Placement, accounting and timeout clocks remain separate. Placement by staging diagnostics remains open. [Staging diagnostics](https://github.com/ConnorBaker/tribuchet/blob/f96527d5fbc62cefbb10963c6ac43900867be6af/crates/tribuchet/src/worker/build/report.rs#L8-L27) [Freezing VM scenarios](https://github.com/ConnorBaker/tribuchet/blob/43dcfc70471f11e93a6528b9e1f5f91e01768573/crates/tribuchet/tests/e2e/pairs.rs#L26-L45)

# Planner RPCs and paged uploads
%%%
tag := "planner-rpc-adapters"
%%%

:::group "planner-rpc-implementation"
Planner RPCs and uploads
:::

:::definition "scheduler-payload-envelopes" (parent := "planner-rpc-implementation") (lean := "Hydra.Scheduler.Envelope.Limits, Hydra.Scheduler.Envelope.Limits.checked, Hydra.Scheduler.Envelope.Limits.requestWireBytes, Hydra.Scheduler.Envelope.Limits.receiveWireBytes")
Each endpoint limits uncompressed protobuf requests and replies independently, before gRPC framing. Each defaults to 256 KiB with a native decoder ceiling of 4 MiB. Smaller envelopes can reject valid plans.

The listener also caps compressed requests at the request limit plus 64 KiB, up to 4 MiB. The owned client budgets the reply limit plus 64 KiB for all incoming HTTP/2 bytes, including framing, headers and control traffic. Planning windows impose a separate bound.
:::

:::definition "grpc-snapshot-planner" (parent := "planner-rpc-implementation") (uses := "snapshot-placement-validation, scheduler-payload-envelopes") (lean := "Grpc.Health.register, Hydra.Scheduler.Grpc.register, Hydra.Scheduler.Grpc.registerWithPlanner, Hydra.Scheduler.Grpc.serveH2c, Hydra.Scheduler.Grpc.planOn")
`nix run .#hydra-scheduler -- HOST:PORT` serves unary `hydra.scheduler.v1.Scheduler/Plan` over h2c. The caller supplies eligible offers and a complete snapshot. Canonical unsigned decimal quantities include every hold, even zero. Offers may omit zero demand.

The server validates before returning snapshot, request, alternative and machine IDs. Callers serialize `planOn` calls sharing a channel. The client checks success trailers, reconstructs offers and revalidates. Callers retain responsibility for history, reservations, assignments and dispatch.

Both planners serve `grpc.health.v1.Health/Check`, including reference upload mode. The supervisor sends an empty service name. The handler ignores it and returns `SERVING` without testing planning, validation or HiGHS availability.
:::

:::theorem "unary-placement-client" (parent := "planner-rpc-implementation") (uses := "grpc-snapshot-planner, snapshot-placement-service, placement-caller-session") (lean := "Hydra.Scheduler.Grpc.planWith, Hydra.Scheduler.Grpc.Unary.attempt, Hydra.Scheduler.Grpc.Unary.Accepted, Hydra.Scheduler.Grpc.Unary.success_iff, Hydra.Scheduler.Grpc.Unary.channel_success_iff, Hydra.Scheduler.Grpc.Unary.remote_success_iff, Hydra.Scheduler.Grpc.Unary.Accepted.valid, Hydra.Scheduler.Grpc.Unary.Accepted.caller_trace, Hydra.Scheduler.Grpc.Unary.Accepted.delivered_iff, Hydra.Scheduler.Grpc.Unary.Failed, Hydra.Scheduler.Grpc.Unary.preflight, Hydra.Scheduler.Grpc.Unary.failure, Hydra.Scheduler.Grpc.Unary.failure_trace, Hydra.Scheduler.Grpc.Unary.remote_cut, Hydra.Scheduler.Grpc.Unary.cut_trace, Hydra.Scheduler.Grpc.Unary.replayable, Hydra.Scheduler.Grpc.Unary.replay_not_first_fit")
Both clients succeed exactly when local request checks pass and the transport action on the encoded snapshot returns an acceptable reply. Check status, success trailer and payload bounds. Decoding validates the plan against the original snapshot.

Preflight rejects an invalid snapshot or oversized request before the call. After an attempt, a transport exception gives a cut. A non-OK status gives a refusal, even for a locally generated status. A transport error returned as text or a failed reply check gives an invalid reply. Attempting the call does not establish transmission.

Success gives a caller trace. A projected service exchange additionally requires production for that snapshot. A constant transport can replay any successful answer. If first fit chooses differently, that answer cannot represent the first-fit exchange.
:::

:::theorem "placement-owned-reply" (parent := "planner-rpc-implementation") (uses := "unary-placement-client, unary-reply-observation") (lean := "Hydra.Scheduler.Grpc.Unary.attempt_frame, Hydra.Scheduler.Grpc.Unary.endpointAttempt_frame, Hydra.Scheduler.Grpc.Unary.unaryPayloadBefore_frame, Hydra.Scheduler.Grpc.Unary.unaryPayloadBefore_refusal")
Plan and the upload methods now use the same {bpref "unary-reply-observation"}[unary decoder] on each owned connection. A returned Plan result has a decoder witness at the configured reply limit. Success carries one complete message and a refusal carries no data. For upload calls, success also bounds the request and payload, and a returned status requires the same data-free failure observation. Envelopes rejected by the unary decoder become invalid replies. A connection error or receive budget failure before decoding remains a transport failure.

In `lean-tests/compute/PlacementUpload.lean`, both clients preserve a resource exhaustion status in ordinary trailers or a Trailers-Only response. They reject a failure with data, missing, duplicate or padded status fields and an HTTP/2 reset. The pinned client synthesizes cancellation trailers for that reset. Those trailers alone cannot establish service refusal.

The transport awaits the stream returned by the send on the owned connection. The deadline race discards the losing result and closes the socket on exit. This gives no evidence of remote cancellation. The decoder witness identifies neither a stream nor a registration. {bpref "placement-call-origin"}[Invocation attribution] still requires separate evidence.
:::

:::theorem "queue-window-caller" (parent := "planner-rpc-implementation") (uses := "unary-placement-client, snapshot-restricted-placements, remote-queue-placement") (lean := "Hydra.Scheduler.Grpc.selectWindow, Hydra.Scheduler.Grpc.planWindowWith, Hydra.Scheduler.Grpc.planEndpointBefore, Hydra.Scheduler.Grpc.Unary.selected_filter, Hydra.Scheduler.Grpc.Unary.window_success, Hydra.Scheduler.Grpc.Unary.window_failure")
The queue adapter filters the parent’s request array by selected IDs. It preserves order, complete offers, limits and holds. On a retry it applies the retained IDs to the current parent. Assume that parent is well formed.

With the unary Plan client, a successful result admits a caller trace for the whole parent. An empty window returns empty advice locally. Otherwise the client checked the plan for the window and restored only the parent ID. Pairing the planner invocation concerns that window. The result can differ from first fit on the whole parent.

A failure from `planWindowWith` requires a nonempty window. With the unary Plan client, its diagnostic comes from a typed error. The caller trace for that window distinguishes a local request refusal, a cut, a rejected request and an invalid reply. The diagnostic alone does not identify a server invocation.

In `lean-tests/compute/PlacementUpload.lean` the window after request `a` contains only `b`. Either request fits alone. The restored plan selects `b` while first fit on the parent selects `a`. Increasing the hold exhausts capacity and invalidates the same plan.
:::

:::theorem "paired-unary-placement" (parent := "planner-rpc-implementation") (uses := "unary-placement-client, unary-request-cardinality, snapshot-placement-service") (lean := "Hydra.Scheduler.Grpc.handlePlan, Hydra.Scheduler.Grpc.firstFitPlanner, Hydra.Scheduler.Grpc.Unary.handler_produced, Hydra.Scheduler.Grpc.Unary.Correlation, Hydra.Scheduler.Grpc.Unary.Paired, Hydra.Scheduler.Grpc.Unary.Faithful, Hydra.Scheduler.Grpc.Unary.Accepted.delivered, Hydra.Scheduler.Grpc.Unary.Accepted.first_fit")
An OK return from the Plan handler requires one decoded request message. The planner returned a plan for that decoded snapshot. The handler validated the plan and returned its encoding. A planner error carrying OK becomes an internal error.

Pair every successful call with the handler on that request and the same reply bytes, relating both IO boundaries on each side. Assume encoding then decoding recovers the submitted snapshot and the planner’s validated answers for it. An accepted plan then comes from that planner invocation and admits the projected service exchange. With the reference planner it equals first fit.
:::

*Counterexample.* In `lean-tests/compute/PlacementUpload.lean`, A is occupied so first fit chooses B. Free A and reuse the snapshot ID. The client accepts the earlier B reply although first fit now chooses A. {bpref "grpc-placement-session-refinement"}[Invocation pairing and codec fidelity] remain open.

:::theorem "placement-channel-reply" (parent := "planner-rpc-implementation") (uses := "unary-reused-connection, unary-placement-client, paired-unary-placement, native-placement-routes") (lean := "Hydra.Scheduler.Grpc.Channel.Connection, Hydra.Scheduler.Grpc.Channel.expected, Hydra.Scheduler.Grpc.Channel.checked, Hydra.Scheduler.Grpc.Channel.Key, Hydra.Scheduler.Grpc.Channel.Visit, Hydra.Scheduler.Grpc.Channel.Receipt, Hydra.Scheduler.Grpc.Channel.Log, Hydra.Scheduler.Grpc.Channel.Log.selected, Hydra.Scheduler.Grpc.Channel.Log.Paired, Hydra.Scheduler.Grpc.Channel.Log.stale, Hydra.Scheduler.Grpc.Channel.Log.reconnected, Hydra.Scheduler.Grpc.Channel.Log.previous, Hydra.Scheduler.Grpc.Channel.Log.delivered")
For a successful `planOn` call, the encoded request fits the channel limit. At the GOAWAY check, the next stream number is odd, below the 31-bit boundary and absent from the connection’s stream table. The send returns that number. The caller awaits the same stream with the returned timeout and decodes one complete message from its response.

Combine the stream with the independently observed listener registration and connection. An advance of two without wrap excludes the preceding stream on this connection. After reconnecting, a receipt from the previous connection cannot match even if the stream number and payload repeat.

Match the submitted request and observed reply to that key’s successful Plan handler on the registered listener, with or without uploads. Assuming faithful codecs, the handler received exactly one message and its planner produced the accepted answer for the full submitted snapshot. This yields the projected service exchange.
:::

In `PlacementUpload.lean`, two identical requests reach streams 1 and 3 on one connection or stream 1 on each of two connections. The planner selects one offer and then none. Substituting the first payload after the second handler returns still passes client validation. The observed planner results distinguish the two invocations.

The loopback fixture also matches the client’s local addresses to the peers of two successive accepts on one listener. Both connections use stream 1. The last legal stream, 2147483647, succeeds. Exhaustion, a repeated entry in the stream table, zero and even stream numbers fail before the next write.

Serialize calls and replace a failed channel. An allocation mismatch is detected after the send may have taken effect. Identifying the peer, establishing the connection history and matching the received payload to the actual handler remain independent obligations.

:::theorem "paired-placement-refusal" (parent := "planner-rpc-implementation") (uses := "unary-placement-client, native-placement-routes, unary-request-cardinality") (lean := "Hydra.Scheduler.Grpc.Unary.status_refusal, Hydra.Scheduler.Grpc.Unary.configured_failure, Hydra.Scheduler.Grpc.Unary.request_collision")
Pair the client status with one native Plan invocation on its exact singleton input and assume faithful decoding. Refusal then identifies a request rejected for size before planning or a planner outcome followed by its server checks. The latter covers planner error, an error carrying OK, invalid advice, and oversized valid advice.

The configured call supplies the logical endpoint, the fresh deadline and the actual failure variant. If resolution fails, the caller observes a transport cut before sending Plan.

Identical diagnostics can arise with zero or one planner call. The diagnostic alone cannot identify the handler or classifier branch.
:::

## Reading one plan across pages

:::definition "native-placement-upload" (parent := "planner-rpc-implementation") (uses := "placement-upload-preserves-snapshot, scheduler-payload-envelopes, snapshot-placement-validation") (lean := "Hydra.Scheduler.Grpc.Upload.Policy, Hydra.Scheduler.Grpc.Upload.register, Hydra.Scheduler.Grpc.Upload.handler, Hydra.Scheduler.Grpc.Upload.planBefore")
`SnapshotUpload` uses bounded unary RPCs under one client deadline.

Gaps, changed replays and incorrect closes cannot invoke the planner.

The client correlates handle, snapshot ID and positions across calls. It reads consecutive pages and validates the combined plan against the original snapshot. Only a {bpref "placement-upload-client"}[checked opening] permits cleanup.
:::

:::table +header
* * Service operation
  * Constraint
* * Begin
  * Allocate a handle absent from the active table for the header and request count.
* * Append
  * Accept positioned, complete requests. Allow exact decoded page replay until sealing.
* * Finish
  * Check assembly before solving. Retain the validated plan for positional reads.
* * Read
  * Return a bounded page of the retained plan from the requested selection offset.
* * Release
  * Remove a receiving or finished upload. Refuse removal during planning.
:::

:::theorem "placement-upload-lifetime" (parent := "planner-rpc-implementation") (uses := "native-placement-upload") (lean := "Hydra.Scheduler.Grpc.Upload.Lifetime.finish, Hydra.Scheduler.Grpc.Upload.Lifetime.complete, Hydra.Scheduler.Grpc.Upload.Lifetime.release, Hydra.Scheduler.Grpc.Upload.Lifetime.retain, Hydra.Scheduler.Grpc.Upload.Lifetime.finish_compute_iff, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_finish, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_release, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_retain, Hydra.Scheduler.Grpc.Upload.Lifetime.finished_retry, Hydra.Scheduler.Grpc.Upload.Lifetime.expired_receiving, Hydra.Scheduler.Grpc.Upload.Lifetime.expired_finished, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_step, Hydra.Scheduler.Grpc.Upload.Lifetime.compute_once, Hydra.Scheduler.Grpc.Upload.Lifetime.finished_stable, Hydra.Scheduler.Grpc.Upload.Lifetime.lookup_sweep, Hydra.Scheduler.Grpc.Upload.Lifetime.retry_lookup, Hydra.Scheduler.Grpc.Upload.Lifetime.sweep_steps")
`Finish` hands off exactly when receiving and cursor, requested extent and declared request count agree. Planning survives idle sweeps, rejects `Release` and returns unavailable on exact `Finish` retry.

Finite modeled edits hand off at most once per allocation. Completion fixes success or failure until removal and restarts the idle timer. Exact retries replay and refresh it. Before each edit the server drops receiving or finished entries at the idle limit, even after reply loss.
:::

The service serializes edits under a mutex and checks assembly and validity before planning. A stalled solve can occupy a slot indefinitely. Another `Begin` for the same snapshot can compute again.

:::theorem "placement-upload-reader" (parent := "planner-rpc-implementation") (uses := "native-placement-upload, snapshot-placement-service") (lean := "Hydra.Scheduler.Grpc.Upload.Response.Page, Hydra.Scheduler.Grpc.Upload.Response.checkAck, Hydra.Scheduler.Grpc.Upload.Response.push, Hydra.Scheduler.Grpc.Upload.Response.push_decoded, Hydra.Scheduler.Grpc.Upload.Response.Contiguous.within_budget, Hydra.Scheduler.Grpc.Upload.Response.complete, Hydra.Scheduler.Grpc.Upload.Response.reconstruct, Hydra.Scheduler.Grpc.Upload.Response.Contiguous, Hydra.Scheduler.Grpc.Upload.Response.reconstruct_exact, Hydra.Scheduler.Grpc.Upload.Response.caller_trace, Hydra.Scheduler.Grpc.Upload.Response.Slices, Hydra.Scheduler.Grpc.Upload.Response.retained_eq, Hydra.Scheduler.Grpc.Upload.Response.delivered")
Successful reconstruction fixes handle, snapshot ID and count. Contiguous pages advance at least one selection each, so pages cannot outnumber selections. The ordered result has the declared count, validates on the original snapshot and admits a caller trace.

With truthful count and exact slices of one retained plan for that ID, reconstruction equals that plan. A planner result for this snapshot therefore supplies the projected service exchange.
:::

:::theorem "placement-upload-read-calls" (parent := "planner-rpc-implementation") (uses := "placement-upload-reader") (lean := "Hydra.Scheduler.Grpc.Upload.Read.readPlan, Hydra.Scheduler.Grpc.Upload.Read.Trace, Hydra.Scheduler.Grpc.Upload.Read.decode, Hydra.Scheduler.Grpc.Upload.Read.readPlan_trace, Hydra.Scheduler.Grpc.Upload.Read.caller_trace")
If the `Read` loop after `Finish` returns a plan, its IO calls encode the handle and successive offsets from zero. Decoded pages reconstruct that plan at the acknowledged count.
:::

:::theorem "placement-upload-delivery" (parent := "planner-rpc-implementation") (uses := "placement-upload-read-calls, placement-upload-lifetime") (lean := "Hydra.Scheduler.Grpc.Upload.Delivery.encodeRows, Hydra.Scheduler.Grpc.Upload.Delivery.pack, Hydra.Scheduler.Grpc.Upload.Delivery.pack_prefix, Hydra.Scheduler.Grpc.Upload.Delivery.Codec, Hydra.Scheduler.Grpc.Upload.Delivery.Matched, Hydra.Scheduler.Grpc.Upload.Delivery.delivered, Hydra.Scheduler.Grpc.Upload.Delivery.false_zero")
Packing returns a contiguous prefix at the offset, possibly empty if the next row exceeds the reply budget.

Fix an identified plan produced for the submitted snapshot. Each decoded reply must match packing at its requested offset from a surviving entry of this upload holding that encoding. Histories may differ. Decoding must preserve contiguous batches.

Positive counts require the retained count on the first `Read`. Zero requires independent evidence of emptiness. A successful loop then returns that exact plan and realizes the projected exchange.
:::

A false zero suppresses all reads and accepts empty advice despite a nonempty reference result. {bpref "grpc-placement-session-refinement"}[Network correspondence] must cover `Finish`.

:::theorem "placement-upload-client" (parent := "planner-rpc-implementation") (uses := "placement-upload-delivery, placement-upload-session") (lean := "Hydra.Scheduler.Grpc.Upload.Client.sendPages_trace, Hydra.Scheduler.Grpc.Upload.Client.Submitted, Hydra.Scheduler.Grpc.Upload.Client.Cleanup, Hydra.Scheduler.Grpc.Upload.Client.Opened, Hydra.Scheduler.Grpc.Upload.Client.acceptBegin, Hydra.Scheduler.Grpc.Upload.Client.acceptBegin_iff, Hydra.Scheduler.Grpc.Upload.Client.run_rejected, Hydra.Scheduler.Grpc.Upload.Client.Return, Hydra.Scheduler.Grpc.Upload.Client.run_return, Hydra.Scheduler.Grpc.Upload.Client.run_success, Hydra.Scheduler.Grpc.Upload.Client.planBefore_trace, Hydra.Scheduler.Grpc.Upload.Client.Calls, Hydra.Scheduler.Grpc.Upload.Client.planBefore_session")
Successful `planBefore` realizes the {bpref "placement-upload-session"}[caller session] on its actual pages. Calls acknowledge `Begin`, append an ordered partition of requests, acknowledge `Finish` with at most as many selections, reconstruct the plan and attempt `Release`.

A decoded `Begin` reply passes exactly with a 64-digit lowercase hexadecimal handle, matching snapshot ID, position zero and the declared request count in canonical decimal. Rejection returns at the end of that call. Exchange and cleanup require the checked opening.

Even after an ordinary exchange error the client attempts `Release`. Its deadline is the earlier of the original deadline and 250 ms from the cleanup clock reading. Release can fail. The {bpref "placement-upload-cleanup"}[native caller] catches transport exceptions, including those during Release.
:::

In `lean-tests/compute/PlacementUpload.lean`, a crossed `Begin` reply names another live upload. Checking only handle format before cleanup erased that upload. The client now leaves it intact and still attempts cleanup after a matching opening and failed `Finish`. Equal IDs and counts can hide different offers. Correct reply routing remains necessary.

:::theorem "placement-upload-finish-fields" (parent := "planner-rpc-implementation") (uses := "placement-upload-client") (lean := "Hydra.Scheduler.Grpc.Upload.Client.count_fields, Hydra.Scheduler.Grpc.Upload.Client.planBefore_count")
A successful native upload called `Finish` with the handle and request count. The reply fit the byte limit and had OK status and one `grpc-status` trailer with value `0`. The checked protobuf decoder found explicit decimal strings in fields 3 and 4. Position was `0` and total was the returned selection count. An omitted total defaults to the empty string and cannot explain an empty plan.

The client opens a connection for each call and names the method in its request. The acknowledgement itself carries no method. Matching the response to the intended invocation and retained result remains a {bpref "grpc-placement-session-refinement"}[delivery obligation].
:::

In `lean-tests/compute/PlacementUpload.lean`, a loopback server supplies a genuine zero or one row with an extra field. Both succeed. Omitting the total, repeating it or padding it to `01` produces an invalid reply before any `Read`. Deliberately replacing a positive total with `0` in the test handler gives empty advice. Each trial observes a single solve and a cleanup call at the listener.

:::theorem "placement-upload-conversation" (parent := "planner-rpc-implementation") (uses := "placement-upload-client, projected-upload-session") (lean := "Hydra.Scheduler.Grpc.Upload.Client.Matches, Hydra.Scheduler.Grpc.Upload.Client.delivered, Hydra.Scheduler.Grpc.Upload.Client.planBefore_global")
Given the {bpref "placement-upload-delivery"}[delivery premises] per acknowledged submission, including independent zero-count evidence, the native success pages admit a service path and ordered exchange by both projections. Actual server history and cleanup delivery remain open.
:::

Headers can agree across two all-on-one-worker plans. If either worker can take both requests, one row from each can form a third valid plan.

## Recovering an interrupted upload

:::theorem "placement-upload-handler" (parent := "planner-rpc-implementation") (uses := "placement-upload-conversation, placement-upload-lifetime") (lean := "Hydra.Scheduler.Grpc.Upload.Server.solve, Hydra.Scheduler.Grpc.Upload.Server.solve_ok, Hydra.Scheduler.Grpc.Upload.Server.lookup, Hydra.Scheduler.Grpc.Upload.Server.lookup_stable, Hydra.Scheduler.Grpc.Upload.Server.refresh_until, Hydra.Scheduler.Grpc.Upload.Server.render, Hydra.Scheduler.Grpc.Upload.Server.render_ok, Hydra.Scheduler.Grpc.Upload.Server.Served, Hydra.Scheduler.Grpc.Upload.Server.served_matched, Hydra.Scheduler.Grpc.Upload.Server.Origin, Hydra.Scheduler.Grpc.Upload.Server.origin_matches")
A successful solve plans on the assembled snapshot, validates and encodes within budget. A post-sweep `Read` lookup copies the completed answer and refreshes idle time even if rendering later exceeds budget. Release cannot alter the copy.

Match acknowledged submissions to successful solves on the original snapshot and reads to compatible lookups and rendered replies. Truthful zero counts, planner conformance and faithful decoding supply the {bpref "placement-upload-conversation"}[delivery premises]. Separate histories suffice. Routing, generation identity and joint ordering remain assumptions.
:::

Reused handles after expiry can yield identical acknowledgements for different results. Headers cannot identify a computation.

:::theorem "native-placement-routes" (parent := "planner-rpc-implementation") (uses := "paired-unary-placement, placement-upload-handler, native-grpc-endpoints") (lean := "Hydra.Scheduler.Grpc.nativeServer, Hydra.Scheduler.Grpc.Routes.Ran, Hydra.Scheduler.Grpc.Routes.plan_route, Hydra.Scheduler.Grpc.Routes.delivered, Hydra.Scheduler.Grpc.plannerEndpoint, Hydra.Scheduler.Grpc.configuredPlanner, Hydra.Scheduler.Grpc.Unary.endpoint_success_iff, Hydra.Scheduler.Grpc.Unary.configured_success, Hydra.Scheduler.Grpc.Routes.finish_route")
The native listener registers Plan after the health service. The pinned server selects the same Plan handler by path with or without uploads. For one accepted call, match the first decoded message to the submitted bytes and the successful handler output to the received payload. With the {bpref "paired-unary-placement"}[codec assumptions], that batch contains just one request and the planner produced the accepted plan.

A successful configured call identifies its logical endpoint, deadline calculation and reply to the encoded snapshot. For a new Plan call, the client resolves the host within that deadline and sends the configured host as the HTTP authority. It tries another address only after a TCP connect failure, before the HTTP/2 handshake. The `localhost` alias still selects IPv4 loopback.

The caller trace uses the full snapshot and returned plan. Matching the reply to one Plan invocation gives the projected service exchange for that planner and its IO states. Resolution supplies candidate addresses. Attribution requires evidence tying the response to the actual handler, and reservation belongs to the admission authority.

The loopback test in `lean-tests/gateways/JobsetPlacement.lean` compares the full snapshot and plan on both sides of that call before checking the observed worker.

An OK Finish encodes the count of a retained success or a fresh result. In the fresh case the planner produced a validated plan for the assembled snapshot and the handler published its encoded rows before replying. Identifying the invocation that reached the caller and connecting later reads to this upload generation remain {bpref "grpc-placement-session-refinement"}[open].
:::

:::theorem "native-plan-callback" (parent := "planner-rpc-implementation") (uses := "native-placement-routes, snapshot-placement-service, unary-request-cardinality") (lean := "Hydra.Scheduler.Grpc.Routes.requestPath, Hydra.Scheduler.Grpc.Routes.plan_callback")
Consider the native listener with or without uploads. At peer half-close, before sending response headers, the pinned server uses the last `:path` header for dispatch. Suppose it selects Plan and the HTTP/2 callback returns the canonical OK trailers.

The gRPC decoder returned exactly one request. The registered handler called the planner on the decoded snapshot, validated its answer and encoded one reply into the finished response. These observations give the {bpref "snapshot-placement-service"}[service exchange] for that snapshot and the planner’s actual entry and return states.

In `lean-tests/compute/PlacementUpload.lean` two listeners receive the same request on stream 1 and return identical payloads. The fixture records both socket addresses at each accept, compares them with the client’s observations and checks the callback’s stream, request bytes and reply. The first accept cannot account for the second call. On each connection, two request messages sent in separate DATA frames on stream 3 produce a refusal without another planner invocation.

The callback ignores the stream number and sees no socket identity. Matching the incoming stream to an accepted connection and listener, then establishing delivery to the client, remain {bpref "grpc-placement-session-refinement"}[transport obligations].
:::

In `lean-tests/compute/PlacementUpload.lean`, a planner reports failure with status OK. Finish, its retry and Read all return an internal error after one planner call.

:::theorem "placement-upload-recovery" (parent := "planner-rpc-implementation") (uses := "placement-upload-handler, placement-upload-conversation") (lean := "Hydra.Scheduler.Grpc.Upload.Server.recovery_iff, Hydra.Scheduler.Grpc.Upload.Server.false_zero, Hydra.Scheduler.Grpc.Upload.Client.Submitted.session, Hydra.Scheduler.Grpc.Upload.Client.run_correspondence")
Fix a successful solve and successful read loop. Given compatible lookups from that generation and faithful decoding, recovery equals that solve iff a zero declaration implies an empty result. Positive counts meet the first page check. False zero yields empty advice without reading. Another invocation could legitimately return empty.

With truthful zero and faithful decoding, {bpref "placement-upload-handler"}[handler evidence] links one computation and retained encoding to the client’s ordered pages, result and release attempt. Unlike the {bpref "placement-upload-table"}[serialized case], lookup histories may differ. Physical identity, order and cleanup receipt remain {bpref "grpc-placement-session-refinement"}[open].
:::

:::theorem "placement-upload-table" (parent := "planner-rpc-implementation") (uses := "placement-upload-recovery, placement-upload-lifetime") (lean := "Hydra.Scheduler.Grpc.Upload.Edit.run, Hydra.Scheduler.Grpc.Upload.Edit.Change, Hydra.Scheduler.Grpc.Upload.Edit.history_steps, Hydra.Scheduler.Grpc.Upload.Server.published, Hydra.Scheduler.Grpc.Upload.Server.History, Hydra.Scheduler.Grpc.Upload.Server.Paired, Hydra.Scheduler.Grpc.Upload.Server.History.served, Hydra.Scheduler.Grpc.Upload.Server.History.recovery_iff, Hydra.Scheduler.Grpc.Upload.Server.History.absent, Hydra.Scheduler.Grpc.Upload.Server.History.after_release")
Fix one serialized edit history from handoff without successful reallocation at that key. Pages assemble to the submitted snapshot and the table commits the successful solve. Match decoded replies to an ordered prefix of lookup and render observations. With faithful decoding, successful recovery equals that solve iff any declared zero is truthful.

Even rejected edits sweep. Expiry or successful release prevents further copies in this generation. Existing copies can still render.
:::

:::theorem "placement-upload-allocation" (parent := "planner-rpc-implementation") (uses := "placement-upload-table, placement-upload-client") (lean := "Hydra.Hex.encode_injective, Hydra.Scheduler.Grpc.Upload.Registration, Hydra.Scheduler.Grpc.Upload.Registration.new, Hydra.Scheduler.Grpc.Upload.Registration.reserve, Hydra.Scheduler.Grpc.Upload.successor, Hydra.Scheduler.Grpc.Upload.Server.prefixBytes, Hydra.Scheduler.Grpc.Upload.Server.handleBytes, Hydra.Scheduler.Grpc.Upload.Server.issue, Hydra.Scheduler.Grpc.Upload.Server.reserve_effect, Hydra.Scheduler.Grpc.Upload.Server.issue_ok, Hydra.Scheduler.Grpc.Upload.Server.advances, Hydra.Scheduler.Grpc.Upload.Server.same_generation, Hydra.Scheduler.Grpc.Upload.Server.Reservations, Hydra.Scheduler.Grpc.Upload.Server.Reservations.nodup, Hydra.Scheduler.Grpc.Upload.Server.Log.reserved, Hydra.Scheduler.Grpc.Upload.Server.draw, Hydra.Scheduler.Grpc.Upload.Server.draw_ok, Hydra.Scheduler.Grpc.Upload.Server.begin_ok, Hydra.Scheduler.Grpc.Upload.Edit.commit, Hydra.Scheduler.Grpc.Upload.Server.Log, Hydra.Scheduler.Grpc.Upload.Server.Log.after_begin, Hydra.Scheduler.Grpc.Upload.Server.Log.history, Hydra.Scheduler.Grpc.Upload.Server.Log.reuse, Hydra.Scheduler.Grpc.Upload.Server.Log.stale_release, Hydra.Scheduler.Grpc.Upload.Server.release_effect, Hydra.Scheduler.Grpc.Upload.Server.Log.cleanup")
After validating a header, `Begin` reserves a generation under a mutex private to that registration. It encodes the generation in eight little-endian bytes followed by 24 random bytes. The caller still checks a 64-digit lowercase hexadecimal handle. Generation zero is first. After reserving the last unsigned 64-bit generation the listener refuses another reservation with `RESOURCE_EXHAUSTED`. A refusal after reservation can leave a gap.

The cursor advances strictly until exhaustion. No two reservations in that history can issue equal handles, even with repeated random bytes. The runtime keeps only the cursor alongside the active table. Account for each successful allocation, including one whose reply was lost, by its own reservation. Those allocations can commit in any order under the separate table mutex. They satisfy the {bpref "placement-upload-table"}[single-generation condition].

After completion, processing a valid Release at the table leaves the key absent despite reply loss. During planning, Release preserves the key. Other keys undergo only the idle sweep.

Supply the actual serialized reservations, with no outside changes to the counter, and match them to the table edits. Restart creates a separate registration with its own counter. Distinct handles across registrations require separate evidence. The {bpref "placement-upload-client"}[cleanup attempt] alone cannot establish routing, delivery or deletion.
:::

:::theorem "placement-upload-begin" (parent := "planner-rpc-implementation") (uses := "native-placement-routes, placement-upload-allocation") (lean := "Hydra.Scheduler.Grpc.Upload.Server.openHeader, Hydra.Scheduler.Grpc.Upload.Edit.Applied, Hydra.Scheduler.Grpc.Upload.Server.begin_refused, Hydra.Scheduler.Grpc.Upload.Server.begin_finish_refused, Hydra.Scheduler.Grpc.Upload.Server.begin_receipt, Hydra.Scheduler.Grpc.Upload.Server.ack_fits, Hydra.Scheduler.Grpc.Upload.Server.solve_extent, Hydra.Scheduler.Grpc.Upload.Client.Submitted.final_append, Hydra.Scheduler.Grpc.Upload.Client.begin_failed")
For a declared count `n`, every complete nonempty submission acknowledges position `n` of `n` on its last Append. For empty input, Begin already reports zero of zero. After validating the header and drawing a handle, Begin checks the encoded size of this final acknowledgment. An oversized receipt returns resource exhaustion before the table edit.

The listener checks that the encoded Finish for the drawn handle and declared count fits the request limit before allocating. Release fits the same request limit. An OK Begin identifies the draw, table edit and initial receiving entry. Under the native reply limit every acknowledgment for that handle and header with position and total at most `n` fits. A validated solve selects at most `n` rows, so this covers its Finish count and exact replays. Read pages have a separate size check.

For a valid snapshot, an error returned by the Begin endpoint ends the caller at that call. A transport cut can hide a successful allocation.
:::

:::theorem "placement-upload-control-budget" (parent := "planner-rpc-implementation") (uses := "placement-upload-begin") (lean := "Hydra.Scheduler.Grpc.Upload.Client.tokenBytes, Hydra.Scheduler.Grpc.Upload.Client.finishBytes, Hydra.Scheduler.Grpc.Upload.Client.finishBytes_exact, Hydra.Scheduler.Grpc.Upload.Client.planBefore_refused")
The native client checks the mandatory Finish size using the accepted handle format and actual request count. If Finish cannot fit, it returns before Begin. A checked handle has the predicted encoded Finish size and its Release is no larger. These bounds concern the wire adapter. Lost replies and failed cleanup still require the server’s retention policy.
:::

:::theorem "placement-upload-read-budget" (parent := "planner-rpc-implementation") (uses := "placement-upload-control-budget, placement-upload-delivery") (lean := "Hydra.Scheduler.Grpc.Upload.Server.read_budget, Hydra.Scheduler.Grpc.Upload.Server.render_end, Hydra.Scheduler.Grpc.Upload.Client.read_limits, Hydra.Scheduler.Grpc.Upload.Client.withReadBudget, Hydra.Scheduler.Grpc.Upload.Client.withReadBudget_request, Hydra.Scheduler.Grpc.Upload.planWithReadBudgetBefore, Hydra.Scheduler.Grpc.Upload.Server.decodeRead, Hydra.Scheduler.Grpc.Upload.Server.readLimit, Hydra.Scheduler.Grpc.Upload.Server.renderRead, Hydra.Scheduler.Grpc.Upload.Server.renderRead_ok, Hydra.Scheduler.Grpc.Upload.Server.hinted_read, Hydra.Scheduler.Grpc.Upload.Server.hinted_progress, Hydra.Scheduler.Grpc.Upload.Server.hinted_end")
Before the end of a result, suppose the next encoded row is nonempty. If its one-row page fits the listener’s reply limit, rendering returns a nonempty batch whose complete protobuf envelope fits. Otherwise rendering reports resource exhaustion. At the exact end, rendering returns just the range. The outer handler still checks the encoded reply size.

Suppose a native `Read` receives the bytes obtained by rendering a plan at that handle and offset before the end. The whole batch fits both peers’ limits. Equal bytes alone leave the handler invocation and the origin of the plan open.

The ordinary Read carries the handle and offset. An opted-in client adds its positive reply ceiling. Given a faithful request decode, the listener renders the whole envelope at the smaller configured ceiling. It checks the end-only range at that same ceiling and refuses a row that cannot fit. The caller still enforces its own limit when a legacy listener ignores the optional field.

In `lean-tests/compute/PlacementUpload.lean`, the unhinted client rejects the five-row batch by one byte. The hinted client reads the same eight rows in two batches with one solve. The listener refuses a ceiling one byte below the complete one-row page size.
:::

:::theorem "placement-upload-encoded-pages" (parent := "planner-rpc-implementation") (uses := "placement-upload-local-size-refusal, placement-upload-read-budget") (lean := "Hydra.Scheduler.Grpc.Upload.Client.append_size, Hydra.Scheduler.Grpc.Upload.Client.sendPages_congr, Hydra.Scheduler.Grpc.Upload.Client.PackingRefusal.encoded, Hydra.Scheduler.Grpc.Upload.Server.render_fits")
The generated Append encoder omits an empty batch. For a nonempty batch the packing calculation gives its exact encoded page size. Two endpoints that agree on in-budget Appends yield the same sender computation, including failures. At a packing refusal even the first unsent request alone would exceed the limit at its actual offset.

In `lean-tests/compute/PlacementUpload.lean`, eleven equal-width requests cross from offset 9 to 10. With 106 bytes the client sends ten Appends and attempts Release without a solve. With 107 bytes it sends all eleven, reads the result of one solve and attempts Release.

For a Read before the end of the retained plan, a successfully rendered batch fits the client’s reply limit whenever that limit covers the server’s reply budget. This holds before delivery. The exact end cursor has no next row and the outer handler checks the size of the encoded page containing only the range.
:::

:::theorem "placement-upload-read-receipt" (parent := "planner-rpc-implementation") (uses := "placement-upload-begin, placement-upload-table, placement-upload-session") (lean := "Hydra.Scheduler.Grpc.Upload.Server.read_receipt, Hydra.Scheduler.Grpc.Upload.Client.read_step")
An OK Read at the registered path requires exactly one decoded request. The server copies the result and refreshes the entry under the table lock, then renders the copy.

For an ordinary Read, match the caller’s accepted page to that invocation by the exact request and reply bytes. Assume the position and reply envelope round trip. The copy at the caller’s offset can precede any table log starting from the updated state. The caller advances by the decoded rows without exceeding the declared count. The full exchange still requires one ordered history, a single generation and faithful selection decoding.
:::

In `lean-tests/compute/PlacementUpload.lean`, a Read at the exact end returns an empty page within the default budget. The client rejects it because it makes no progress. An earlier nonempty reply still completes the plan even though Release removes the entry before delivery.

In a separate test, one byte less than the final acknowledgment for 10 or 100 requests would fit Begin’s own reply. The listener rejects both uploads and keeps its only slot free. At the exact limit, repeating Finish uses one solve. Dropping an accepted Begin reply leaves the slot occupied.

## Validating inputs and finishing the upload

:::theorem "placement-upload-input" (parent := "planner-rpc-implementation") (uses := "placement-upload-table, placement-upload-allocation, placement-upload-conversation") (lean := "Hydra.Protocol.Placement.Upload.assemble_page, Hydra.Protocol.Placement.Upload.positioned, Hydra.Protocol.Placement.Upload.position_push, Hydra.Protocol.Placement.Upload.positioned_unique, Hydra.Scheduler.Grpc.Upload.Edit.Aligned, Hydra.Scheduler.Grpc.Upload.Edit.history_keeps, Hydra.Scheduler.Grpc.Upload.Edit.history_aligned, Hydra.Scheduler.Grpc.Upload.Server.Appended, Hydra.Scheduler.Grpc.Upload.Server.Appended.assembled, Hydra.Scheduler.Grpc.Upload.Server.untracked_gap, Hydra.Scheduler.Grpc.Upload.Server.Executed, Hydra.Scheduler.Grpc.Upload.Server.Executed.recovery_iff, Hydra.Scheduler.Grpc.Upload.Client.Submitted.ordered, Hydra.Scheduler.Grpc.Upload.Client.run_transcript")
From a committed `Begin`, every surviving receiving entry in that generation stores consecutive nonempty pages. The cursor counts their rows. Interleaved edits preserve earlier pages, including on replay. A fabricated entry can have a complete count yet start at offset one. The close guard alone permits it and assembly rejects it.

Match the header and each ordered `Append` of the full input to successful commits in that generation with exact page byte charges and faithful batch decoding. Whenever `Finish` hands off to computation, the stored header and page boundaries match the submission exactly. Each page supplies its ordered slice. This holds before validating the assembled snapshot or calling the solver.

For a successful caller paired with a committed successful solve, ordered reads from that generation and faithful selection decoding, exact recovery holds iff a declared zero implies emptiness. Both projections then admit the caller’s partitions and release attempt.
:::

:::theorem "placement-upload-edit-receipts" (parent := "planner-rpc-implementation") (uses := "placement-upload-begin, placement-upload-input, native-placement-routes") (lean := "Hydra.Scheduler.Grpc.Upload.Server.append_receipt, Hydra.Scheduler.Grpc.Upload.Server.AppendDelivery, Hydra.Scheduler.Grpc.Upload.Server.AppendDelivery.appended, Hydra.Scheduler.Grpc.Upload.Server.release_receipt")
A successful registered `Append` handler commits the decoded page under the mutex allocated at registration and returns that edit’s encoded reply. The edit takes the received request length. Replay adds no charge.

Pair each acknowledged client page with a successful invocation on the same request and reply bytes. Assume the outer page decodes faithfully and the intervening table changes stay in one generation. These witnesses give the ordered input commits for {bpref "placement-upload-input"}[assembly]. They leave physical delivery order and nested request decoding open.

A successful registered `Release` removes the decoded token at its commit. The caller only attempts cleanup. A later allocation can reuse the token.
:::

In `lean-tests/compute/PlacementUpload.lean`, replaying the first page after all eight rows arrived acknowledges position one. During a separate solve, the planner calls Release and retries Finish. Both fail. Once the solve returns, Finish replays the answer and Release succeeds.

:::theorem "placement-upload-finish" (parent := "planner-rpc-implementation") (uses := "placement-upload-input, placement-upload-table") (lean := "Hydra.Scheduler.Grpc.Upload.Server.finishReply, Hydra.Scheduler.Grpc.Upload.Server.retained_exact, Hydra.Scheduler.Grpc.Upload.Server.Execution, Hydra.Scheduler.Grpc.Upload.Server.Confirmed, Hydra.Scheduler.Grpc.Upload.Server.Sent, Hydra.Scheduler.Grpc.Upload.Server.Sent.exact, Hydra.Scheduler.Grpc.Upload.Server.Confirmed.count, Hydra.Scheduler.Grpc.Upload.Server.paired_zero, Hydra.Scheduler.Grpc.Upload.Server.Confirmed.recovered, Hydra.Scheduler.Grpc.Upload.Client.run_confirmed, Hydra.Scheduler.Grpc.Upload.Server.release_alias")
`Finish` counts retained selection rows. Same-generation replay preserves header and outcome, including failure. Match received bytes to the original solve or its replay and require the generated acknowledgement to round trip through the checked decoder.

With {bpref "placement-upload-input"}[matched inputs], this gives the exact count. Zero occurs exactly when there are no reads, yielding the planner’s empty answer without selection decoding. Positive counts require matched reads and faithful decoding. Both projections agree with the ordered client session through its release attempt.

`Release` on a nonempty result can acknowledge exactly like an empty `Finish` for that snapshot. Substitution can suppress all reads when empty advice validates. The client discards the cleanup reply. Bytes alone identify neither method, invocation, generation nor cleanup success.
:::

:::theorem "placement-upload-receiving-refusal" (parent := "planner-rpc-implementation") (uses := "native-placement-routes, placement-upload-table") (lean := "Hydra.Scheduler.Grpc.Upload.Server.afterSweep, Hydra.Scheduler.Grpc.Upload.Server.afterRefusal, Hydra.Scheduler.Grpc.Upload.Server.finish_incomplete, Hydra.Scheduler.Grpc.Upload.Server.read_receiving")
Consider a single request within the listener’s byte limit whose fields and position decode successfully. At the registered handler’s mutex visit, the handle must still be receiving after the idle sweep. If the cursor falls short, even a `Finish` naming the declared count returns `FAILED_PRECONDITION`. A `Read` returns the same status even when every request has arrived. Both replies have empty bodies. The handler commits only the sweep and returns at the first unlock.

The cursor must come from the table. In the placement upload fixture, a prefix of nine requests receives the same acknowledgement before and after the tenth arrives. The first `Finish` at ten fails. After the last Append and a replay of the prefix, the same `Finish` succeeds. The fixture repeats the test at one hundred requests.
:::

:::theorem "placement-upload-finish-receipt" (parent := "planner-rpc-implementation") (uses := "placement-upload-finish, placement-upload-edit-receipts, native-placement-routes") (lean := "Hydra.Scheduler.Grpc.Upload.Server.FinishReceipt, Hydra.Scheduler.Grpc.Upload.Server.finish_receipt, Hydra.Scheduler.Grpc.Upload.Server.beforeEdit, Hydra.Scheduler.Grpc.Upload.Server.FinishReceipt.replay, Hydra.Scheduler.Grpc.Upload.Server.replay_count")
An OK invocation of the registered `Finish` handler identifies its table and the close it committed. Either close returned a stored success or the handler solved the closed pages and committed those output rows in a separate mutex visit. Other edits can intervene.

Start with a finished entry. Supply a serialized history to the actual table read at close, excluding successful reallocation of that handle. An OK retry must replay the same header and successful rows. It cannot replace a failure. Pair the decoded count with that invocation and require its generated acknowledgement to round trip. Zero then means exactly that the retained rows are empty.

The deployment still has to identify the same table across calls, establish the serialized history and match the delivered bytes to the invoked method. A retained entry alone does not establish which input reached the planner.
:::

:::theorem "placement-upload-reconnect" (parent := "planner-rpc-implementation") (uses := "placement-upload-finish-receipt, placement-upload-finish-fields, placement-upload-read-receipt, placement-upload-input, placement-upload-table, placement-upload-recovery, placement-upload-conversation") (lean := "Hydra.Scheduler.Grpc.Upload.Server.Listener, Hydra.Scheduler.Grpc.Upload.Server.Listener.invoked, Hydra.Scheduler.Grpc.Upload.Server.Link, Hydra.Scheduler.Grpc.Upload.Server.ReadReply, Hydra.Scheduler.Grpc.Upload.Server.Copies, Hydra.Scheduler.Grpc.Upload.Server.Copies.history, Hydra.Scheduler.Grpc.Upload.Server.Covers, Hydra.Scheduler.Grpc.Upload.Server.Covers.paired, Hydra.Scheduler.Grpc.Upload.Server.DeliveryPath, Hydra.Scheduler.Grpc.Upload.Server.ReceiptAt, Hydra.Scheduler.Grpc.Upload.Server.Following, Hydra.Scheduler.Grpc.Upload.Server.Exchange, Hydra.Scheduler.Grpc.Upload.Server.Computed, Hydra.Scheduler.Grpc.Upload.Server.Exchange.confirmed, Hydra.Scheduler.Grpc.Upload.Client.Registered, Hydra.Scheduler.Grpc.Upload.Client.planBefore_registered")
A successful native `planBefore` upload identifies its Finish call, OK status and trailer, bounded reply, decoded count, Read trace, reconstructed plan and cleanup attempt. The count in field four equals the number of selected rows.

Supply a matching Begin commit and ordered Append history on one registered table. Start the original successful Finish with that handle still receiving. Supply mutex order through publication, any retry and the Read copies, excluding reallocation of the handle. Pair the caller’s Finish and each accepted Read with the corresponding registered invocation. Require faithful request and reply decoding on those exchanges and selection decoding for nonempty results.

The original Finish closed the input, ran the planner on this snapshot and published its encoded rows. The caller received that acknowledgement directly or through a retained Finish with the same bytes. The planner returned exactly the reconstructed plan, including when zero rows suppressed all Reads. The same events give a service trace and role projections.

Call identity and serialized history are deployment evidence. The `planBefore` caller makes no retry after a lost Finish. This argument gives no persistence across listener replacement or receipt for Release.
:::

In `lean-tests/compute/PlacementUpload.lean`, the transport drops the first successful Finish response. A second registration with the same planner and policy refuses Finish and Read for the handle. An explicit retry on the original registration returns the byte-identical acknowledgement. Two pages reconstruct the plan after one solve. Release retires the handle.

In `lean-tests/compute/PlacementUpload.lean`, the registered handler reports one row on both `Finish` calls. The fixture deliberately delivers the successful `Release` reply in place of that count. The client returns empty advice without a `Read`. Its own cleanup attempt then finds the handle absent.

:::theorem "placement-upload-finish-retry" (parent := "planner-rpc-implementation") (uses := "placement-upload-reconnect, placement-upload-client") (lean := "Hydra.Scheduler.Grpc.Upload.planWithFinishRetryBefore, Hydra.Scheduler.Grpc.Upload.Client.retryFinish, Hydra.Scheduler.Grpc.Upload.Client.retryFinish_step, Hydra.Scheduler.Grpc.Upload.Client.FinishGap, Hydra.Scheduler.Grpc.Upload.Client.retryFinish_ok, Hydra.Scheduler.Grpc.Upload.Client.planWithFinishRetryBefore_registered")
The Lean caller can opt into `planWithFinishRetryBefore`. A transport error on Finish causes one more invocation with the same host, IPv4 address, limits, absolute deadline and encoded position. The second result is final for Finish. No other method gains a retry. The original `planBefore` still makes only one Finish attempt when it reaches that step.

On success, the final attempt supplies the Finish reply used for the {bpref "placement-upload-reconnect"}[registered exchange]. The caller’s logical session records one successful Finish. The IO evidence allows a preceding transport error. This error may occur before sending or after publication. The surviving deadline can expire before another connection opens.

A fixed address can lead to a replacement listener. The registered exchange still requires pairing the delivered attempt and all reads with one table and one live allocation. Equal handle and count fields cannot establish this pairing.
:::

The native `PlacementUpload.lean` fixture drops a published Finish reply, checks identical retry request and response bytes, then reads the original plan after one solve. A second registration holds the same snapshot with a different feasible answer. The fixture translates its handle at the test boundary to simulate a collision. Sending the same Finish there gives identical acknowledgement bytes, yet its Read supplies the other plan and passes validation. Separate cuts on both Finish attempts, a lost Read and a service refusal exercise the retry limit and cleanup attempt.

:::theorem "placement-upload-association" (parent := "planner-rpc-implementation") (uses := "placement-upload-session, placement-upload-begin, placement-upload-edit-receipts, placement-upload-input, placement-upload-reconnect") (lean := "Hydra.Scheduler.Grpc.Upload.Server.BeginCodec, Hydra.Scheduler.Grpc.Upload.Server.InputDelivery, Hydra.Scheduler.Grpc.Upload.Server.InputOrigin, Hydra.Scheduler.Grpc.Upload.Server.InputDelivery.origin, Hydra.Scheduler.Grpc.Upload.Server.InputOrigin.exchange, Hydra.Scheduler.Grpc.Upload.Client.planBefore_associated")
A successful native upload supplies an ordered partition before the proof assumes transport pairing. The session requires its concatenated pages to equal the entire request list in order.

Match Begin to a successful registered invocation on the exact request and returned bytes, with the listener’s reply limit within the native bound. Require faithful decoding of the outer header, its embedded snapshot and the issued acknowledgement. The handler’s reservation and random suffix identify the caller’s token. Its mutex edit installs an empty receiving entry with the original resources and request count, charged for the encoded header.

Match every acknowledged Append to a registered invocation on its exact page and reply. Supply the intervening mutex history without handle reallocation, starting at the table written by Begin and ending at the original Finish. Outer page decoding yields committed input edits, including successful retries. With faithful nested request decoding and the {bpref "placement-upload-reconnect"}[Finish and Read evidence], there is a registered solve on this listener for the exact snapshot and returned plan. This gives the service trace and projections for the caller’s events.

These premises supply call association. The proof does not identify a unique physical invocation from equal bytes.
:::

*Counterexample.* In `lean-tests/compute/PlacementUpload.lean`, two live allocations have the same snapshot ID and count. One has A occupied. Giving its genuine Begin response to the other caller selects B and releases the occupied allocation. The caller accepts this feasible plan even though first fit on its own snapshot selects A. The original handle still works. The handler refuses a changed fragment of equal size at the same offset and replays the original acknowledgement for an exact duplicate. The original allocation yields A.

:::theorem "placement-upload-first-fit" (parent := "planner-rpc-implementation") (uses := "placement-upload-association, placement-upload-finish-retry, snapshot-placement-service") (lean := "Hydra.Scheduler.Grpc.Upload.Client.Registered.first_fit")
For both native upload callers, the acknowledged input pages reproduce the caller’s ordered requests. The contiguous Read pages reproduce the returned selections in order. The plan passes the caller’s snapshot check. The trace preserves the interval from the last input acknowledgement to the successful Finish attempt. Only the retrying caller allows a transport failure there.

Assume the listener uses the scheduler’s first-fit planner. Supply the {bpref "placement-upload-association"}[Begin and Append receipts], the {bpref "placement-upload-reconnect"}[Finish and Read history] on that allocation, and the stated codec laws. The solver then ran on the original snapshot and published the rows encoding the returned plan. This establishes {bpref "snapshot-placement-service"}[first-fit delivery] and both session projections even when the successful Finish replayed a retained result.
:::

*Counterexample.* In the second `checkRetryRoute` case both listeners use first fit. Reversing the offers in one Append leaves the encoded Begin header unchanged. After translating the handle at the test boundary, the Finish acknowledgements agree byte for byte. The second listener’s Read passes the original caller’s snapshot check but selects B where the original first fit selects A.

Opposite request orders can yield identical acknowledgements. An earlier acknowledgement can mask conflicting replay and the wrong input. Retained outcomes require provenance. A lost `Begin` can consume capacity outside a successful session.

In `lean-tests/compute/PlacementUpload.lean`, two phase forecasts have identical `Begin` bytes and different offer charges. The handler rejects a conflicting `Append`. Forwarding that rejection ends the upload without a solve. The fixture then tests what happens if an earlier success receipt masks the rejection. Repeating `Finish` returns the same count after one solve of the earlier input. Its `Read` selects B, and the caller recovers B’s current charges. When B fits, the caller accepts it even though {bpref "snapshot-placement-service"}[first fit] on the current input selects A. When B exceeds the current limit, the caller rejects it. The fixture injects the receipt substitution directly.

:::theorem "placement-call-origin" (parent := "planner-rpc-implementation") (uses := "authority-call-exchange, native-placement-routes, placement-upload-association") (lean := "Hydra.Scheduler.Grpc.Upload.Server.CallKey, Hydra.Scheduler.Grpc.Upload.Server.Invocation, Hydra.Scheduler.Grpc.Upload.Server.Receipt, Hydra.Scheduler.Grpc.Upload.Server.CallLog, Hydra.Scheduler.Grpc.Upload.Server.CallLog.answers, Hydra.Scheduler.Grpc.Upload.Server.CallLog.Completed, Hydra.Scheduler.Grpc.Upload.Server.CallLog.completed_iff, Hydra.Scheduler.Grpc.Upload.Server.CallLog.stale, Hydra.Scheduler.Grpc.Upload.Server.CallLog.plan, Hydra.Scheduler.Grpc.Upload.Server.CallLog.link, Hydra.Scheduler.Grpc.Upload.Server.CallLog.associated")
For one unary request per owned connection, identify the listener registration and the connection within it. Record the handler visit and caller receipt separately. The projected exchange for that key, full method path and request bytes completes exactly when the log records the installed handler’s success and the matching return from that connection. A receipt attributed to another connection or registration rules out completion even when its bytes agree.

For a native Plan call on a listener with uploads enabled, this pairing and faithful codecs identify the planner invocation that produced the accepted plan. For one successful upload, supply the selected connection for each method and request, including the delivered Finish. Join the Begin and Append history to the computing Finish at its mutex visit. With the ordered input and page decoding premises, Begin and the delivered Finish then have distinct keys on one registration. The latter receipt encodes the number of published rows, including zero.

The log is independent evidence. The wire format supplies neither key. A method and request can recur across attempts, so each retry needs its own observation. The log alone cannot order mutex edits or exclude handle reuse.
:::

*Counterexample.* In `lean-tests/compute/PlacementUpload.lean`, two native Plan requests on fresh connections carry identical bytes. The planner returns one selection and then none. Forwarding each reply preserves those results. Substituting the first payload on the second connection makes the caller accept one selection twice. Both handlers ran successfully.

:::theorem "placement-upload-page-origins" (parent := "planner-rpc-implementation") (uses := "placement-call-origin, placement-upload-first-fit, placement-upload-finish-retry") (lean := "Hydra.Scheduler.Grpc.Upload.Server.CallLog.Pages, Hydra.Scheduler.Grpc.Upload.Server.CallLog.Pages.delivery, Hydra.Scheduler.Grpc.Upload.Server.CallLog.Pages.recorded, Hydra.Scheduler.Grpc.Upload.Server.CallLog.Owned, Hydra.Scheduler.Grpc.Upload.Server.CallLog.Owned.reject, Hydra.Scheduler.Grpc.Upload.Server.CallLog.Owned.disjoint, Hydra.Scheduler.Grpc.Upload.Server.CallLog.Input, Hydra.Scheduler.Grpc.Upload.Server.CallLog.Input.delivery, Hydra.Scheduler.Grpc.Upload.Server.CallLog.Input.throughFinish, Hydra.Scheduler.Grpc.Upload.Client.planWithFinishRetryBefore_logged")
For a successful native upload with one optional Finish retry, retain the ordered input partition, caller trace and any intervening Finish transport error. Supply the selected connection and observed receipt origin for Begin, each Append and the delivered Finish. Match each completed exchange to the registered handler and carry the table history of that generation through the gaps between edits.

The acknowledged input pages have strictly advancing offsets. Decoding the logged requests rules out reusing a connection key for two pages. The method paths distinguish Begin and Finish from those pages. Each receipt in this list came from its own selected key. Two such lists on different registrations are disjoint, even if IDs, handles and response bytes agree. A receipt from the other registration on the second page defeats this correspondence.

With the {bpref "placement-upload-first-fit"}[first-fit] listener, Finish and Read evidence and codec premises, the complete caller and service traces project the same exchange on the submitted snapshot. The key list stops at the delivered Finish. A failed attempt may have no dispatch. The {bpref "grpc-placement-session-refinement"}[physical association] of observations and the {bpref "placement-upload-release-attempt"}[cleanup outcome] still need independent evidence.
:::

In `lean-tests/compute/PlacementUpload.lean` two loopback listeners receive equal Begin bytes and the same first row. Reversing the offers on the second page changes first fit while leaving the other result feasible. Each listener issues its own handle. The fixture cuts the fourth connection before forwarding Finish to the registered method. It checks the exact retry on the fifth connection, one solve on each listener’s own input, then Read and Release on separate connections. Every connection uses stream one.

:::theorem "placement-upload-cleanup" (parent := "planner-rpc-implementation") (uses := "placement-upload-association, placement-upload-allocation, placement-upload-edit-receipts, placement-upload-receiving-refusal") (lean := "Hydra.Scheduler.Grpc.Upload.Client.run_after_exchange, Hydra.Scheduler.Grpc.Upload.Client.planBefore_returns, Hydra.Scheduler.Grpc.Upload.Client.planBefore_cleanup, Hydra.Scheduler.Grpc.Upload.Client.run_release_exception, Hydra.Scheduler.Grpc.Upload.Server.Removed, Hydra.Scheduler.Grpc.Upload.Server.Computed.removed, Hydra.Scheduler.Grpc.Upload.Server.Removed.stale, Hydra.Scheduler.Grpc.Upload.Server.Removed.finish_missing, Hydra.Scheduler.Grpc.Upload.Server.Removed.read_missing, Hydra.Scheduler.Grpc.Upload.Server.Removed.release_missing")
In Lean’s IO model, the native upload `planBefore` caller returns a plan or a typed error. Its unary adapter catches IO exceptions. Once Finish fits and Begin passes the client checks, the caller attempts Release for the checked handle and preserves the exchange result, even if Release reports a transport failure. This gives no wall-clock bound.

A replacement callback can throw during Release. In that case `Client.run` propagates the exception and hides the exchange result, whether it was a plan or an earlier error.

To establish removal, match the cleanup attempt to a successful registered Release on the same handle. Require faithful request decoding and a serialized history from the producing Finish to that edit on the same table without reallocation. The edit erases the exact published rows even if its reply is lost.

Carry that history without reallocation to the table read under the next handler’s lock. Use the {bpref "placement-upload-receiving-refusal"}[post-sweep table and unlock state] of that call. Other handles may have changed. For a single request within the byte limit that decodes to the removed handle, the registered Finish, Read and Release handlers return an empty body and `NOT_FOUND`. Each commits the idle sweep and unlocks. Finish stops before checking the extent or invoking the planner. A Read copied before removal can still arrive.
:::

In `lean-tests/compute/PlacementUpload.lean`, two live uploads share a header on a listener with two slots. Disconnecting immediately before or after the Release handler gives the same accepted plan. Before the edit, another Read succeeds and a third Begin finds no space. Once removal succeeds, the other handle completes. On separate owned connections, Read, Finish and Release on the removed handle fail, even for a Finish extent of `01`. Retrying Finish on the other handle returns the same acknowledgement with only two solves across both uploads. A new Begin then succeeds.

:::theorem "placement-upload-release-attempt" (parent := "planner-rpc-implementation") (uses := "placement-upload-cleanup, placement-call-origin, placement-upload-association, placement-upload-finish-retry, placement-upload-first-fit") (lean := "Hydra.Scheduler.Grpc.Upload.Server.ReleaseAttempt, Hydra.Scheduler.Grpc.Upload.Server.ReleaseLog, Hydra.Scheduler.Grpc.Upload.Server.CallLog.CleanupAt, Hydra.Scheduler.Grpc.Upload.Server.CallLog.CleanupResult, Hydra.Scheduler.Grpc.Upload.Server.CallLog.CleanupResult.origin, Hydra.Scheduler.Grpc.Upload.Server.release_fits, Hydra.Scheduler.Grpc.Upload.Server.Computed.cleanup, Hydra.Scheduler.Grpc.Upload.Client.release_transport, Hydra.Scheduler.Grpc.Upload.Client.Registered.cleanup")
For a successful native upload by `planBefore` or `planWithFinishRetryBefore`, retain the cleanup deadline, request, caller states and discarded result. A transport error identifies that owned Release call. Assume the native reply ceiling, the input and read correspondences, faithful codecs and the registered Finish history. This identifies the solve behind the caller’s plan and the two session projections.

Supply an independent cleanup log for the selected connection on that registration. Cover either a transport cut without a logged dispatch or a successful Release handler ordered after publication without reallocation. The delivered Finish and cleanup use distinct connections. A successful edit removes the exact encoded rows even if its reply is lost. Its acknowledgment fits the caller’s reply limit. A logged receipt must match both the registration and connection. A missing dispatch record alone supplies no removal evidence.
:::

:::proof "placement-upload-release-attempt"
Follow the acknowledged pages to the computing Finish and the delivered Finish, which may be a retry. Compare the method paths at the two connection keys. Follow the published rows through the intervening edits to the Release sweep and commit. Replacing the selected count by zero cannot enlarge the encoded acknowledgment.

The native fixture uploads one request with no available capacity. It discards the publishing Finish response. The retry and the successful Release have identical payloads. Cutting cleanup before its handler leaves Finish replayable. Cutting after the edit or allowing the reply through makes the next Finish report a missing handle. All three callers get empty advice after one solve.
:::

# Measuring and forecasting worker load
%%%
tag := "forecast-adapters"
%%%

:::group "forecast-implementation"
Worker measurements and forecasts
:::

## Measuring one execution

:::definition "evaluation-phase-source" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Evaluator.Usage.Execution, Hydra.Evaluator.ManagedIets.profileDescriptor, Hydra.Evaluator.ManagedIets.enabled, Hydra.Evaluator.PhaseTelemetry.source, Hydra.Usage.PhaseProfile.Kind, Hydra.Usage.PhaseProfile.validateAttribution, Hydra.Usage.PhaseProfile.RetainedProfile.validate")
`Hydra.Evaluator.Usage.Execution` identifies executions and `Hydra.Evaluator.ManagedIets.profileDescriptor` identifies managed policy independently of Linux adapters. `PortableImports.lean` checks transitive imports of profiles, telemetry and queue clients. Platform behavior needs separate tests.

The adapter binds journal authority, invocation, attempt and physical execution. The provider identifies meter incarnation, worker, work key, clock and scope. Execution, incarnation, worker, key and any scope’s provider and identity must be nonblank. Intervals retain work kind.

Missing readings, read errors or incarnation changes end sampling at the last complete interval. Wait errors propagate. Present nondecreasing counters give CPU deltas. Otherwise the increment remains unknown. End gauges supply memory and runnable demand, missing intervening bursts. Iets wall time and arena totals cannot reconstruct intervals.
:::

:::theorem "first-phase-reading-loss" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.PhaseAccounting.collect_first_unavailable")
Suppose the sample limit is positive and the source passes `validateAttribution`. If the first read fails, returns no reading or reports a different incarnation, the collector returns `sourceUnavailable` with no profile at the end of that read, for any wait action. The provider must still establish that its readings belong to the claimed physical execution.

`lean-tests/compute/PhaseSampler.lean` checks all three cases with a wait action that would throw. Two readings from the expected incarnation with advancing time and no counters still yield an interval with unavailable measurements. A read error after one complete interval preserves that interval.
:::

:::theorem "consecutive-phase-accounting" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.PhaseAccounting.Chain, Hydra.Usage.PhaseAccounting.Chain.append, Hydra.Usage.PhaseAccounting.Chain.comparable, Hydra.Usage.PhaseAccounting.exists_chain_iff, Hydra.Usage.PhaseAccounting.Chain.elapsed, Hydra.Usage.PhaseAccounting.Advances, Hydra.Usage.PhaseAccounting.cpuTotal, Hydra.Usage.PhaseAccounting.Chain.cpu_exact, Hydra.Usage.PhaseAccounting.Chain.cpu_delta, Hydra.Usage.PhaseAccounting.cpuTotal_append, Hydra.Usage.PhaseAccounting.Chain.cpu_gap")
A nonempty reading sequence forms a chain iff adjacent incarnations agree and clocks strictly advance. One reading yields no interval. Chains compose at a shared reading. Durations sum to elapsed time even across CPU gaps.

With consistent clocks and counters, CPU totals exist exactly for positive interval counts with present nondecreasing counters throughout. They equal the {bpref "scoped-cpu-accounting"}[endpoint delta] of any matching meter. Totals of nonempty segments add, propagating unknowns.
:::

:::definition "elapsed-phase-recording" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting, phase-measurement-source") (lean := "Hydra.Usage.PhaseRecording.collectFrom")
Managed collectors bind one occurrence to an elapsed source and reference event on one monotonic clock. The sampler records first-reading lag separately, rejects running clocks and stops at pre-event readings. A recording needs a complete interval. Evaluation uses a post-spawn marker, realization a service launch.
:::

:::theorem "phase-counter-gap" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting") (lean := "Hydra.Usage.PhaseAccounting.gap_not_zero, Hydra.Usage.PhaseAccounting.unequal_boundary")
At one-microsecond spacing, CPU readings `3,3,5` yield increments `0,2`. A missing middle reading gives two unknowns. A middle value of 2 yields unknown then 3. Only the first trace has a CPU total.

Timestamps alone cannot splice intervals. Deltas from `3→5` and `4→6` sum to 4 despite an endpoint difference of 3.
:::

:::theorem "native-phase-collection" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting, phase-counter-gap") (lean := "Hydra.Usage.PhaseAccounting.Lost, Hydra.Usage.PhaseAccounting.Polls, Hydra.Usage.PhaseAccounting.Collected, Hydra.Usage.PhaseAccounting.collected, Hydra.Usage.PhaseAccounting.Collected.span, Hydra.Usage.PhaseAccounting.Collected.charge, Hydra.Usage.PhaseAccounting.Collected.append_charge")
Every profile returned by `PhaseSampler.collect` comes from an initial read and ordered waits and reads with matching incarnation labels. The accepted intervals telescope in the source clock. Below the interval limit one last poll contributes no point. A missing, failed or replaced read ends the prefix. Only a matching incarnation can report a stalled or reversed clock.

For the supplied scope and execution, `cpuFor` returns the endpoint increase exactly when every successive pair has known nondecreasing counters. Retained chains from consecutive calls add at a shared complete reading. This statement concerns retained intervals. A final rejected observation may intervene.

`lean-tests/compute/PhaseSampler.lean` repeats the last reading at time 10 and observes a clock stall. Two calls share a meter label and have outer CPU counters 0 and 20. Repeating counter 10 at their boundary gives total 20. Restarting at 12 or 0 instead gives 18 or 30. A replacement at the same time ends observation as unavailable. A missing counter or reset leaves the total unknown even with a later measured zero.

Trust the provider for the meter epoch, clock, population and coverage of exited descendants. A reused label can hide replacement. Accounting for unobserved work and avoiding duplicate charges still require independent evidence.
:::

:::theorem "resumed-phase-charges" (parent := "forecast-implementation") (uses := "native-phase-collection, usage-history-conservation, usage-owner-attribution") (lean := "Hydra.Usage.PhaseRecording.Allocation, Hydra.Usage.PhaseRecording.Allocation.finish, Hydra.Usage.PhaseRecording.Allocation.Matches, Hydra.Usage.PhaseRecording.Allocation.Matches.identity, Hydra.Usage.PhaseRecording.Allocation.batch, Hydra.Usage.PhaseRecording.Allocation.resume, Hydra.Usage.PhaseRecording.Allocation.resume_iff, Hydra.Usage.PhaseRecording.Allocation.charges, Hydra.Usage.PhaseRecording.Allocation.initial, Hydra.Usage.PhaseRecording.Allocation.resume_totals, Hydra.Usage.PhaseAccounting.Collected.resumed_cpu")
Fix one elapsed meter stream, reference event and owner roster. Supply whole CPU microseconds per owner for each recording. The shares must sum to the measured CPU. Check scope, execution, incarnation, work kind, worker and workload key. Accept a repeat of the latest recording with unchanged roster shares or a successor starting exactly at the previous end.

Use the starting offset as the key within this stream. Rebuild the first allocation, ingest the second and repeat its delivery after a lost reply. With no expiration, each owner pays the two shares once. For two sampler chains sharing a full boundary reading and aligned to the same event, the roster total equals the endpoint CPU increase.
:::

:::proof "resumed-phase-charges"
The positive first duration distinguishes the offsets. Apply the window replay law and sum the two checked allocations. The sampler chains telescope at their common reading.

In `lean-tests/compute/PhaseSampler.lean`, CPU rises from 100 to 111 to 120. Split the increments as 4 and 7, then 7 and 2. Replaying the second recording after a JSON round trip leaves totals 11 and 9. A changed split fails against the new cursor but succeeds against the stale one. A reset from 111 to zero before the second segment can still give the same increment of 9.

The guard supplies no durable journal. Serialize cursor and charge updates, preserve the roster and allocation policy, and authenticate the event, common reading and meter epoch. An indistinguishable second physical occurrence would be counted as replay. Work outside the measured intervals still needs {bpref "usage-conservation"}[separate coverage].
:::

:::theorem "resumed-phase-history" (parent := "forecast-implementation") (uses := "resumed-phase-charges, usage-provider-partitions") (lean := "Hydra.Usage.PhaseRecording.Allocation.Applied, Hydra.Usage.PhaseRecording.Allocation.Applied.reconstruct, Hydra.Usage.PhaseRecording.Allocation.resume_gap, Hydra.Usage.PhaseRecording.Allocation.resume_unmeasured, Hydra.Usage.PhaseRecording.Allocation.stale_split")
Begin with a checked allocation. For each successful call to `resume`, retain the returned cursor and pass it to the next call. Keep one source, reference event and owner roster. Every finite history admits a table indexed by starting offset that recovers every returned allocation. Its half-open elapsed intervals partition the time from the first measured offset up to the last recorded end.

With no expiration, ingesting the returned batches from the initial cache using that table charges each listed owner once per distinct offset. The roster total equals the sum of the recorded CPU increments. A repeat of the latest recording with the same roster shares retains its cursor. A gap, missing scope or unavailable charge fails the check.
:::

:::proof "resumed-phase-history"
Positive durations put every earlier start strictly before the next new one. A new interval is disjoint from the covered prefix and meets its end. A replay adds no key. Reconstruct the window at cutoff zero and sum the checked shares by offset.

Two valid splits of one successor that differ on the roster both pass against a stale predecessor. After accepting the first, the second fails. These elapsed intervals say nothing about concurrent providers measuring the same processes. Physical coverage and durable recovery remain open under {bpref "usage-conservation"}[usage conservation].
:::

:::theorem "resumed-cpu-endpoints" (parent := "forecast-implementation") (uses := "resumed-phase-history, usage-profile-cpu") (lean := "Hydra.Usage.PhaseRecording.Allocation.Applied.endpoint_bill")
Fix one elapsed meter stream, reference event and owner roster. Keep the same execution, worker, kind, workload key, scope and incarnation across collector replacement. Start with a checked allocation and resume from the returned cursor after every accepted delivery. Use the unexpired cache.

For each returned allocation including the first, supply a sampler chain starting at the recorded offset from that event. Require its incarnation to match the citation and both endpoint counters to match one independently supplied meter for that incarnation and clock. After any finite history the sum of the roster’s cached charges equals the counter increase from the first offset to the last recorded end.
:::

:::proof "resumed-cpu-endpoints"
The profile check gives nondecreasing counters within each chain. The elapsed durations locate the final reading. Positive segment lengths give fresh offsets for contiguous successors. At each join the two observations have the same counter by the meter premise, so their increases add. A repeated latest allocation contributes no new offset.

In `lean-tests/compute/PhaseSampler.lean`, counters rise from 100 through 111 to 120. A replacement collector observes 120 to 135. After replay the owners pay 17 and 18 microseconds. Restarting the last segment at 107 and ending at 122 preserves all three increments and both bills. The outer increase is only 22. The two readings at the join cannot belong to the same counter history.

The check cannot establish an uninterrupted physical epoch from labels. Protect the event, readings, cursor and allocations across replacement. A new execution or meter needs a separate stream and {bpref "usage-provider-partitions"}[coverage of the physical work].
:::

:::definition "linux-phase-meter" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.SystemdTelemetry.Attachment, Hydra.Usage.SystemdTelemetry.Attachment.scope, Hydra.Usage.SystemdTelemetry.validInvocation, Hydra.Usage.SystemdTelemetry.attach, Hydra.Usage.SystemdTelemetry.attachPinned")
The Linux adapter checks systemd invocation and cgroup path against its attachment before and after reading cgroup v2 counters. It can require an independent invocation ID. Reuse of the path with a new invocation invalidates even increasing readings.

Descendant-inclusive readings give monotonic elapsed time, cumulative CPU and charged memory. Missing counters remain unknown and measured zeros survive. Runnable demand is absent. Attribution assumes a trusted manager and mount, fresh invocation IDs and stable cgroups.
:::

:::definition "managed-evaluation-phase-observer" (parent := "forecast-implementation") (uses := "elapsed-phase-recording, evaluation-phase-source, linux-phase-meter, consecutive-phase-accounting, detached-managed-evaluator-capture") (lean := "Hydra.Evaluator.ManagedIets.validNonce, Hydra.Evaluator.ManagedIets.commandUnit, Hydra.Evaluator.ManagedIets.Telemetry.Config, Hydra.Evaluator.ManagedIets.Telemetry.Config.check, Hydra.Evaluator.ManagedIets.Telemetry.Attachment, Hydra.Evaluator.ManagedIets.Detached.Authority.start, Hydra.Evaluator.ManagedIets.Detached.execute, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.execute, Hydra.Evaluator.ManagedIets.Telemetry.markStarted, Hydra.Evaluator.ManagedIets.Telemetry.observe")
Protected managed profiles can enable telemetry through the private capture handoff. Detached capture checks journal authority. Source binding stays unchanged. Replayed begins start no observer.

After spawning either producer, the helper can publish a private marker. The command supplies the invocation, attempt number and nonce. The service environment supplies the journal authority checked by detached capture and the systemd invocation ID. Capture derives the unit from the nonce and meters that invocation, including helper and descendants.

Managed capture opens each available counter once and rewinds the same handle for sequential readings. A missing handle leaves that metric unknown until reattachment. An optional absolute GNU `stat` path in `managedIets.telemetry.stat` enables an additional check. Capture reads the boot ID and the cgroup directory’s device and inode before and after opening the handles and around every sample. An unavailable or changed observation withholds the sample and stops this collection. A direct read can succeed again after restoration. With this option the scope identity appends `/@BOOT:DEVICE:INODE` to the relative cgroup path. Without it the scope retains just the path.

After opening the meter and before reading a counter, the observer publishes a binding as `<nonce>.meter.json` in the protected command directory. It uses an exclusive staging file and a hard link, then reads back the binding. A competing publication can cost an observation. A leftover staging file can block all attempts to publish a first binding. An existing binding must match even when the recording destination changes. An IO failure can stop observation without preventing evaluation.

One complete interval permits a recording with unit, profile, stop reason and `postSpawn` reference. `offsetUsec` counts marker-to-first-reading delay. Earlier work and the tail remain unknown. Meter loss or sample limits imply neither idleness nor release.

After processing the journal outcome, capture requests cancellation. Interrupted sampling may retain a prefix. Delivery and sealing need no samples. Timely shutdown requires responsive local storage and bounded manager and meter commands.
:::

:::theorem "managed-evaluation-marker-binding" (parent := "forecast-implementation") (uses := "managed-evaluation-phase-observer") (lean := "Hydra.Evaluator.ManagedIets.Telemetry.readMarker, Hydra.Evaluator.ManagedIets.Telemetry.readMarker_unique")
An accepted marker determines one execution identity, nonzero 32-digit lowercase hexadecimal manager invocation ID and timestamp. The observer checks the journal authority, invocation, attempt number and nonce before querying the manager. Keep helpers and observers matched. The new observer ignores legacy markers without the binding. Older observers omit the check.

`ManagedEvalJobs` uses the real helper and a simulated manager. Reusing a marker under another authority, invocation or attempt number gives no manager queries. A changed manager invocation stops attachment at the first query. The matching recording retains measured zero CPU and leaves runnable demand unknown. Trust the private handoff, environment and marker publication. Equal labels alone cannot distinguish a reused manager identity.
:::

:::theorem "managed-observer-retry" (parent := "forecast-implementation") (uses := "managed-evaluation-marker-binding, linux-phase-meter") (lean := "Hydra.Evaluator.ManagedIets.Telemetry.acceptsBinding, Hydra.Evaluator.ManagedIets.Telemetry.retry_binding")
Suppose two observers accept the same saved binding and each verifies its start marker. They agree on the journal execution, manager invocation, start timestamp, root path, profile, worker, work key, unit, relative cgroup path and optional epoch. The check compares the exact marker text and keeps the epoch separate from the path. A different monitoring tool may supply the same observation.

In `ManagedEvalJobs.lean` the simulated manager stops answering after one reading. No recording exists. Retrying observation under the same command directory rejects the replacement cgroup before sampling it. Removing the epoch check, changing the work key or rewriting the marker with extra whitespace also fails. Restoring the original directory and marker permits a new prefix in a fresh recording directory. This calls the observer directly. Replaying a journal begin does not restart sampling.
:::

:::theorem "managed-evaluation-phase-replay" (parent := "forecast-implementation") (uses := "managed-evaluation-marker-binding, consecutive-phase-accounting, evaluator-cgroup-usage") (lean := "Hydra.Evaluator.PhaseTelemetry.Target, Hydra.Evaluator.PhaseTelemetry.Target.accepts, Hydra.Evaluator.PhaseTelemetry.Target.identity, Hydra.Evaluator.PhaseTelemetry.Target.intervals, Hydra.Evaluator.PhaseTelemetry.Provider, Hydra.Evaluator.PhaseTelemetry.Provider.evidence, Hydra.Evaluator.PhaseTelemetry.Provider.attached, Hydra.Evaluator.ManagedIets.Telemetry.checked, Hydra.Evaluator.ManagedIets.Telemetry.checked_binding, Hydra.Usage.SystemdTelemetry.Attachment.epoch_eq, Hydra.Evaluator.ManagedIets.Telemetry.checked_epoch, Hydra.Evaluator.ManagedIets.Telemetry.attached, Hydra.Evaluator.ManagedIets.Telemetry.reread")
The detached observer keeps the first reading and the endpoint of each complete interval in `readings`. Before publishing it decodes the envelope and checks the unit, private marker, workload, execution, meter scope, elapsed clock and offset. Replaying consecutive readings must reproduce every point. Missing samples before a complete interval give no recording. A later loss leaves the complete prefix. The CPU total exists exactly for known, nondecreasing counters throughout that prefix.

Two readers accepting the same recording envelope at a fixed cgroup path must agree on the optional epoch. This includes agreement on whether the observer recorded one. Each reader must supply a target bound to its own meter scope.

Assume the provider independently attributes the marker to a launch and each endpoint to a producer. A worker, scope and meter incarnation must have one owner throughout the history, including replacement. Then every endpoint belongs to the marked launch. Rechecking the same marker and scope on that worker preserves ownership even when the two prefixes differ. Repeated observations can overlap. Their charges require reconciliation before addition.

In `ManagedEvalJobs.lean`, two equal CPU readings at increasing times produce a measured zero. Replacing one with an unavailable counter, repeating a timestamp, dropping an endpoint or changing the unit or invocation invalidates the original recording. The checks establish neither the stop reason nor the wall-clock completion time independently of the publisher.
:::

:::theorem "managed-usage-replay" (parent := "forecast-implementation") (uses := "managed-evaluation-phase-replay, usage-endpoint-conservation") (lean := "Hydra.Evaluator.ManagedIets.Telemetry.Segment, Hydra.Evaluator.ManagedIets.Telemetry.Snapshot, Hydra.Evaluator.ManagedIets.Telemetry.Segment.verify, Hydra.Evaluator.ManagedIets.Telemetry.Segment.reopen, Hydra.Evaluator.ManagedIets.Telemetry.Segment.reopened, Hydra.Evaluator.ManagedIets.Telemetry.Segment.verified, Hydra.Evaluator.ManagedIets.Telemetry.CpuBrackets, Hydra.Evaluator.ManagedIets.Telemetry.Segment.cpuWithin, Hydra.Evaluator.ManagedIets.Telemetry.Segment.cpuWithin_iff, Hydra.Evaluator.ManagedIets.Telemetry.Segment.cpuWithin_launch, Hydra.Evaluator.ManagedIets.Telemetry.history, Hydra.Evaluator.ManagedIets.Telemetry.agrees")
A caller retaining usage evidence supplies an independent execution, meter, first and last elapsed timestamps and charge timestamp per key. Each revision selects the owner and the exact marker and recording texts. Replay reads the nonce’s start marker in the private command directory and the nonce’s recording in the recording directory. A missing file raises an IO error. A changed text, mismatched execution or different interval withholds the observation.

An optional CPU check takes independent cumulative readings immediately before and after each endpoint, as in the Linux managed evaluator fixture. The four bounds must be nondecreasing. Every interval must have measured CPU and each absolute endpoint must lie inside its bracket. With {bpref "managed-evaluation-phase-replay"}[provider evidence] for the reopened readings, the total comes from one marked launch. It lies between the increase across the inner bounds and the increase across the outer bounds. Authenticate the bracket times and meter identity separately. A shift inside both brackets, a hidden reset between reads or work delegated outside the meter can escape this check.

For every live key, reopen the indexed texts successfully and match the endpoint counters to the same independent meter. If that meter’s increase equals physical CPU use for the segment, the checked readings satisfy the {bpref "usage-endpoint-conservation"}[counter condition]. The two file reads are separate. Protect both directories and authenticate the revision, owner and meter epoch independently.

In `ManagedEvalJobs.lean`, the original pair reopens after replaying a journal begin. Exact brackets accept a measured zero and reject a common shift of both counters, a missing or decreasing counter and a change of worker. Changing either timestamp or adding whitespace to either retained text fails the corresponding check. A synthetic correction from zero to five microseconds for another owner passes interval verification but cannot reopen against the original file. Under the revised index, replaying the old delivery after restart preserves the new bill.
:::

:::theorem "managed-report-sample" (parent := "forecast-implementation") (uses := "managed-usage-replay, managed-evaluator-completion-receipt, detached-managed-replay") (lean := "Hydra.Evaluator.ManagedIets.ExitClaim.JoinedRow, Hydra.Evaluator.ManagedIets.ExitClaim.reportSample, Hydra.Evaluator.ManagedIets.ExitClaim.sampled, Hydra.Evaluator.ManagedIets.ExitClaim.sampled_replay, Hydra.Evaluator.ManagedIets.ExitClaim.sampled_launch")
A caller auditing an accepted positive report can request its command’s retained phase sample. Supply the original ordinal and report bytes independently. The protected journal page must bind the exact attempt, source, row and joined unit. The command exit receipt must match the terminal report count and exit status. The checked execution uses the journal authority, attempt and command nonce. The reader then reopens both pinned texts for that segment.

At the same ordinal-zero read, a detached retry with valid operation tokens returns replay exactly for the original profile binding and token. A later read needs journal continuity. With the {bpref "managed-evaluation-phase-replay"}[provider evidence], all retained samples belong to one marked launch. Several reports can reference that launch. Counting its sample once per report would duplicate the charge.

In `ManagedEvalJobs.lean`, the metered command exits while the manager withholds confirmation. The sample exists but the lookup fails. After a confirmed join the original row succeeds on a reopened journal. Another ordinal, changed bytes and the successor’s source fail. A logical seal without a join still permits report delivery but cannot establish this association. No admission or settlement step requires a sample.

A wrapper can substitute a report without changing the count. Using that substituted row itself as the expected bytes would miss the substitution. Protect the producer stream and the retained history separately.
:::

:::theorem "managed-sample-origins" (parent := "forecast-implementation") (uses := "managed-report-sample, linux-phase-meter") (lean := "Hydra.Evaluator.ManagedIets.ExitClaim.auditAttachment, Hydra.Evaluator.ManagedIets.ExitClaim.auditAttachment_iff, Hydra.Evaluator.ManagedIets.ExitClaim.audited_sample, Hydra.Evaluator.ManagedIets.ExitClaim.omitted_replacement")
After a successful report lookup, audit that exact segment and its returned readings. Supply the admitted physical launch, historical meter attachment, expected epoch and possible producer histories independently. Each history identifies the producer of the start marker and of each retained reading, or reports missing provenance.

The optional audit succeeds exactly when the unit matches the joined command, the invocation and scope match the sample, the expected epoch is present and equal, and a nonempty list of histories unanimously identifies the admitted launch at the marker and every retained endpoint. Alternatives may disagree elsewhere. Missing provenance fails the audit. A known producer can still supply an unavailable CPU counter. A missing or decreasing counter prevents a CPU total.
:::

:::proof "managed-sample-origins"
The journal fixes the command nonce. Replay recovers the checked meter scope and a nonempty series of consecutive intervals. For each observation separately, require some listed history to agree with the actual producer observation there. Unanimity transfers to the actual marker and every endpoint even if different histories supply the witnesses.

Two histories can agree on the marker and all recorded values while attributing every reading to different launches. Removing the replacement history changes rejection to acceptance. Repeated labels, even the same boot, device and inode, cannot exclude that alternative. Supplying a replacement’s own scope, times, epoch and a fabricated constant history can also pass. The audit neither authenticates these inputs nor requires a service to be running during historical replay.
:::

:::theorem "managed-evaluation-sample-source" (parent := "forecast-implementation") (uses := "managed-report-sample, managed-observer-retry") (lean := "Hydra.Evaluator.ManagedIets.Telemetry.matchesSource, Hydra.Evaluator.ManagedIets.Telemetry.source_unique, Hydra.Evaluator.ManagedIets.Telemetry.readStart, Hydra.Evaluator.ManagedIets.Telemetry.observe_refused, Hydra.Evaluator.ManagedIets.ExitClaim.sampled_source, Hydra.Evaluator.ManagedIets.ExitClaim.sampled_origin")
Before assigning a meter to work or associating its readings with a report, require the same work identity at launch and at observation. If that evidence is unavailable, withhold attribution. Evaluation and release still use their own evidence.

On Linux the helper copies the issued command’s journal source into its private post-spawn marker. The detached observer compares the marker with the source passed to capture. A mismatch returns at the end of the marker read, before a manager query or the first meter binding. A successful report lookup also matches the reopened marker to the command and journal source. For attributed sources with valid operation tokens, one marker determines both the profile binding and the token.

Keep the marker and the meter binding private. Each retains a copy of the source as JSON byte values, including the operation token. A legacy marker without source bytes still permits interval replay. It cannot support a new attachment or report association.
:::

:::proof "managed-evaluation-sample-source"
In `ManagedEvalJobs.lean`, change only the operation while keeping the profile, authority, attempt, nonce and manager invocation fixed. Before any binding exists, relying on a later comparison with that binding would let the wrong observer claim the meter. The observer makes no query and writes no binding or recording. Omitting the source or adding 256 to every byte also fails.

After a joined report, substitute the successor’s source in both the marker file and the caller’s snapshot. The interval still reopens, but the original report lookup rejects it. Restoring the marker recovers the association.
:::

:::theorem "managed-cpu-series" (parent := "forecast-implementation") (uses := "managed-usage-replay, managed-evaluation-sample-source, managed-observer-retry") (lean := "Hydra.Evaluator.ManagedIets.Telemetry.CpuBand, Hydra.Evaluator.ManagedIets.Telemetry.CpuTrace, Hydra.Evaluator.ManagedIets.Telemetry.CpuBand.Contains, Hydra.Evaluator.ManagedIets.Telemetry.CpuBand.Before, Hydra.Evaluator.ManagedIets.Telemetry.CpuBand.Bounds, Hydra.Evaluator.ManagedIets.Telemetry.CpuBand.intervals, Hydra.Evaluator.ManagedIets.Telemetry.CpuTrace.Bound, Hydra.Evaluator.ManagedIets.Telemetry.Segment.auditCpu, Hydra.Evaluator.ManagedIets.Telemetry.Segment.reopenCpu, Hydra.Evaluator.ManagedIets.Telemetry.Segment.audited, Hydra.Evaluator.ManagedIets.Telemetry.Segment.reopenedCpu, Hydra.Evaluator.ManagedIets.Telemetry.CpuTrace.Observed, Hydra.Evaluator.ManagedIets.Telemetry.Segment.audited_launch")
A second reader can bracket every retained reading with two observations of the same meter. Use monotonic timestamps and cumulative CPU in microseconds. Retain those pairs in acquisition order with the command’s exact meter binding. The optional audit requires a configured epoch check and an epoch on the supplied attachment. It checks the authorized journal source against the marker and compares the binding with the supplied profile, worker, work key, root, unit, invocation, cgroup and epoch. Reopening must recover the marker, recording and meter binding in three separate reads.

Every sample must lie within its own pair on both coordinates. Consecutive pairs must be ordered on both coordinates. Each retained interval then has a duration and CPU increment between the respective inner and outer differences. CPU sums to the final counter minus the first. Suppose the provider attributes the marker to a launch owning this worker, scope and incarnation. If the provider attributes each observer’s readings independently to owners of that same combination and ownership is unique, all readings belong to the marked launch.
:::

:::proof "managed-cpu-series"
Match the bands and readings in order, consuming one pair of neighboring bands at each step of the sampler chain. Apply the interval equations and subtract the opposing bounds. The chain shares one middle reading across adjacent intervals. Apply provider uniqueness to each independent observation.

In `ManagedEvalJobs.lean`, a second pinned reader brackets the sampler on a simulated cgroup. Counters 71, 73 and 76 give charges 2 and 3. Replacing 73 by 75 and recomputing both points preserves the endpoint check and total of 5. The complete check rejects that change, a missing middle counter, crossed or missing bands, an unrelated binding valid for another profile, a path-only attachment and a replacement directory.

The caller must authenticate the source and policy, the pin and exact recording revision, the acquisition order and uninterrupted meter. The saved binding alone cannot distinguish repeated observation attempts. Clock stamps follow counter reads. The bounds do not locate every CPU increment in physical time. A stopped prefix can still pass. Do not sum the same prefix under different keys. The {ref "managed-iets-recording-check"}[Linux guest extension] uses the manager query before and after each sample to obtain neighboring monotonic times and CPU counters. It compares the meter epoch with the live command directory and retained binding.
:::

:::theorem "managed-meter-opening" (parent := "forecast-implementation") (uses := "linux-phase-meter, managed-observer-retry, managed-evaluation-sample-source") (lean := "Hydra.Usage.SystemdTelemetry.UnitObservation, Hydra.Usage.SystemdTelemetry.observeUnit, Hydra.Usage.SystemdTelemetry.directoryEpoch, Hydra.Usage.SystemdTelemetry.openCounters, Hydra.Usage.SystemdTelemetry.pinned, Hydra.Usage.SystemdTelemetry.manager_changed, Hydra.Evaluator.ManagedIets.Telemetry.observe_unattached")
Before retaining a first meter binding, check the service invocation and cgroup on both sides of the counter opens. A successful pinned attachment has two matching manager observations for the requested unit and expected invocation. Between them, the adapter inspects the directory, tries to open both counters, then inspects the directory again. With an epoch check configured, both inspections returned the same nonempty epoch. Either counter may be unavailable.

Even when the epoch agrees, a changed invocation, changed group or unavailable closing query refuses attachment. Given the matching source and start marker, the managed observer then returns at that same point, before publishing a binding or recording. The observations can miss a change followed by restoration between checks or a change after the last query.
:::

:::proof "managed-meter-opening"
In `ManagedEvalJobs.lean`, the simulated manager changes only its second answer. It supplies another invocation, moves the same unit to another slice, or fails. With and without directory identity checks, each case stops at the second query with no first binding. Checking the manager only at the first sample would already have saved a binding. A retry on the same marker with stable manager answers can still retain the original binding before observation loss.
:::

:::theorem "managed-evaluation-phase-attachment" (parent := "forecast-implementation") (uses := "managed-evaluation-phase-replay, managed-report-sample, managed-sample-origins, managed-observer-retry, managed-evaluation-sample-source, managed-cpu-series, managed-meter-opening") (tags := "open-obligation")
*Open obligation.* Establish the physical premises of {bpref "managed-evaluation-phase-replay"}[checked interval replay] across restarts. A journal begin can precede spawn failure. An earlier producer can survive evaluator restart. In `ManagedEvalJobs.lean` a replacement directory presents the same invocation and path with CPU increasing from 71 to 106. The pinned handles alone still read 71. The additional directory check stops the original reader. The replacement reader sees 106 under a different scope. Neither its scope nor a path-only scope reopens the original interval. Historical replay under the original scope still works without consulting the current service.

In the {ref "managed-iets-recording-check"}[Linux guest], replacing the evaluator listener after the first report preserved the capture owner, Iets process, command cgroup and original grant. After only the fixture’s detached descendant remained in the group, another listener replacement preserved the same charge. The guest observed release after the group drained. This run kept the same manager and protected histories throughout.

At `43e26acc6`, the {ref "managed-iets-recording-check"}[extended Linux check] audited 24 intervals while the first report was visible, the journal was open and the original grant remained charged. Independent reads bracketed a sample before listener replacement and another after replacement and the CPU burst. The driver observed the same detached capture process, command invocation and meter epoch at the checked points. The audit covers the recorded prefix.

Justify continuity between {bpref "managed-meter-opening"}[the two manager observations], binding publication and later samples. Protect the command directory and retain the {bpref "managed-observer-retry"}[first meter binding] across observer retries. Absence permits first attachment, so deletion, rollback or a legacy capture without the file can admit another meter. The hard link alone gives no power-loss guarantee. Historical replay still uses independently pinned evidence. Keep an independent record of the original scope, epoch and admission. Justify coverage of the actual producers for the {bpref "managed-sample-origins"}[optional audit]. Attribute the {bpref "managed-cpu-series"}[per-reading audit] brackets independently to their actual time, invocation and uninterrupted meter epoch. Checks can miss replacement before attachment, a swap reversed between observations or reuse of an inode on the same device and boot. A matching directory alone cannot establish who opened or used it.

Protect the marker and recording and establish manager identity, cgroup membership and clock and counter semantics. Linux reads CPU, memory and the timestamp sequentially. Work delegated outside the service, including Nix daemon builds, needs separate accounting.
:::

:::definition "managed-realization-cgroup-telemetry" (parent := "forecast-implementation") (uses := "elapsed-phase-recording, linux-phase-meter, phase-forecast-feed, managed-worker-recovery") (lean := "Hydra.Agent.ExecutionBoundary.Boundary.observesUnjoinedAdmission, Hydra.Agent.NixExecutionBoundary.buildUnitName, Hydra.Agent.RealizationTelemetry.Target.openAdmitted, Hydra.Agent.RealizationTelemetry.openSystemd, Hydra.Agent.RealizationTelemetry.collectRecording")
Before join, an external observer checks the admitted assignment, derives the build unit from its occurrence and pins the first observed invocation. The launcher and collector share the module that names the executor and build units. `hydra-phase-collect CONFIG` emits profiles identifying occurrence and invocation without offsets.

`--recording` requires positive `ExecMainStartTimestampMonotonic` for that invocation, distinct invocations per start, a shared monotonic clock and a complete interval. Service main-process `launch` can precede Nix. The {bpref "aligned-recording-forecast"}[recording] includes unit, first-reading lag and stop reason. Both tails remain unmeasured. Missing start or interval fails without output.
:::

:::theorem "pinned-realization-recording" (parent := "forecast-implementation") (uses := "managed-realization-cgroup-telemetry, managed-meter-opening") (lean := "Hydra.Agent.RealizationTelemetry.Target.openAdmitted_exact, Hydra.Agent.RealizationTelemetry.Pin, Hydra.Agent.RealizationTelemetry.Pin.complete, Hydra.Agent.RealizationTelemetry.Pin.collect, Hydra.Agent.RealizationTelemetry.Pin.collect_exact")
An admitted target requires the original unjoined grant lookup and uses its occurrence to name the build unit. In pinned mode, a successful recording comes from an attachment on that unit with the expected invocation, a directory epoch and the requested scope. The two manager queries bracketing collection returned the configured main-process start for that invocation. The profile retains the target execution, worker and work key, matching scope and invocation, realization kind and elapsed clock. It reaches the positive requested interval count with a CPU charge on every interval. A measured zero qualifies. An unavailable counter or a surviving shorter prefix does not.

The operator preserves the independent launch evidence across retries. This check relies on honest manager replies, boot identity, directory statistics, counters, a common monotonic clock and a sequential reader. Inode reuse and changes hidden between observations can escape detection. The recording stores the offset from launch. Keep the witnessed start separately to recover absolute times. A complete sampling window gives neither the unobserved tails nor an owner allocation.
:::

:::proof "pinned-realization-recording"
In `RealizationTelemetry.lean`, the manager retains one invocation and path as the directory changes between readings of 70 and 165 microseconds. The unpinned command reports an apparent increase of 95. The pinned command rejects the replacement, a retry on the new directory and replacement after one good interval. With the original directory restored, charges of 3 and 0 survive. A changed start, a missing counter or a decrease prevents output. This exercises the adapter with fixture files.
:::

:::theorem "pinned-realization-cpu" (parent := "forecast-implementation") (uses := "native-phase-collection, pinned-realization-recording, recording-selection") (lean := "Hydra.Usage.PhaseAccounting.Recorded, Hydra.Usage.PhaseAccounting.recorded, Hydra.Usage.PhaseAccounting.Recorded.cpu, Hydra.Usage.PhaseAccounting.split_total, Hydra.Agent.RealizationTelemetry.Pin.collect_cpu")
For one successful pinned build recording, the CPU microseconds returned by `cpuFor` for the target occurrence, worker, work key and scope equal the meter increase from the first retained reading to the last. Every reading comes from the attached source at or after the checked launch. The interval durations sum to the elapsed time between those readings. Splitting the points into any two nonempty consecutive parts preserves the sum of their charges.

If the scheduler selects that recording from history, its selection identifies the same execution and invocation. Passing the selection’s metadata to `cpuFor` at the pinned scope gives the same measured charge. This requires the original recording to reach the history intact. The charge measures the cgroup over this window. It does not establish owner shares, cover time before the first reading or after the last, or justify adding separate recordings that could overlap.
:::

:::proof "pinned-realization-cpu"
Follow the recorder’s offset bookkeeping back to the source read. Recover the chronological polls from the sampler and use the known CPU increments to relate the two counter endpoints. The selection check preserves the metadata used by `cpuFor`. In `lean-tests/compute/RealizationTelemetry.lean` the observed increments of 3 and 0 microseconds give 3 in total. Reusing the same points under another worker, work key, occurrence or scope fails the charge check. Changing only the invocation preserves the numeric charge but fails selection under the original citation. Duplicating the citation makes selection ambiguous.
:::

:::theorem "meter-population-cpu" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting, usage-provider-partitions, usage-owner-attribution") (lean := "Hydra.Usage.PhaseRecording.CpuWindow, Hydra.Usage.PhaseRecording.CpuWindow.charge, Hydra.Usage.PhaseRecording.CpuWindow.charge_iff, Hydra.Usage.PhaseRecording.CpuWindow.total, Hydra.Usage.PhaseRecording.CpuWindow.total_iff, Hydra.Usage.PhaseRecording.CpuWindow.reconcile, Hydra.Usage.PhaseRecording.CpuWindow.omit_zero")
Fix an occurrence, worker, work key, kind and elapsed interval from a reference event. Supply the expected incarnations and their meter scopes independently of the readings. A CPU total requires a nonempty roster and one valid recording per member spanning exactly that interval. Sampling cadences may differ.

For consecutive readings each member contributes its endpoint increase exactly when the metadata and span match and every adjacent pair has known nondecreasing counters. With faithful CPU measurements and a disjoint cover of the physical increments, every complete roster yields the same total for that work. This comparison determines neither owner shares nor the timing of bursts.
:::

:::proof "meter-population-cpu"
Sum the checked increments over the roster and apply the partition law. Removing a member’s recording after measuring zero loses the total even if every other reading survives. Counting both a process and its enclosing group can double its charge. Omitting departed members from the roster can hide work entirely.

The provider must bind readings to the cited incarnation, meter epoch and common event. A ten-microsecond interval with a CPU increase of two can come from clocks 50 and 60 on a different process. The points alone cannot establish the claimed offset. A retired child with only a short prefix needs independent coverage for the requested window. The comparison supplies no conversion between physical footprint and charged memory.
:::

:::definition "macos-process-meter" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.Darwin.Timebase, Hydra.Usage.Darwin.source, Hydra.Usage.Darwin.reading")
A supervisor supplies its child handle, start token and Mach timebase factors obtained independently of the helper on this boot. Each read checks for observed exit around a trusted libproc helper. A single `RUSAGE_INFO_V0` result must match the start token and carry no exit time. Exit can race the last observation.

For this process only, convert cumulative user and system ticks to microseconds using the Mach timebase. Sample physical footprint in bytes and leave runnable demand absent. The elapsed clock reads Mach uptime immediately after the kernel query. It includes process pauses and excludes system sleep.

The {ref "check-darwin-telemetry"}[native check and replay] exercise a supervised child, a mismatched token, a CPU interval, a departed grandchild and child exit. Cross-compilation alone leaves these runtime checks open.
:::

:::theorem "macos-process-reading" (parent := "forecast-implementation") (uses := "macos-process-meter, consecutive-phase-accounting") (lean := "Hydra.Usage.Darwin.checkedReading, Hydra.Usage.Darwin.checkedReading_iff, Hydra.Usage.Darwin.cpu_conversion")
The final read check accepts exactly a successful helper with no observed child exit and seven parsed numbers matching the positive birth token, an observation at or after birth and the exact positive numerator and denominator supplied at attachment. Even valid output is discarded after an observed exit. The check cannot detect exit after the last poll.

For nondecreasing combined CPU ticks on a common timebase, subtracting the two converted counters gives the rounded-down increase plus one microsecond exactly when the fractional parts of the initial count and increase sum to at least one. The check pins both factors for one attachment. The provider must still establish their accuracy and continuity across attachments.
:::

:::proof "macos-process-reading"
Split the helper result and decoded fields, then apply natural number division to the initial count plus the increment. With 24 ticks per microsecond, a rise from 71 to 72 carries one microsecond. A drop from 72 to 71 makes CPU unavailable. A drop from 73 to 72 disappears in conversion and supplies a measured zero at the sampler boundary.

At 125/3 nanoseconds per tick, 72 CPU ticks represent three microseconds. Changing the factors to 250/3 would charge three more microseconds for an unchanged counter. The check rejects that reading and also rejects a different encoding of the same ratio, 250/6.

The portable cases in `lean-tests/compute/DarwinProcessTelemetry.lean` exercise these pairs, a changed timebase, stalled converted clock, failed helper, changed birth token and observed exit. They leave the physical child and libproc checks open.
:::

:::theorem "macos-supervised-read" (parent := "forecast-implementation") (uses := "macos-process-reading") (lean := "Hydra.Usage.Darwin.source_metadata, Hydra.Usage.Darwin.source_read_iff, Hydra.Usage.Darwin.source_read_exited")
The realization source preserves the supplied execution, worker and work key. Its elapsed process scope records physical footprint and uses the same occurrence, PID and expected birth token as its incarnation.

A read returns a sample exactly when the helper path is absolute, two polls of the same child report no exit, and between them the helper succeeds with that child’s PID as its only argument and output that decodes to the sample. An exit reported on the first poll ends the read at that poll’s state.
:::

:::proof "macos-supervised-read"
Follow the IO states through the first poll, helper and final poll. Split the path and exit checks and apply the decoder condition. If a PID is reused with a different birth token, even two polls reporting no exit cannot make the replacement’s output pass.

The native fixture reads again after waiting for the child. The proof depends on what the polls report. It leaves the runtime’s behavior after waiting, the helper’s fidelity and the supervisor’s independent acquisition of the initial token and timebase to the provider. A caller can still supply an unrelated execution or account for only one member of a larger build.
:::

:::theorem "recorded-endpoint-gauges" (parent := "forecast-implementation") (uses := "native-phase-collection, aligned-recording-forecast, macos-process-reading, linux-phase-meter") (lean := "Hydra.Usage.PhaseAccounting.Collected.gauges, Hydra.Scheduler.RecordingForecast.Offer.recorded_points")
For each point in a collected profile, the accepted reading at the corresponding right endpoint supplies both runnable demand and memory. Its source returned that incarnation and those optional gauges. The initial reading and a discarded poll cannot fill a gap.

Use those points unchanged in an aligned recording. At a valid slot on the offered worker, every successful charge comes from an overlapping point and every overlapping point supplies that metric. Even a zero needs a measurement. This implication excludes the zeros assigned on other workers.
:::

:::proof "recorded-endpoint-gauges"
Follow the same index through the chain of intervals and the sampler’s polls. Invert the local series projection and use the maximum over overlapping points. Both the supervised process and cgroup readers leave runnable demand absent, so neither supplies a local runnable charge. Process footprint and group charges also have different populations and byte accounting.

In `RecordingForecast.lean`, synthetic process and group sources each produce two intervals before a replacement. Equal CPU increments and byte readings give equal values on their respective grids. Swapping the populations or substituting charged bytes for footprint fails. A third source measures runnable zero only at the second endpoint. The second slot accepts zero, while a slot spanning both intervals lacks a measurement.

The source is the one passed to the sampler. An elapsed recording wraps its reader to check the event offset. The provider must justify that event, physical identity and gauge semantics.
:::

:::theorem "macos-realization-telemetry" (parent := "forecast-implementation") (uses := "recorded-endpoint-gauges, macos-supervised-read, meter-population-cpu, phase-forecast-feed") (tags := "open-obligation")
*Open obligation.* Establish the supervisor’s launch binding to the admitted execution and retire the source with that child across retries and restarts. The process meter excludes descendants and delegated builds. Missing members invalidate unaccounted population readings. Population CPU must include departed members. Terminal `wait4` totals and largest-process RSS cannot substitute for live metrics. Tribuchet illustrates reaped usage and owned-UID sampling. [Reaped usage](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/rusage.rs#L1-L24) [Footprint sample](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/darwin.rs#L143-L171)
:::

## Projecting historical demand

:::theorem "phase-forecast-guard" (parent := "forecast-implementation") (lean := "Hydra.Scheduler.ForecastGuard, Hydra.Scheduler.ForecastGuard.validate, Hydra.Scheduler.ForecastGuard.parse, Hydra.Scheduler.ForecastGuard.accepts, Hydra.Scheduler.ForecastGuard.acceptsAt?, Hydra.Scheduler.ForecastGuard.accepts_expiring_iff")
With `validUntilMs`, the guard accepts exactly when both origin and clock reading exist, `originMs ≤ now < validUntilMs` in Unix milliseconds and any supplied `snapshotId` is nonblank and matches the parent exactly.

Without expiry only the optional identity check applies. Grid extent cannot bound age. Queue ID `1/0/0` can recur after restart with different holds. Even equal snapshots can hide changed descriptors, so stale advice can affect both captures. The controller recovers current calls. {bpref "scoped-load-observation"}[Live comparison] exposes them to local policy.
:::

:::definition "phase-forecast-feed" (parent := "forecast-implementation") (uses := "phase-advice-preserves-hard-plan, conservative-phase-envelope, phase-measurement-source, evaluation-phase-source, phase-forecast-guard") (lean := "Hydra.Scheduler.ForecastGuard.fields, Hydra.Usage.PhaseProfile.Kind.fromObject, Hydra.Scheduler.PhaseTelemetry.Measurement, Hydra.Scheduler.PhaseTelemetry.Offer, Hydra.Scheduler.PhaseTelemetry.readTribuchet, Hydra.Scheduler.PhaseTelemetry.project, Hydra.Scheduler.PhaseTelemetry.generate, Hydra.Scheduler.PhaseTelemetry.Report.forecast")
For bare profiles without offsets, each offer needs a unique kind and citation match on incarnation, worker, work key and recording time. Otherwise it lacks charges. The adapter records acquisition time. Collectors may compact with `phase-profile` before reporting. Reference events enable {bpref "aligned-recording-forecast"}[aligned projection].

`PhaseTelemetry.generate` acquires profiles from native files or an archive. `PhaseTelemetry.project` consumes acquired profiles. Recording coverage checks the resulting grid against retained dimensions. Projection and coverage need no database.

Both profile and offer require `"kind":"evaluation"` for evaluation. Missing kind defaults to realization. Null and unknown kinds fail decoding. Archives contain realizations only.

The Tribuchet importer requires an unambiguous successful build join matching ID, time, key and worker. The report keeps result row, acquisition time and any per-offer population and memory assumptions. Archives lack physical `RunId`, scope and launch or recovery evidence. [Archive schema](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record.rs#L35-L74) [Record writer](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L181-L198)

Each worker slot takes the maximum across overlapping phases for the chosen metric (interval mean CPU, sampled runnable demand or sampled memory bytes). Tribuchet running time excludes freezes. Linux measures elapsed time. Subsample bursts and outside work remain unknown. Archive runnable and memory zeros mean unknown. Native and `phase-profile` formats preserve measured zeros. [Tribuchet sampling and compaction](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/profile.rs#L6-L39)

Bare projections start at slot zero on the historical worker. Removing offsets can shift load earlier. Clock, population and memory basis (charged or physical footprint) must agree with the grid and series, including holds and limits, regardless of provider. Reports retain attribution, duration, clock and scope. Missing metadata, including legacy omissions, and incompatible declarations receive separate diagnostics and exclude affected offers. Clock conversion and calibration remain open.

The generator validates and copies `grid.originMs` and optional restrictions, rejecting duplicate top-level origin. Expired reports can be regenerated. `PhaseTelemetry.project` alone imposes no restrictions.

`PhaseTelemetry.Report.forecast` checks identity and time at conversion. Rejection or missing required time disables charges. Reconvert per use because the result has no clock.

Unknown holds disable the whole bare forecast. Offers preserve worker and kind. Callers choose history and supply current baselines.
:::

:::theorem "phase-forecast-rejection" (parent := "forecast-implementation") (uses := "phase-forecast-feed, phase-advice-effect") (lean := "Hydra.Scheduler.PhaseTelemetry.Report.forecastGuard, Hydra.Scheduler.PhaseAdvice.prepare_empty_dimensions, Hydra.Scheduler.PhaseTelemetry.Report.prepare_rejected")
Given a valid first plan, guard rejection at conversion yields no dimensions and no comparison snapshot. For every second reply `finishObserved` preserves that plan with `unavailable`. The {bpref "phase-advice-effect"}[reporting rule] suppresses effects on empty selections.
:::

## Aligning partial recordings

:::theorem "recording-selection" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.PhaseRecording.Reference, Hydra.Usage.PhaseRecording.Recording, Hydra.Usage.PhaseRecording.Recording.validate, Hydra.Usage.PhaseRecording.Selection, Hydra.Usage.PhaseRecording.Selection.check, Hydra.Usage.PhaseRecording.Selection.check_ok_iff, Hydra.Usage.PhaseRecording.Selection.select, Hydra.Usage.PhaseRecording.select_ok_iff, Hydra.Usage.PhaseRecording.select_perm, Hydra.Scheduler.RecordingForecast.duplicate_rejected")
A recording requires explicit kind, scope, elapsed clock and nonempty positive-duration intervals. It records stop reason and lag from launch or the {bpref "managed-evaluation-phase-observer"}[post-spawn marker].

Require exactly one citation match before filtering. Selection then succeeds exactly when that recording validates, matches execution, worker, workload key, kind and reference, and satisfies `recording time ≤ cutMs ≤ recording time + maxAgeMs`. First readings may be older. Permuting history preserves results and refusal reasons.
:::

:::theorem "measured-slot-projection" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting") (lean := "Hydra.Usage.PhaseAlignment.Overlaps, Hydra.Usage.PhaseAlignment.estimate, Hydra.Usage.PhaseAlignment.estimate_eq_some_iff")
Consecutive intervals at the supplied offset and all slots are half-open. Estimate `v` exists exactly for a fully covered positive-width slot, positive durations and known overlapping values bounded by `v` with equality somewhere. Boundary contact alone contributes nothing.

The bound excludes unsampled peaks and future demand.
:::

:::theorem "sampled-slot-peak" (parent := "forecast-implementation") (uses := "measured-slot-projection, aligned-memory-samples") (lean := "Hydra.Usage.PhaseProjection.samples, Hydra.Usage.PhaseProjection.mem_samples, Hydra.Usage.PhaseProjection.estimate_eq_observeSampledPeak")
For full positive coverage, the sampled peak counts equal overlapping points once. Any missing value invalidates it. A crossing interval contributes to both slots even if its final gauge falls outside the first.
:::

:::theorem "uniform-slot-sweep" (parent := "forecast-implementation") (uses := "measured-slot-projection") (lean := "Hydra.Usage.PhaseAlignment.sweep, Hydra.Usage.PhaseAlignment.sweep_eq_map")
Discarding intervals ending by each slot’s right edge gives exactly the independent estimates at `i * width` with the same offset, including unknowns. Zero width or any zero duration invalidates every slot.
:::

:::theorem "common-forecast-support" (parent := "forecast-implementation") (uses := "measured-slot-projection") (lean := "Hydra.Scheduler.CommonDimensions.Dimension, Hydra.Scheduler.CommonDimensions.Row, Hydra.Scheduler.CommonDimensions.Supported, Hydra.Scheduler.CommonDimensions.keep, Hydra.Scheduler.CommonDimensions.mem_keep_iff, Hydra.Scheduler.CommonDimensions.peer_kept, Hydra.Scheduler.CommonDimensions.keep_strict, Hydra.Scheduler.CommonDimensions.project?, Hydra.Scheduler.CommonDimensions.project_keep, Hydra.Scheduler.CommonDimensions.project_exact")
Rows represent alternatives, columns worker and measurement key. Support requires known held load and every row value. Given correct shape, a column survives iff its worker is offered and every offered worker supports its key. Repeated workers are allowed. Surviving indices increase strictly.

Each projected row and baseline contains exactly the corresponding known values in order, even for zero columns.

Callers ensure distinct worker-key pairs and consistent key meanings.
:::

:::definition "aligned-recording-forecast" (parent := "forecast-implementation") (uses := "recording-selection, uniform-slot-sweep, common-forecast-support, phase-forecast-feed") (lean := "Hydra.Scheduler.RecordingForecast.Config, Hydra.Scheduler.RecordingForecast.Offer, Hydra.Scheduler.RecordingForecast.Alignment, Hydra.Scheduler.RecordingForecast.Report, Hydra.Scheduler.RecordingForecast.project, Hydra.Scheduler.RecordingForecast.generate, Hydra.Scheduler.PhaseTelemetry.Grid.validate, Hydra.Scheduler.PhaseTelemetry.pointValue, Hydra.Scheduler.PhaseTelemetry.checkMeasurement")
`recordings` reads one file per recording. Operators choose history and `cutMs` no later than grid origin. Reports distinguish this replayable cut from `acquiredAtMs`. An earlier timestamp cannot establish availability at the cut.

Alignment records proposed reference offset, first-reading lag and their sum in microseconds. A 300 ms reference plus 200 ms lag starts coverage at 500 ms. A slot starting at 400 ms lacks full coverage. Stop reasons cannot fill gaps.

CPU rounds interval averages up to milli-threads. Gauges retain samples. Sweep compatible series by proposed worker. Each metric, slot, population and applicable memory basis needs known baselines and complete estimates across workers. Missing cells eliminate the key everywhere. Failed selection invalidates its row and precludes comparison.
:::

Other-worker zeros assume local demand. Keeping only A’s CPU series when B lacks measurements would charge A while scoring B at zero.

:::theorem "forecast-selection-coverage" (parent := "forecast-implementation") (uses := "aligned-recording-forecast, phase-forecast-rejection") (lean := "Hydra.Scheduler.RecordingForecast.project_perm, Hydra.Scheduler.RecordingForecast.charge_matches_offer, Hydra.Scheduler.RecordingForecast.charge_requires_selection, Hydra.Scheduler.RecordingForecast.project_missing, Hydra.Scheduler.RecordingForecast.rejected_preserves_incumbent")
At fixed configuration and acquisition time, history permutation preserves projection. Any supplied vector, even zero, matches an offer by request, alternative, worker and kind. Every configured offer then has one valid citation match at the cut.

One failed selection empties resource and offer arrays. A validated incumbent yields no comparison snapshot. `finishObserved` retains it with `unavailable` for any reply.
:::

Replacing the sole valid series at one citation can change estimates. Uniqueness cannot authenticate measurements.

## What can recorded CPU usage establish?

:::theorem "recorded-cpu-slots" (parent := "forecast-implementation") (uses := "aligned-recording-forecast, consecutive-phase-accounting, uniform-slot-sweep") (lean := "Hydra.Scheduler.RecordingForecast.Offer.recordedCharges, Hydra.Scheduler.RecordingForecast.ComparableCpu, Hydra.Scheduler.RecordingForecast.Offer.recorded_cpu_iff, Hydra.Scheduler.RecordingForecast.Bounds, Hydra.Scheduler.RecordingForecast.bounds_interval_iff, Hydra.Scheduler.RecordingForecast.pointValue_le_iff, Hydra.Scheduler.RecordingForecast.rates, Hydra.Scheduler.RecordingForecast.cpu_estimate_iff, Hydra.Scheduler.RecordingForecast.sampling_hides_burst")
Before common filtering, an in-range CPU slot on the proposed worker has a rate iff clocks and populations exist and agree, width and durations are positive, coverage after both offsets is complete and every overlapping increment is known with at least one overlap.

The least integer rate in milli-threads satisfies `1000 × CPU increase ≤ rate × elapsed μs` for every full overlapping interval. Ten CPU microseconds over twenty give two ten-microsecond slots 500 each. A boundary sample could reveal 1000 then zero. Bursts remain unbounded.
:::

:::theorem "recorded-cpu-bound" (parent := "forecast-implementation") (uses := "recorded-cpu-slots, recording-selection, usage-profile-cpu") (lean := "Hydra.Scheduler.RecordingForecast.Offer.cpu_bound, Hydra.Scheduler.RecordingForecast.same_rates_different_usage")
Select one recording at a cut with both offsets zero. Suppose the proposed worker’s CPU series has at least one slot, tiles the recorded prefix exactly and yields a rate in every slot before common filtering. Multiply each rate by slot width in microseconds and sum. This bounds 1000 times the CPU microseconds recorded for that execution and scope in this segment. Equality holds exactly when every overlapping sample interval has the slot’s exact rate without rounding.

Two ten-microsecond slots can both estimate 1000 milli-threads for either 10 or 20 CPU microseconds. Keep the first and last five microseconds busy. The middle ten can be idle or busy. A missing middle increment leaves both estimates and the charge unknown.

The series length comes from the held array, irrespective of its readings. Filtering can remove slots. Reusing one recording across offers gives no additional measured usage.
:::

:::theorem "recorded-cpu-series" (parent := "forecast-implementation") (uses := "recorded-cpu-bound, consecutive-phase-accounting") (lean := "Hydra.Scheduler.RecordingForecast.Offer.cpu_series_iff")
Fix a selected recording whose points come from consecutive sampler readings. On the proposed worker, let a nonempty CPU series of positive slot width cover exactly the elapsed duration from first to last reading. Before common filtering, every slot has a rate iff the declared clocks and population domains agree, both offsets are zero and every adjacent pair has known, nondecreasing CPU counters.

An unchanged counter supplies a measured zero for that interval. A slot that also overlaps a burst can have a positive rate. A missing or decreasing middle reading rules out a complete series even when the final counter exceeds the initial one. The series length comes from the held array. Its readings, competing work and shared loads require separate checks.
:::

:::theorem "retained-cpu-bound" (parent := "forecast-implementation") (uses := "recorded-cpu-bound, recorded-cpu-series, recording-grid-coverage") (lean := "Hydra.Scheduler.RecordingForecast.RetainedCpu, Hydra.Scheduler.RecordingForecast.RetainedCpu.rate?, Hydra.Scheduler.RecordingForecast.retainedCpu?, Hydra.Scheduler.RecordingForecast.RetainedCpu.rate_index, Hydra.Scheduler.RecordingForecast.retainedCpu_source, Hydra.Scheduler.RecordingForecast.retainedCpu_bound, Hydra.Scheduler.RecordingForecast.retainedCpu_counters")
For one request and alternative, `retainedCpu?` replays projection, coverage and comparison preparation from one supplied history. Supply the history read time for projection and the comparison acquisition time for the forecast guard. The selected recording matches the worker and work kind. Its offsets are zero and the nonempty grid covers its span exactly.

Each worker CPU rate occurs at the named resource index after the hard dimensions in the prepared snapshot. The sum of those rates times slot width bounds 1000 times the recorded CPU microseconds on the recovered scope. Given the sampler chain producing those exact points, the counters are known and nondecreasing and the same bound applies to their endpoint difference.

With fixed recording files, `lean-tests/gateways/RecordingForecast.lean` compares the whole replayed snapshot with the second planner input observed through `RecordingFile.refine`. The check rejects a truncated grid and a missing forecast slot even when a hard dimension has the same name and zero charge. This bounded diagnostic searches the projected resources once per slot. It leaves scheduling policy unchanged.
:::

:::theorem "duration-and-cpu-totals" (parent := "forecast-implementation") (uses := "recorded-cpu-slots") (lean := "Hydra.Scheduler.RecordingForecast.totals_hide_phase")
Fix valid scoped attribution, metadata and samples at 0, 10 and 20 μs. Ten CPU microseconds can fall entirely before or after the middle reading.

Both singleton histories match the same offer. With zero offsets, the first ten-microsecond slot scores 1000 or zero respectively. Neither prefix establishes completion, future demand or admission.
:::

:::theorem "paused-forecast" (parent := "forecast-implementation") (uses := "recorded-cpu-slots, paused-accounting") (lean := "Hydra.Usage.Pause.slot_bound, Hydra.Usage.Pause.compression_changes_forecast")
For an in-range CPU slot on the proposed worker, a successful estimate in milli-threads bounds each overlapping sample’s mean over its full elapsed duration. A valid split of the same two readings counts both paused and eligible time.

Removing eight microseconds with zero CPU use and 30 sampled bytes shifts a later interval into the first slot, now 500 milli-threads and 10 bytes. Halving the later interval doubles its rate at fixed work.
:::

:::theorem "pause-observation-limit" (parent := "forecast-implementation") (uses := "paused-forecast, paused-hold") (lean := "Hydra.Usage.Pause.indistinguishable_wait, Hydra.Usage.Pause.open_pause_endpoint")
Even with both original readings, the elapsed profile cannot always distinguish a positive pause count from zero. A measured zero can cover an eligible wait or a suspension. Neither observation establishes whole-attempt quiescence.
:::

:::proof "pause-observation-limit"
Keep the same CPU counter, 30 sampled bytes and ten elapsed microseconds. A pause meter can report zero throughout or record a five-microsecond suspension from time two to seven. Both endpoint pairs pass the checks with identical inputs to the scheduler. Any decision on those inputs returns the same answer.

Now sample from five to fifteen. An aligned counter attributes two microseconds of suspension. A completed-pause counter returning the old total at five would attribute all five and still pass the checks. Withholding that reading leaves the split unavailable. The {ref "check-cpu-arbitration"}[managed build test] checks the freeze, retained slot and subsequent CPU progress separately.
:::

:::theorem "held-load-projection" (parent := "forecast-implementation") (uses := "aligned-recording-forecast, consecutive-phase-accounting, recorded-cpu-slots") (lean := "Hydra.Scheduler.HeldLoad.Plan, Hydra.Scheduler.HeldLoad.Binding, Hydra.Scheduler.HeldLoad.Sample, Hydra.Scheduler.HeldLoad.Config, Hydra.Scheduler.HeldLoad.observe, Hydra.Scheduler.HeldLoad.held, Hydra.Scheduler.HeldLoad.grid, Hydra.Scheduler.HeldLoad.cell_eq_some_iff, Hydra.Scheduler.HeldLoad.cell_measurement, Hydra.Scheduler.HeldLoad.cpu_zero_iff, Hydra.Scheduler.HeldLoad.held_prefix, Hydra.Scheduler.HeldLoad.held_of_observe_none, Hydra.Scheduler.HeldLoad.project")
Competing load needs one meter binding and reading pair per worker. Duplicates or reused scope identities or incarnations across workers on one provider and clock give unknowns. {bpref "common-forecast-support"}[Common support] retains measured zero and removes incomplete keys across destinations.

A matched value fills an in-range positive-width slot iff the cut lies between final reading and origin inclusive, first-reading age at cut is at most `maxAgeUsec` and slot end lies within `persistUsec` of the last reading, including origin delay. Earlier slots share that value before filtering. Unmatched series stay unknown.

Each known slot uses two readings with the same incarnation identifier and increasing timestamps. CPU is the smallest whole number of milli-threads covering the interval average. A known CPU value is zero exactly when both counters are present and equal. Runnable demand and memory use the final gauge reading. A memory reading requires a declared basis matching the budget. Even measured zero can precede a burst.

`project` takes no readings. It supplies snapshot ID and exclusive deadline for {bpref "phase-forecast-feed"}[checks at use]. Operators align UTC and elapsed clocks, maintain counter continuity and cover competing work, including superseded executions, with disjoint populations excluding proposals.
:::

:::theorem "held-cpu-inputs" (parent := "forecast-implementation") (uses := "held-load-projection, common-forecast-support") (lean := "Hydra.Scheduler.HeldLoad.cpu_cell_iff")
Given exactly one binding and one sample for a worker, a CPU slot has a value before common filtering iff the following checks pass.

* The actual meter matches the expected meter. The worker, provider, scope identity, incarnation and clock names are nonblank. Both readings name that incarnation and the budget matches the population domain. On the same provider and clock, another worker’s binding must differ in both scope identity and incarnation.
* Elapsed time increases and both CPU counters are present and nondecreasing. The value is the least whole number of milli-threads covering the measured average.
* The slot is in range with positive width. The cut follows or equals the final reading, precedes or equals the origin and satisfies the age bound. The slot ends within the prediction horizon, including the delay to origin.

The report deadline is a separate check at use. Even a fully supported slot gives no physical guarantee about future load.
:::

:::proof "held-cpu-inputs"
Unfold observation on the two singleton matches. Recover the CPU increase from the interval and use the least integer bound in both directions. Then apply the slot window check.

In `lean-tests/compute/HeldLoad.lean`, adding 667 milli-threads to A’s 334 exceeds its limit of 1000. A measured zero on B lets advice move the job from A to B. Removing B’s last counter, decreasing it from seven to six or changing the final incarnation removes the shared CPU comparison and keeps A. The first two cases still predict five bytes of charged memory for B. Replacement removes that prediction too.
:::

:::theorem "recording-forecast-correspondence" (parent := "forecast-implementation") (uses := "recorded-cpu-slots, recorded-cpu-bound, recorded-cpu-series, retained-cpu-bound, recording-first-slot, held-cpu-inputs, forecast-selection-coverage, managed-evaluation-phase-attachment, queue-recording-forecast, recording-input-reads, recording-planner-rates, recording-planner-readings, recording-paired-cpu, recording-selected-cpu, recording-observed-cpu, recording-settled-cpu") (tags := "open-obligation")
*Open obligation.* Establish history availability, comparable events and scopes, concurrent baseline coverage and locality of demand. Model shared demand separately. Establish when the installation supplies the original inputs for {bpref "recording-selected-cpu"}[replay of every projected alternative], when those alternatives cover all required placements and when the grid aligns with the actual start. Establish the origin of the readings and rule out double counting between held and proposed work. The {bpref "recording-settled-cpu"}[worker settlement check] requires independent evidence of the complete physical roster, truthful separation and elapsed clock calibration. Dropping incompatible slots or ending the grid early can omit the busiest phase. Physical limits require reservations and enforcement.
:::

## Checking live readings and historical forecasts

:::theorem "measured-comparison-trace" (parent := "forecast-implementation") (uses := "phase-forecast-guard, phase-forecast-rejection, phase-advice-effect, phase-advice-preserves-hard-plan") (lean := "Hydra.Controller.Planning.Measured.compareReport, Hydra.Controller.Planning.Measured.changed_trace")
If advice from `compareReport` changes the incumbent, the planner answered the prepared projection with a valid plan. The controller read the clock, called the planner, received a successful lineage check and read the clock again. Both the incumbent and restored plan pass hard validation with the same ordered request IDs.

The guard accepts the supplied acquisition time and both readings. With expiry, `origin ≤ acquired ≤ before ≤ after < expiry`. A final reading at expiry rules out a change. Without expiry only `acquired ≤ before ≤ after` follows for time.

Clock accuracy and performance improvement remain separate questions. {bpref "duration-and-cpu-totals"}[Equal totals] can hide different competing phases. Grants still require current authority.
:::

:::theorem "recording-grid-coverage" (parent := "forecast-implementation") (uses := "common-forecast-support, forecast-selection-coverage, measured-comparison-trace") (lean := "Hydra.Scheduler.RecordingForecast.Coverage, Hydra.Scheduler.RecordingForecast.Refusal, Hydra.Scheduler.RecordingForecast.Report.required, Hydra.Scheduler.RecordingForecast.Report.checkCoverage, Hydra.Scheduler.RecordingForecast.Report.mem_required_iff, Hydra.Scheduler.RecordingForecast.Report.checkCoverage_iff, Hydra.Controller.Planning.Measured.compareCovered, Hydra.Controller.Planning.Measured.coverage_refused, Hydra.Controller.Planning.Measured.coverage_missing, Hydra.Controller.Planning.Measured.coverage_of_change")
A change through `compareCovered` comes from the checked comparison on the same report. Both policies require nonempty retained dimensions. `common` accepts any such projection. `complete` also requires the exact ordered names of all configured metric slots for workers with offers in the report.

On refusal only the observer runs and advice is unavailable. A successful projection with one failed recording selection gives `noCommon`. An incomplete nonempty grid gives retained and required counts under `complete`. Counts alone cannot detect a duplicate replacing a missing slot.

In `lean-tests/gateways/RecordingForecast.lean` two aligned ten-microsecond intervals record zero CPU then ten microseconds of CPU. A one-slot grid passes `complete` and reports zero, exactly as if both intervals were idle. Both reports show a measured span of twenty microseconds. With two slots the rates are zero and 1,000 milli-threads, covering the exact span required by the {bpref "recorded-cpu-bound"}[CPU bound]. With three slots `complete` refuses the uncovered tail and `common` retains the first two.

In `lean-tests/compute/MeasuredAdmission.lean` A exceeds its forecast limit early and B late. Full evidence keeps A. Losing B’s late reading from history or live coverage removes the late slot everywhere. `common` then recommends B. `complete` keeps A with two of four dimensions and skips the second planner. Neither policy establishes that the configured grid covers every physical demand.
:::

:::theorem "recording-first-slot" (parent := "forecast-implementation") (uses := "recording-grid-coverage, aligned-recording-forecast, common-forecast-support") (lean := "Hydra.Scheduler.RecordingForecast.Offer.aligned, Hydra.Scheduler.RecordingForecast.project_alignment, Hydra.Scheduler.RecordingForecast.complete_refused, Hydra.Scheduler.RecordingForecast.single_refused")
For any successfully selected offer, each resource returned by projection comes from a slot starting at or after the proposed event offset plus the recording delay. This holds across destinations because retaining a slot requires support on the offer’s own worker. A measured zero needs the same coverage.

A positive sum excludes slot zero. If every grid column is required whenever any survive, `complete` refuses the projection. If every series has at most one slot, both modes return `noCommon`.
:::

In `lean-tests/gateways/RecordingForecast.lean` both workers have full CPU readings. Delaying B by one microsecond through either offset removes the first slot on both workers. With two slots, `common` still moves the work to B. `complete` keeps A without calling the planner again.

:::definition "scoped-load-observation" (parent := "forecast-implementation") (uses := "validated-placement-candidates, scoped-load-exchange, held-load-projection, recording-grid-coverage") (lean := "Hydra.Controller.DurableQueue.LiveComparison, Hydra.Controller.Planning.OfferedRefinement, Hydra.Controller.Planning.Measured.Policy, Hydra.Controller.Planning.Measured.refineWithCoverage, Hydra.Controller.Planning.Measured.refine, Hydra.Controller.Planning.Scope.Capture.check, Hydra.Controller.Planning.Scope.Capture.check_eq_some_iff")
A live comparison in `DurableQueue.run` excludes file inputs. `Measured.refineWithCoverage` takes a policy and refusal observer. `Measured.refine` silently uses `common`. For a nonempty validated plan it verifies lineage. Policy selects recording targets from original calls for every alternative of selected requests. The adapter checks request, alternative, machine and kind, replacing template offers and snapshot ID with the capture.

The callback tag contains ledger domain, identity, pool and a 32-byte random challenge. The gate returns the exact payload iff all names are nonblank, challenge length is correct and the complete tag matches. Assume distinct challenges. Reuse can admit stale replies.

Policy supplies history before fetch. Acquisition follows fetch. Checks require applicability then and around planning, nondecreasing time and unchanged lineage afterward. Missing bindings, failed checks or caught IO errors retain the first plan. Callers bound callbacks and establish selection, history availability, clocks, coverage and truth. The library supplies no meter service or grant authority.

In `lean-tests/compute/MeasuredAdmission.lean` an unselected alternative changes source without changing the snapshot. Policy detects the changed call and keeps the first plan. In a second test, distributing 500 μs of CPU evenly across two 500 μs slots keeps A. Concentrating that load in the first slot changes the recommendation to B unless the report expires during planning.
:::

:::definition "queue-recording-forecast" (parent := "forecast-implementation") (uses := "durable-queue-admission, scoped-load-observation, recorded-cpu-slots, forecast-selection-coverage") (lean := "Hydra.Scheduler.RecordingForecast.Coverage.parse, Hydra.Scheduler.RecordingForecast.Refusal.message, Hydra.Controller.Planning.RecordingFile.Expected, Hydra.Controller.Planning.RecordingFile.matchesCalls, Hydra.Controller.Planning.RecordingFile.matchesCalls_iff, Hydra.Controller.Planning.RecordingFile.refine")
The queue rereads a protected `recordingForecast` {bpref "aligned-recording-forecast"}[configuration] per nonempty validated plan. It specifies local descriptors and files relative to the process working directory. Choose at most one of `forecast`, `recordingForecast`, `localityForecast`, `workerLocality` or library comparison.

Set top-level `coverage` to `"common"` or `"complete"` in the manifest, including with a metered baseline. Explicit grid refusals report a reason. Omitting the field preserves silent common comparison. For recording inputs `hydra-phase-forecast` checks explicit coverage before export and otherwise permits empty diagnostic reports. Legacy export inputs and raw `forecast` files reject the field.

Pin lineage `domain`, identity `ledger`, `pool`, parent `snapshotId` and exclusive `validUntilMs`. Each listed offer must match its captured call by canonical decimal `operation`, `claimant` and exact first-grant `descriptor`, including named capacity. Every incumbent request needs worker- and kind-matched charges for every alternative. Even an unused descriptor change can disable comparison.

Lineage checks bracket reading and planning. Time checks follow projection and bracket planning. Failure preserves the first plan. Planners see projected resources and alternatives without grant descriptor, claimant or operation. Local reports may include operation. Snapshots and calls can recur. Supplied grids use the configured age cut. Operators ensure baseline relevance, comparable authentic history and bounded reads.
:::

:::theorem "metered-window-policy" (parent := "forecast-implementation") (uses := "held-load-projection") (lean := "Hydra.Controller.Planning.Baseline.Pair, Hydra.Controller.Planning.Baseline.Policy, Hydra.Controller.Planning.Baseline.bindAt, Hydra.Controller.Planning.Baseline.bindAt_window_iff")
For increasing elapsed readings, binding and windows pass iff the meter matches, the cut follows or equals the final reading, interval plus delay fits age, and delay plus time to slot end fits persistence. A 100 μs interval, 1 ms delay and 200 μs slot require 1100 μs age and 1200 μs persistence. Missing counters preclude CPU estimates.
:::

:::definition "metered-recording-cut" (parent := "forecast-implementation") (uses := "queue-recording-forecast, metered-window-policy") (lean := "Hydra.Controller.Planning.Baseline.FilePolicy, Hydra.Controller.Planning.Baseline.FilePolicy.toPolicy, Hydra.Controller.Planning.Baseline.FilePolicy.bindAt_set_sample, Hydra.Controller.Planning.Baseline.generate, Hydra.Scheduler.RecordingForecast.readHistory")
The file adapter reads history and sample pairs before one UTC cut. It passes the expected meter and timing limits into the binding policy. At a fixed cut and pair, changing the sample path leaves the binding identical.

Projection retains the execution, worker, kind, event offset, first-reading lag and exclusive `observedEndUsec`. It checks the reference and deadline. Later demand remains unknown. Providers supply aligned clocks, continuous counters and comparable populations. Comparison grants no capacity.
:::

:::theorem "recording-manifest-trace" (parent := "forecast-implementation") (uses := "queue-recording-forecast, recording-grid-coverage, measured-comparison-trace, metered-recording-cut") (lean := "Hydra.Controller.Planning.RecordingFile.Generated, Hydra.Controller.Planning.RecordingFile.changed_manifest")
If file advice changes the incumbent, the controller verified the supplied lineage before reading the manifest. One parsed object supplies the matching domain, ledger, pool, snapshot ID and listed calls, a numeric expiry and the coverage choice. With a baseline, the reader uses the report cut. Otherwise the controller reads the clock after generating the report. The {bpref "measured-comparison-trace"}[checked comparison] uses this report and acquisition time.

The theorem checks that the manifest expiry parses. The clock bounds concern the generated report’s guard. Matching supplied labels alone cannot authenticate the recordings or establish their relevance.
:::

In `lean-tests/gateways/RecordingForecast.lean`, both readers retain A without calling the projected planner if the manifest omits expiry. With expiry at 200 ms and a reading of 120 ms before planning, they accept B at 199 ms. A final reading of 200 ms or a reversal to 119 ms retains A after both calls.

:::theorem "recording-input-reads" (parent := "forecast-implementation") (uses := "recording-manifest-trace, forecast-selection-coverage") (lean := "Hydra.Controller.Planning.RecordingFile.Reads, Hydra.Controller.Planning.RecordingFile.Metered, Hydra.Controller.Planning.RecordingFile.Selected, Hydra.Controller.Planning.RecordingFile.Generated.reads")
For the generated file report behind a placement change, recover the ordered sequence of file reads and JSON decodes. Each listed recording contributes one row, including files whose rows no offer selects. Each configured offer has exactly one matching citation in these rows and passes its selection checks at the age cut. Offers may share a recording.

With a metered baseline, the reader then reads a pair for each configured sample path in binding order. The next decision clock reading supplies the report cut. With a fixed grid, the configuration supplies that cut. The reader takes a system timestamp after reading the recordings, projects the report and only then calls the supplied clock.

In `lean-tests/gateways/RecordingForecast.lean`, an extra missing file leaves A selected with advice unavailable and no decision clock call on either route. A decoded pair missing its CPU counter reaches the metered cut but still leaves A selected. A measured zero permits B. Overwriting B’s recording and sample as the clock is called still permits B from the earlier reads. Subsequent comparisons fail before the clock with either file malformed. The reads establish neither an atomic snapshot nor availability at an earlier cut.
:::

:::theorem "metered-file-grid" (parent := "forecast-implementation") (uses := "recording-input-reads, held-load-projection, metered-recording-cut") (lean := "Hydra.Controller.Planning.RecordingFile.MeteredPlan, Hydra.Controller.Planning.RecordingFile.MeteredGrid, Hydra.Controller.Planning.RecordingFile.metered_grid")
For a metered file report with retained resources, recover the original recording rows and sample pairs in file order. Each configured policy consumes exactly one pair. The counts agree, and every binding passes `bindAt` at the decision cut taken after the last read. Pairing lists alone could hide an unmatched policy.

The decoded budgets, these bindings and each pair’s meter and interval endpoints determine the held grid. Its origin and projection time are the decision cut. A bound pair can still lack a counter or supply too short a prediction horizon. The report deadline limits use of the comparison independently of the slots covered by the samples.
:::

:::theorem "recording-planner-rates" (parent := "forecast-implementation") (uses := "recording-input-reads, metered-file-grid, retained-cpu-bound, measured-comparison-trace") (lean := "Hydra.Controller.Planning.RecordingFile.RetainedRates, Hydra.Controller.Planning.RecordingFile.changed_rates")
When file advice changes the plan, recover the snapshot passed to the planner, its validated reply and the decision clock readings at acquisition and around that call. All three readings pass the generated report’s guard in order.

Replay `retainedCpu?` with the actual decoded rows, parsed coverage policy and acquisition reading. For a fixed grid, use the wall timestamp taken after reading the rows as projection time. For a {bpref "metered-file-grid"}[metered grid], use the acquisition reading itself and the held grid reconstructed from the original samples.

Each successful replay identifies that same planner input. Each slot’s rate is the alternative’s charge at its named CPU resource after the hard dimensions. The rates in milli-threads times slot width in microseconds sum to at least 1000 times the recorded CPU microseconds for the recovered scope.

The bound concerns one alternative at a time. The planner need not choose it or run the diagnostic. In `lean-tests/gateways/RecordingForecast.lean`, delaying B by one microsecond drops the first slot on both workers. Common coverage still allows the switch to B, while full-span replay fails for both. The proof uses the rows from the original reads. Reopening the same paths later can yield different data.
:::

:::theorem "recording-planner-readings" (parent := "forecast-implementation") (uses := "recording-planner-rates, native-phase-collection, recording-selection") (lean := "Hydra.Controller.Planning.RecordingFile.RetainedRates.reading_bound")
For a successful CPU replay on the file comparison’s inputs, locate the selected recording in the ordered reads. Recover its path and the text that decoded to it, with the reads before and after. The citation occurs once. Its completion timestamp lies at or before the cut and within the inclusive age limit.

Supply a sampler chain producing exactly these points, starting in the recorded incarnation. It starts in the requested incarnation, spans exactly the grid duration and has present, nondecreasing CPU counters. The alternative’s named charges in the actual planner input, multiplied by slot width, sum to at least 1000 times the counter increase in microseconds.
:::

:::proof "recording-planner-readings"
Split the read sequence at the member selected by the unique citation. Apply the timestamp checks, sum the chain durations and use the CPU total on the recovered scope in the planner rate bound. A {bpref "native-phase-collection"}[successful collection] of this exact profile supplies the chain and starting incarnation.

In `lean-tests/gateways/RecordingForecast.lean`, two elapsed sources change incarnation after two intervals. The collector keeps the prefixes. At the metered cut, replacing B’s file under the same citation leaves its two charges at zero for that comparison. The next comparison sees 1010 milli-threads in B’s second slot and keeps A. Listing both versions suppresses comparison. With the original files and fresh live pairs, moving the cut one millisecond past both age limits also suppresses comparison. Extending just those limits by one restores B.

Removing all observed rows from a prepared report still lets both the covered comparison and the raw forecast reader move the job to B. The original read evidence depends on the recording route.

A completion timestamp leaves the age of the first reading unknown. Counters 10 to 15 and 90 to 95 can produce the same interval. Protect publication and retain independent readings to check the physical source. A filename or citation cannot enforce a correction policy. Across replacement the {bpref "resumed-cpu-endpoints"}[accounting check] also needs a protected cursor and common meter at each join. File advice neither maintains that cursor nor requires telemetry to admit work.
:::

:::theorem "recording-paired-cpu" (parent := "forecast-implementation") (uses := "recording-planner-readings, held-cpu-inputs, metered-file-grid, scoped-cpu-accounting") (lean := "Hydra.Controller.Planning.RecordingFile.identifiesCpu, Hydra.Controller.Planning.RecordingFile.HeldInput, Hydra.Controller.Planning.RecordingFile.RetainedRates.paired, Hydra.Controller.Planning.RecordingFile.HeldInput.overlap")
Take a changed metered file comparison and a successful CPU replay on its original inputs. For a slot, check that every matching resource name on this grid identifies the requested worker, CPU metric and slot. Replay supplies the resource’s existence. The name check alone could pass on an empty grid.

At one index after the hard dimensions, recover the proposal’s CPU rate, the configured limit and the competing load in the actual planner input. Trace that load to its policy and pair in the ordered file reads. Delay from the final reading to the cut consumes both age and persistence budgets. The load is the least whole milli-thread rate covering the observed CPU increase over that pair’s duration.

Given the physical increments represented by the historical recording and the live pair, their measured microseconds add to the union total exactly when the intersection costs zero. The integrated proposal rates and the held rate over its own measured duration bound the combined measurement including overlap, in milli-threads times microseconds. Count that live measurement once. Repeating its rounded rate as a prediction across slots does not repeat the measurement.
:::

:::proof "recording-paired-cpu"
Follow the retained column through projection and the hard resource prefix. The name check identifies its coordinates. The binding and sample filters have one match each. Pair the binding with the file at its position in the original read sequence, then apply the CPU and time checks. Split the two measured totals into their union and intersection.

In `RecordingForecast.lean`, worker A’s history uses 95 CPU microseconds in each of two 100-microsecond intervals. Reusing its first interval for held load yields 950 held and 950 proposed milli-threads at both slots. The two measurements sum to 285 microseconds for a union of 190. A one-millisecond delay consumes all but 100 microseconds of the age budget and 200 of the horizon. Reducing either budget by one microsecond blocks complete comparison. A missing or decreasing counter or changed final incarnation also blocks it.

The grid begins at the acquisition cut. Clock calibration, actual launch time, future demand and the physical populations still need independent evidence. Two labels can name overlapping work.
:::

:::theorem "recording-selected-cpu" (parent := "forecast-implementation") (uses := "recording-paired-cpu, snapshot-placement-validation, retained-cpu-bound, recording-grid-coverage") (lean := "Hydra.Controller.Planning.RecordingFile.auditCpu, Hydra.Controller.Planning.RecordingFile.auditCpu_iff, Hydra.Controller.Planning.RecordingFile.RetainedRates.selected_cpu")
For a changed metered comparison, retain the original recordings, ordered live readings and acquisition cut. The CPU audit accepts exactly when the second planner input has requests, each has alternatives and every alternative passes replay. Each replay must reproduce the whole input and exact alternative, with unambiguous worker, metric and slot names. This includes the losing placements.

Take any reply validated against that input. For each selected placement, the historical CPU microseconds times 1000 are bounded by the sum of the projected rates times slot width. This sum is bounded by the sum of spare milli-threads times slot width. Spare means the worker’s limit less its held load at the same resource index after the hard dimensions. Each held load comes from the metered pair at its own elapsed duration.

This bound applies separately to each selected placement. It concerns the recorded prefix. The audit repeats projection per alternative on bounded inputs and does not run in the admission path.
:::

:::proof "recording-selected-cpu"
Recover the exact offered choice from validation. Apply the audit to that alternative and recover the paired CPU cells. The validator fits the sum of all selected charges alongside the baseline. Each nonnegative charge fits separately. Multiply by the slot width and sum over the tiled prefix.

In `lean-tests/gateways/RecordingForecast.lean`, both workers have two historical intervals of 95 CPU microseconds over 100 elapsed microseconds each. A holds 100 milli-threads and B holds 50 against limits of 1000. The reference planner and HiGHS both select B. Its 190 recorded CPU microseconds exactly fill the two slots of spare capacity. Append a third interval of 150 CPU microseconds to A alone. Both planners receive the same input and still select B. Complete grid coverage and replay of B still pass. The audit rejects A’s omitted tail. Removing A from the supplied snapshot also fails replay.

The fixture holds the files fixed. A later read can recover different counters under the same citation. The {ref "check-cpu-arbitration"}[Linux pause test] checks an actual execution separately. Neither the test nor this audit establishes durable sample identity after producer replacement, disjoint populations or demand after launch.
:::

:::theorem "recording-observed-cpu" (parent := "forecast-implementation") (uses := "recording-selected-cpu, recorded-cpu-slots") (lean := "Hydra.Controller.Planning.RecordingFile.Run, Hydra.Controller.Planning.RecordingFile.Run.fits, Hydra.Controller.Planning.RecordingFile.Run.fits_selected")
Replay the selected alternative and validate the plan against that projection. Supply an independent assignment to the execution and meter, the grid origin on the sampler’s elapsed clock and the event time on that clock. The diagnostic checks the request, alternative, worker, work key, kind, reference event, execution, incarnation and scope. It rejects reuse of the historical execution. Recording completion in Unix milliseconds must reach the measured end rounded down to milliseconds.

The event delay from the origin plus the collector’s first-reading delay places a nonempty stretch of whole slots inside the grid. In each such slot at least one interval overlaps. Every overlapping interval’s CPU microseconds times 1000 fit the selected milli-thread charge times that interval’s elapsed microseconds. The charge fits the limit less held load at the same resource index.

This retrospective check requires a protected recording, an authentic assignment, accurate counters and a calibrated clock. The recording alone cannot recover the event’s absolute time. The check says nothing about the gap before the first reading, shorter bursts within an interval, the actual competing load or later work. It does not gate admission.
:::

:::proof "recording-observed-cpu"
Recover the local CPU series from replay. Project the new recording with the observed event delay. Use the attained peak and its bound on each overlapping point, then locate the selected charge after the hard resource prefix and apply capacity validation.

In `lean-tests/gateways/RecordingForecast.lean`, the reference planner and HiGHS both choose B with projected charges of 950 then zero milli-threads and held load of 50. The collector samples scripted counters from 70 to 165 CPU microseconds over 100 elapsed microseconds. That interval fits at the origin. Delaying either the event or the first reading by 100 microseconds places it in the idle slot and fails. A measured zero there passes. A third interval of 150 CPU microseconds beyond the grid, a missing or decreasing counter and a completion date before the origin all fail.
:::

:::theorem "recording-settled-cpu" (parent := "forecast-implementation") (uses := "recording-selected-cpu, recording-observed-cpu, usage-settlement, snapshot-placement-validation") (lean := "Hydra.Controller.Planning.RecordingFile.SettledCpu.Role, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.picks, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.roster, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.matchesRun, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.used, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.Aligned, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.Fits, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.check, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.checked")
For one worker with selected placements, replay every alternative under complete coverage and validate the supplied reply against the identical snapshot. Each local assignment must match its placement, work, event and meter. Each event occurs at the same supplied elapsed origin corresponding to the forecast origin. Check every slot on this grid, including idle slots.

The actual roster contains one epoch for competing load, one for shared services and one for each local selection. Executions and epochs are distinct within the roster. No roster execution may occur in the supplied historical rows. All roles must use the same population domain. Each slot requires a successful {bpref "usage-settlement"}[settlement] with exactly these epochs, matching sources, exact elapsed boundaries and the same absolute CPU counter on both sides of every join.

At one CPU resource after the hard dimensions, each placement’s measured increase fits its own price. Shared and competing work together fit the held load. Summing all owners’ settled CPU microseconds and multiplying by 1000 gives at most the resource limit in milli-threads times slot width in microseconds.
:::

:::proof "recording-settled-cpu"
Use the epoch roster once in the settlement total. Split off competing and shared usage. Sum the placement bounds for the local selections. All remaining prices are nonnegative, so the validated capacity bound for the whole plan suffices.

In `lean-tests/gateways/RecordingForecast.lean`, the reference planner and HiGHS move the job to B. In two 100 μs slots, independent scripted counters charge 3 μs to competitors and 2 μs to shared work in each slot. The selected execution uses 95 μs then zero. Its price is 950 then zero milli-threads. The first slot exhausts the limit of 1000. One extra microsecond in the second slot fails the placement check despite ample capacity. Omitting the shared meter or advancing every second-slot starting counter by one preserves independent settlement of that slot but breaks the joint check. An absent tail, missing readings, a shifted event or unknown separation also fail.

This retrospective diagnostic checks a supplied validated reply. Validation alone permits dropping incumbent work and grants no capacity. The fixture retains the actual planner inputs and reply with fixed files. Deployment must preserve those inputs, establish the physical populations and calibration, cover the complete execution and account for work outside the worker. A common millisecond timestamp alone can hide 999 μs of delay when readings are truncated. Distinct epochs require truthful separation evidence. The diagnostic neither prevents a burst nor changes admission.
:::

# Comparing worker stores
%%%
tag := "store-comparison-adapters"
%%%

:::group "worker-locality-implementation"
Worker store comparisons
:::

Count missing bytes. A large builder and a small data file each add one path.

:::theorem "placement-transfer-estimate" (parent := "worker-locality-implementation") (uses := "phase-advice-effect, phase-advice-fallback") (lean := "Hydra.Scheduler.Locality.Estimate, Hydra.Scheduler.Locality.total, Hydra.Scheduler.Locality.forecast, Hydra.Scheduler.Locality.prefer, Hydra.Scheduler.Locality.prefer_spec")
Comparison preserves validated feasibility and ordered requests. A change requires complete estimates for both plans and a strictly lower sum.
:::

:::definition "queue-locality-forecast" (parent := "worker-locality-implementation") (uses := "placement-transfer-estimate, queue-recording-forecast, phase-forecast-guard") (lean := "Hydra.Controller.Planning.LocalityFile.refine, Hydra.Controller.Planning.LocalityFile.refineWithInput, Hydra.Controller.DurableQueue.evaluationInputCost, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.inputCost, Hydra.Evaluator.InputQuote.measure")
Protected `localityForecast` JSON pins `domain`, `ledger`, `pool`, parent `snapshotId` and calls as for a {bpref "queue-recording-forecast"}[recording]. Lineage and time checks bracket comparison within `originMs ≤ now < validUntilMs` (Unix milliseconds). Each `offers` row binds a distinct `request`, `alternative` pair to exact `operation`, `claimant`, `descriptor`, `machine`, `kind` (`evaluation` or `realization`) and either natural `transferBytes` or an `evaluationInput` observation. All listed calls must match. Every alternative of selected work requires matching machine and kind.

For a named SQLite queue, run `hydra-evaluator-worker --estimate-input CONFIG PROFILE` in each evaluator’s staging environment. Use its serving configuration with a provisioned `prelaunchAuthority`. The command checks that journal read-only before and after the estimate. It prints one object containing `authority`, `profile`, `profileBinding`, `startedMs`, `finishedMs` and `transferBytes`. On failure omit the observation. Keep the output private because the binding includes evaluator arguments.

Set `originMs` before collecting. Place each successful object directly under its machine’s `evaluationInput` key in the corresponding offer. Publish the complete file by atomic replacement with a single coordinated writer. The queue reads one version, checks evaluation kind and compares authority, profile and exact launch bytes with the named call. Every observation must satisfy `originMs ≤ startedMs ≤ finishedMs ≤ comparison start`. The original exclusive deadline still applies after planning. Simultaneous probes can overlap. Require aligned clocks, faithful publication and the same staging daemon and supplier behind each advertised machine. A copied journal or a route change under the same binding can hide replacement.

The same planner gets a `transferBytes` limit one below the original sum. Unknown costs, zero sum, dimension collision, expiry, partial reply or failed {bpref "placement-transfer-estimate"}[strict comparison] preserve the incumbent. A cheaper three-core offer cannot fit two cores. Only original eligible bindings and demands reach admission.
:::

Operators supply comparable estimates. The evaluator counts missing logical NAR bytes. Account separately for verification and import traffic, even for warm stores. Pin worker instance and store history through expiry because IDs can recur. Shared inputs may count twice. No minimum or network saving follows. {bpref "queue-worker-locality"}[Live probes] measure staging separately.

:::theorem "queue-locality-manifest-trace" (parent := "worker-locality-implementation") (uses := "queue-locality-forecast, placement-transfer-estimate, phase-forecast-guard") (lean := "Hydra.Controller.Planning.LocalityFile.Price, Hydra.Controller.Planning.LocalityFile.evaluation_quote, Hydra.Controller.Planning.LocalityFile.Price.named, Hydra.Controller.Planning.LocalityFile.Listed, Hydra.Controller.Planning.LocalityFile.Compared, Hydra.Controller.Planning.LocalityFile.changed_manifest")
If the protected file comparison changes a validated plan, one file read supplies matching scope, snapshot and prices. Every alternative of each selected request has a price. Each price used for comparison matches the local first-grant call, machine and work kind. Requests outside that batch need no row. The actual second solve returns a valid projected plan between two clock samples in the half-open window. The restored result preserves hard feasibility and ordered work and strictly lowers the sum of listed prices.

For the named reader, an `evaluationInput` field requires evaluation work and excludes an explicit price on that row. Decoding recovers the logical authority, profile, launch binding, interval and amount. The measurement starts at or after the file origin and ends by the first planner clock sample. An explicit price on either kind of work has no such measurement evidence.

*Counterexample.* Copy an evaluator journal and profile while replacing a warm store with a cold one. A matching zero quote in the same window passes the file checks. Neither the logical authority nor a matching profile establishes that the evaluator measured this store. Even {bpref "store-retention-versus-closure"}[continued availability] can hide a changed dependency.

The `Locality.lean` fixture gives prices to A and a cheaper B but omits an unused third alternative. A stays selected. With complete prices the same reader can switch to B at the origin. Reversing the clock or finishing exactly at expiry preserves A.
:::

## Comparing individual offers

:::theorem "worker-footprint-reply" (parent := "worker-locality-implementation") (uses := "placement-transfer-estimate") (lean := "Hydra.Agent.Grpc.Footprint.encodeRequest, Hydra.Agent.Grpc.Footprint.decodeRequest, Hydra.Agent.Grpc.Footprint.encodeReply, Hydra.Agent.Grpc.Footprint.decodeReply_exact, Hydra.Agent.Grpc.Footprint.register, Hydra.Agent.Grpc.Footprint.client")
Acceptance requires canonical count encoding and SHA-256 of exact request bytes binding the 32-byte challenge, store scope, generation, claimant, operation, replacement expectation and named descriptor. Zero requires `0` explicitly. `WorkerFootprint.lean` rejects omission and replay of another invocation’s zero.

Protobuf limits are 32 KiB per request, 132 bytes per reply, 16384 UTF-8 bytes per descriptor and 64 decimal digits per count of missing uncompressed closure NAR bytes. Assume trusted routing, distinct challenges, stable encoding and store incarnation, and collision-free comparison. Digests cannot authenticate peers or predict inventory and traffic at execution.
:::

:::theorem "worker-locality-probe" (parent := "worker-locality-implementation") (uses := "named-realization-eligibility-adapter, validated-placement-candidates") (lean := "Hydra.Controller.Planning.WorkerLocality.Observe, Hydra.Controller.Planning.WorkerLocality.Target, Hydra.Controller.Planning.WorkerLocality.Observed, Hydra.Controller.Planning.WorkerLocality.probe, Hydra.Controller.Planning.WorkerLocality.probe_observed")
Every batch score, including zero, witnesses an observation of the exact generation and named grant inputs on the claimant’s endpoint and store scope under the comparison deadline. Physical attribution requires trusted routing and worker evidence.
:::

:::theorem "worker-locality-comparison" (parent := "worker-locality-implementation") (uses := "placement-transfer-estimate") (lean := "Hydra.Controller.Planning.WorkerLocality.finish, Hydra.Controller.Planning.WorkerLocality.finish_spec")
Comparison preserves ordered work and hard feasibility. Changes require a strictly lower reported sum and ordered planning clock readings within the half-open comparison window.
:::

:::definition "queue-worker-locality" (parent := "worker-locality-implementation") (uses := "worker-locality-probe, worker-locality-comparison, worker-footprint-reply, derivation-footprint-estimate") (lean := "Hydra.Controller.Planning.WorkerLocality.Config, Hydra.Controller.Planning.WorkerLocality.Config.validate, Hydra.Controller.Planning.WorkerLocality.refine")
Before requesting {bpref "derivation-footprint-estimate"}[missing uncompressed NAR bytes] for eligible realizations, the queue checks all routes. Alternatives for each request must agree on derivation path, output name, optional output path and store directory. Operators ensure equal derivation contents and closures across origins.

Lineage checks precede probing and follow replanning. A missing {bpref "worker-footprint-reply"}[reply] or failed comparison preserves the incumbent. `transferBytes` measures staging only. Admission checks original bindings, eligibility and resources. Existing grants stay fixed.
:::

Each job lacks a 984-byte derivation and 1024-byte input on either store. Job two also lacks 128 bytes on A. Moving it to B lowers additive cost from 4144 to 4016. Distinct inputs give the same totals. Sharing the 1024-byte path reverses the comparison, from 3120 to 4016. The four scalar scores cannot distinguish these cases. With stable registrations, a same-profile {bpref "worker-footprint-group"}[joint observation] on A lets {bpref "worker-locality-grouped"}[per-store comparison] veto the shared case. Default scoring accepts either move given other checks.

The {ref "worker-locality-checks"}[fixture] compares proposals. Grants can lose races. Estimates exclude source verification, compression, later substitution and build traffic.

:::theorem "worker-locality-change" (parent := "worker-locality-implementation") (uses := "queue-worker-locality, validated-placement-candidates") (lean := "Hydra.Scheduler.Locality.coverage, Hydra.Scheduler.Locality.total_sum, Hydra.Controller.Planning.WorkerLocality.Improvement, Hydra.Controller.Planning.WorkerLocality.Compared, Hydra.Controller.Planning.WorkerLocality.refine_changed, Hydra.Controller.Planning.WorkerLocality.Bound, Hydra.Controller.Planning.WorkerLocality.candidates_trace")
Successful per-offer candidate generation with one planner recovers captured calls in plan order from a validated first answer or successful comparison.

A change witnesses every selected request’s alternatives, including unused ones, both lineage checks, a valid second answer on the projection and a clock reading before expiry after the final lineage check. Restoration preserves order and hard feasibility and strictly lowers reported missing bytes. Admission remains separate.
:::

With scores 7, 3 and 0, switching from 7 to 3 can pass, but only with the third reply. Assume reliable time. The pool argument cannot authenticate the ledger.

## What does a worker measure?

:::theorem "worker-footprint-exchange" (parent := "worker-locality-implementation") (uses := "authority-call-exchange, worker-footprint-reply") (lean := "Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Query, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.answers, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Delivered, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.exchange_iff, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.caller_trace, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.absent, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.old_zero")
Delivery succeeds iff the scoped, challenged request decodes to the proposal and its descriptor callback returns the bounded count. The caller trace pairs request and correlated response. Absence cannot supply zero, yet under codec round trip reusing a query can admit an earlier zero despite current absence.
:::

:::theorem "worker-footprint-observation" (parent := "worker-locality-implementation") (uses := "worker-footprint-exchange, worker-locality-probe, unary-request-cardinality") (lean := "Hydra.Agent.Grpc.Footprint.fetch, Hydra.Controller.Planning.WorkerLocality.Grpc.endpoint, Hydra.Controller.Planning.WorkerLocality.Grpc.observe, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Paired, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Roundtrip, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.client_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.stale, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.handler_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.dispatch_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.observed, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.score")
At the decoded message boundary, an OK response requires exactly one request. The worker encodes the count returned for that proposal’s descriptor. The scheduler checks its request before fetching and both deadlines again afterward.

*Assumptions.* `Roundtrip` says decoding a reply to the same request recovers any count of at most 64 decimal digits. `Paired` links each successful fetch on a checked request to the configured handler on identical bytes.

Under both assumptions, each returned count admits a matching exchange at the captured claimant and scope. Cross-host ordering, freshness and later inventory require separate evidence.
:::

:::theorem "worker-footprint-selection" (parent := "worker-locality-implementation") (uses := "worker-footprint-observation, named-realization-eligibility-adapter, derivation-footprint-estimate") (lean := "Hydra.Agent.LaunchScope.Preparation.directStores, Hydra.Agent.LaunchScope.Preparation.ProvisionedScope.supportsFootprint, Hydra.Agent.LaunchScope.Preparation.footprintSelection, Hydra.Agent.LaunchScope.Preparation.footprint, Hydra.Controller.Planning.WorkerLocality.Target.Measured, Hydra.Controller.Planning.WorkerLocality.Target.measured, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.measured, Hydra.Controller.Planning.WorkerLocality.Target.Measured.direct, Hydra.Controller.Planning.WorkerLocality.Target.split_stores")
Given route and store pins fixing Nix and the profile table, paired handler runs and reply round trip, each observed score witnesses the projected exchange and estimation for the proposed derivation under a profile resolving that work and output.

Direct measurement uses the profile cache and target. Offer and profile must agree on store selectors and directory. Distinct origin and target selectors preclude even zero. Probing neither stages nor claims. Registrations can survive corruption.
:::

## Counting shared inputs once per store

:::theorem "worker-footprint-group" (parent := "worker-locality-implementation") (uses := "authority-call-exchange, worker-footprint-selection, unary-request-cardinality") (lean := "Hydra.Agent.Grpc.Footprint.Group.decodeRequest, Hydra.Agent.Grpc.Footprint.Group.register, Hydra.Agent.LaunchScope.Preparation.footprintGroup, Hydra.Controller.Planning.WorkerLocality.Grpc.observeGroup, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.Query, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.answers, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.Delivered, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.exchange_iff, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.unavailable, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.unsupported, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.client_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.handler_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.dispatch_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.Paired, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.measured")
An OK grouped response requires one decoded message containing the ordered batch. From any initial service cell, delivery succeeds iff the reply echoes the query, decoding recovers the ordered proposals and the callback on their ordered descriptors supplies the bounded count. Reordering distinct proposals changes the query despite identical descriptors. Missing readings cannot yield zero. Impossible fetches yield no estimate.

Success requires pre- and post-fetch readings before both deadlines. Assume bounded reply round trip and pair successful fetches with OK `footprintGroup` handlers on identical bytes. The resulting exchange resolves all descriptors to one configured profile name. The {bpref "derivation-footprint-estimate"}[group estimator] returns the count for those derivations using the first selection’s cache or origin, target and directory.
:::

:::theorem "worker-footprint-missing-paths" (parent := "worker-locality-implementation") (uses := "worker-footprint-group, derivation-footprint-estimate") (lean := "Hydra.Store.DerivationFootprint.Queried, Hydra.Store.DerivationFootprint.estimateGroup_trace, Hydra.Store.DerivationFootprint.missing_paths")
A successful `estimateGroup` traverses the source and queries the receiver for the resulting addresses under one worker deadline. Its final clock reading precedes that deadline. Each receiver row references only addresses present in that table. Registrations common to both tables agree on NAR hash, size and references.

The count sums each source path absent at the receiver once, including a dependency shared by several roots. This gives a duplicate-free list for {bpref "worker-locality-union"}[group accounting] when the selected roots identify the group and stable missing closures and sizes explain the tables. The source can change between frontier queries. A zero gives no assurance that the worker can retrieve the archives.
:::

:::theorem "worker-locality-union" (parent := "worker-locality-implementation") (uses := "worker-locality-change") (lean := "Hydra.Scheduler.Locality.Grouped.compatible, Hydra.Scheduler.Locality.Grouped.improves, Hydra.Scheduler.Locality.Grouped.improves_spec, Hydra.Scheduler.Locality.Grouped.Inventory.cost, Hydra.Scheduler.Locality.Grouped.Inventory.reports, Hydra.Scheduler.Locality.Grouped.Inventory.accounts, Hydra.Scheduler.Locality.Grouped.improves_cost")
Distinct changed stores must show a strict combined decrease. Each joint total lies between the largest scalar and their sum. Common roots at a store need equal scalar scores. In either direction added roots bound the increase by their scalar sum.

Assume stable missing closures and sizes, complete duplicate-free missing-path lists and exact coverage of both plans by changed groups plus equal roots at other stores. Acceptance then strictly reduces whole-plan missing bytes. A shared path counts once per receiving store.

Plausible false totals can pass. Completeness, store separation and stability need evidence. No global minimum or traffic guarantee follows.
:::

:::definition "worker-locality-grouped" (parent := "worker-locality-implementation") (uses := "worker-locality-union, worker-footprint-group") (lean := "Hydra.Controller.Planning.WorkerLocality.ObserveGroup, Hydra.Controller.Planning.WorkerLocality.Grouped.costs, Hydra.Controller.Planning.WorkerLocality.Grouped.decideChange, Hydra.Controller.Planning.WorkerLocality.Grouped.refine")
Only additive improvements qualify. Recover captured offers and group in plan order by claimant and pinned route, independently of machine labels. Require one profile per claimant across plans and consistent scores per claimant, profile and derivation throughout the batch, including unselected offers.

Cancel identical ordered groups. Empty groups cost zero. Singletons reuse scalar scores. Larger groups require joint readings for every proposal, including repeated derivations. Bounds count each derivation once. Missing, inconsistent, unsupported or late readings and nondecreasing combined cost retain the incumbent with `unavailable`. No third solve occurs.
:::

:::theorem "worker-locality-grouped-change" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped") (lean := "Hydra.Controller.Planning.WorkerLocality.Grouped.refine_changed")
A changed `Grouped.refine` result from a valid plan witnesses successful scalar probes and additive comparison with strict improvement after restoration. Compatible joint readings on those plans and scores also strictly improve. Final lineage validation succeeds before a clock reading below the original deadline.

Two roots missing 100 bytes each share 80 missing bytes and cost 120 together. Disjoint missing paths raise this to 200 without changing either scalar, potentially reversing a saving.
:::

:::theorem "worker-locality-grouped-cost" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped-change, worker-locality-union, worker-footprint-missing-paths") (lean := "Hydra.Controller.Planning.WorkerLocality.Grouped.destination, Hydra.Controller.Planning.WorkerLocality.Grouped.destination_target, Hydra.Controller.Planning.WorkerLocality.Grouped.costs_groups, Hydra.Scheduler.Locality.Grouped.coverage, Hydra.Controller.Planning.WorkerLocality.Grouped.moved_cost")
A change by `Grouped.refine` from a valid plan strictly lowers full-placement missing NAR bytes for every stable inventory explaining both totals per compared store, including reused singletons. Paths count once per claimant. Physical interpretation requires distinct stores for distinct claimants.

Proposal claimant and derivation identify every priced target. Compared stores cover exactly their selected roots per plan. Omitted stores have equal root sets, disjoint by store from priced groups. This supplies {bpref "worker-locality-union"}[coverage and separation].

In the shared case A falls from 3120 to 2008. B adds 2008, giving 4016. Its changed roots prevent omission.
:::

:::theorem "worker-locality-minimum" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped-cost, worker-footprint-missing-paths") (lean := "Hydra.Scheduler.Locality.Grouped.Observation, Hydra.Scheduler.Locality.Grouped.Observation.covers, Hydra.Scheduler.Locality.Grouped.Minimum, Hydra.Scheduler.Locality.Grouped.Refusal, Hydra.Scheduler.Locality.Grouped.assignments, Hydra.Scheduler.Locality.Grouped.plans, Hydra.Scheduler.Locality.Grouped.plans_length, Hydra.Scheduler.Locality.Grouped.Eligible, Hydra.Scheduler.Locality.Grouped.minimum, Hydra.Scheduler.Locality.Grouped.minimum_ok, Hydra.Scheduler.Locality.Grouped.minimum_exists_iff, Hydra.Scheduler.Locality.Grouped.noFeasible_iff")
For a small snapshot, give `minimum` the ordered request IDs, a fixed inventory with measured roots and an assignment budget. Before enumerating any assignments, the reference checks the product of alternative counts against the budget. This limits combinations. Request length, inventory size and runtime need separate bounds. A successful result carries the original snapshot ID, exact assignment count and least joint missing bytes among all valid plans for that ordered work. Count each missing path once per receiving store. Ties take the first plan in section order.

For a matching observation and well-formed snapshot within budget, `noFeasible` means no such plan passes hard validation. Success requires at least one and measurements covering every feasible plan. An empty measured missing set costs zero. An unknown root, a blank path or a missing path with zero reported bytes blocks the comparison.

The executable example places two jobs under a shared limit of three units with one held. Both fit together. On A each lacks a one-byte root and the same eight-byte input. On B each lacks a one-byte root and a different five-byte input. Scalar totals favor BB at 12 over AA at 18. The reference returns AA at 10 among four assignments. Budget three stops before enumeration. Decreasing the shared limit to two excludes every complete plan.

This reference assumes coherent inventory, sizes and receiver identities. The live grouped check compares one additive proposal using totals alone. It can miss AA. Neither comparison grants work, proves availability nor estimates compressed traffic.
:::

:::theorem "worker-locality-roster" (parent := "worker-locality-implementation") (uses := "worker-locality-minimum") (lean := "Hydra.Controller.Planning.WorkerLocality.Roster.Scope, Hydra.Controller.Planning.WorkerLocality.Roster.Item, Hydra.Controller.Planning.WorkerLocality.Roster.Request, Hydra.Controller.Planning.WorkerLocality.Roster.Reply, Hydra.Controller.Planning.WorkerLocality.Roster.Provider, Hydra.Controller.Planning.WorkerLocality.Roster.Request.valid, Hydra.Controller.Planning.WorkerLocality.Roster.matchesRequest, Hydra.Controller.Planning.WorkerLocality.Roster.Accepted, Hydra.Controller.Planning.WorkerLocality.Roster.check, Hydra.Controller.Planning.WorkerLocality.Roster.read, Hydra.Controller.Planning.WorkerLocality.Roster.item, Hydra.Controller.Planning.WorkerLocality.Roster.request?, Hydra.Controller.Planning.WorkerLocality.Roster.accepted, Hydra.Controller.Planning.WorkerLocality.Roster.captured, Hydra.Controller.Planning.WorkerLocality.Roster.read_some, Hydra.Controller.Planning.WorkerLocality.Roster.Agrees, Hydra.Controller.Planning.WorkerLocality.Roster.observation, Hydra.Controller.Planning.WorkerLocality.Roster.minimum_checked")
The optional roster reader binds each missing set to the full hard snapshot, a fresh invocation and a common observation pin. Resolve the incumbent’s realization alternatives against the captured offers. Each returned row must match its position, original grant, alternative, receiving store pin, profile and derivation. A successful read witnesses the provider invocation between ordered clock readings before the deadline. A missing reply supplies no rows. A measured empty set costs zero.

For the request derived from those offers, if one inventory explains every row, the bounded reference returns a hard-valid joint minimum whenever it succeeds. The worker footprint fixture uses synthetic replies with two alternatives per job. Changing held capacity under the same snapshot ID invalidates a row. If Y lacks X at a store, reporting X present there also fails.

The caller must use a fresh invocation, bind each pin to the intended receiver, check ledger lineage and recheck time after pricing. A shared label cannot establish a simultaneous observation. For example, successive costs (0, 2) and (2, 1) can yield an apparent (0, 1) from two timely reads. The provider must establish common source metadata and complete registration sets at a coherent cut. Today’s worker RPCs return totals only. The stock scheduler has no distributed provider for this interface.
:::

:::theorem "worker-locality-common-source" (parent := "worker-locality-implementation") (uses := "worker-locality-roster") (lean := "Hydra.Controller.Planning.WorkerLocality.Roster.compatible, Hydra.Controller.Planning.WorkerLocality.Roster.compatible_iff, Hydra.Controller.Planning.WorkerLocality.Roster.commonSource, Hydra.Controller.Planning.WorkerLocality.Roster.readTimed_commonSource")
When comparing one source across stable receivers, opt into `commonSource`. The path check passes exactly when one finite requirement set per root and one finite registration set per claimant explain each reported gap by set difference. A successful timed read preserves the provider's rows and clock bounds. Any size function matching the reported lengths gives a pricing inventory with those gaps.

This check cannot authenticate a source or establish transitive closure. Suppose A reports X and Y missing for X, and Z alone missing for Z. B reports Y and Z missing for Y. Those three rows admit finite sets. If X requires Y and Y requires Z, then A must also report Z missing for X.
:::

:::proof "worker-locality-common-source"
Take every path reported missing for a root anywhere as a requirement. Within all observed paths, count a path as registered at a receiver if no row there reports it missing. Each row must include every path both required by its root and missing at its receiver. Conversely, any common explanation forces that inclusion.

In `WorkerFootprint.lean`, both receivers lack X. For Y, A reports X and Y missing while B reports only Y. Without the additional check, the comparison moves Y to B, joining X. Under the common-source check the incumbent stays intact and the advice window closes. No execution capacity is released by this read. When B reports X present, the checked comparison also selects B for both jobs.
:::

:::definition "worker-locality-window" (parent := "worker-locality-implementation") (uses := "worker-locality-roster") (lean := "Hydra.Controller.Planning.WorkerLocality.Roster.Window, Hydra.Controller.Planning.WorkerLocality.Roster.Acquire, Hydra.Controller.Planning.WorkerLocality.Roster.refine, Hydra.Store.DerivationFootprint.missingRoot")
A queue embedding can explicitly supply `Roster.refine` in the live comparison slot of `DurableQueue.run`. Use the same eligibility policy and an acquisition function for one coherent observation. The comparison checks the product of alternative counts against the caller’s budget before opening the window. Each feasible placement pays once per missing path at each receiver. The comparison keeps the incumbent on ties. It calls the release action for each acquired window even on failure and checks ledger lineage and the deadline again before returning direct advice. Admission still rechecks the original grants.

The launch scope fixture uses the {bpref "worker-locality-common-source"}[common-source check] with one source and two receiving stores under exclusive control. With registrations fixed, `missingRoot` reads source references and receiving registrations for each captured derivation. A already has the shared input. B already has both private inputs. Each individual job would cost less on A. B needs the shared input only once for the pair, so the joint comparison sends both proposals to B. The test checks the two SQLite holds and the exact dispatch descriptors, operations and claimants. With scalar observations alone, without a comparison, with missing data, with a failed pin recheck or with an assignment budget of three, both original proposals stay on A.
:::

:::theorem "worker-locality-roster-selection" (parent := "worker-locality-implementation") (uses := "worker-locality-window, worker-locality-minimum") (lean := "Hydra.Controller.Planning.WorkerLocality.Roster.preflight, Hydra.Controller.Planning.WorkerLocality.Roster.planCost, Hydra.Controller.Planning.WorkerLocality.Roster.selectPlan, Hydra.Controller.Planning.WorkerLocality.Roster.selection_minimum, Hydra.Controller.Planning.WorkerLocality.Roster.selection_unavailable")
Fix a snapshot with distinct request IDs and a validated incumbent. Suppose the roster passes its offer and assignment checks and the bounded reference succeeds for the incumbent’s ordered work with the same assignment budget. For every eligible plan covered by the reference, require the roster price to exist and equal the reference inventory cost. Then the pure selection returns a plan for that ordered work which passes hard validation and attains the same minimum byte count. If the incumbent already attains it, the roster keeps the incumbent.

The two enumerations can visit tied improvements in different orders. Give the first job alternatives A then B and the second B then A. Suppose both need the same one-byte path at each receiver and all four plans pass validation. Starting from AB, the roster reaches AA first and the reference reaches BB first. Both cost one byte. If any eligible plan lacks a roster price, selection returns no plan even after finding a cheaper one. A successful selection can still fail the window checks.
:::

:::theorem "worker-locality-roster-price" (parent := "worker-locality-implementation") (uses := "worker-locality-roster-selection, worker-locality-roster") (lean := "Hydra.Controller.Planning.WorkerLocality.Roster.planCost_eq, Hydra.Controller.Planning.WorkerLocality.Roster.eligible_price, Hydra.Controller.Planning.WorkerLocality.Roster.captured_minimum")
Fix the roster request resolved from the captured offers, its invocation and observation pin. Assume distinct request IDs and one inventory explaining the complete missing sets and sizes in every accepted row. Every hard-valid placement of the incumbent’s ordered work then has a runtime price. Each selection resolves to a row by request and alternative. The price loop adds each path’s length once per receiving store, even when several roots need that path.

For example, two roots missing three and two private bytes and the same seven-byte dependency cost twelve together or nineteen at separate receivers. Changing a charge while keeping the lookup keys can leave the price unchanged and invalidate the placement. The hard check is still necessary.

When the preflight passes and the reference succeeds on those rows, pure selection returns a valid plan with the same minimum cost and preserves the incumbent on ties. This derives price agreement from the rows. The provider still has to establish the common observation.
:::

:::theorem "worker-locality-roster-execution" (parent := "worker-locality-implementation") (uses := "worker-locality-window, worker-locality-roster-price, validated-placement-candidates") (lean := "Hydra.Controller.Planning.WorkerLocality.Roster.readTimed, Hydra.Controller.Planning.WorkerLocality.Roster.readTimed_some, Hydra.Controller.Planning.WorkerLocality.Roster.Window.use, Hydra.Controller.Planning.WorkerLocality.Roster.Window.use_eq, Hydra.Controller.Planning.WorkerLocality.Roster.Priced, Hydra.Controller.Planning.WorkerLocality.Roster.Compared, Hydra.Controller.Planning.WorkerLocality.Roster.refine_changed, Hydra.Controller.Planning.WorkerLocality.Roster.candidates_trace, Hydra.Controller.Planning.WorkerLocality.Roster.Priced.least")
A successful `candidates` call with roster advice returns the captured calls in hard-valid plan order. A change from the planner’s incumbent requires the offer and product checks, an acquired window, an accepted provider response for that capture and selection on those rows. The provider rechecks the pin after pricing. Release succeeds before the second ledger verification. Clock readings at start, before acquisition, around the provider call, after pricing and after the second verification are nondecreasing and precede the original exclusive deadline.

Assume distinct request IDs and one inventory explaining the returned rows. The changed placement strictly improves the incumbent and minimizes joint missing NAR bytes among all hard-valid placements of the same ordered requests. This conclusion needs no separate reference calculation.
:::

:::proof "worker-locality-roster-execution"
Recover the original solve and call bindings. Invert a changed result through the comparison, its scoped cleanup and the timed roster read. The final read time bounds the next clock check after pricing. Use the {bpref "worker-locality-roster-price"}[eligible price] of each assignment in the selection loop. Every eligible assignment occurs and only a strictly cheaper one displaces the incumbent.

The scoped action calls release on success, refusal and IO error. A release error overrides the result. In `lean-tests/gateways/WorkerFootprint.lean`, a negative pin recheck, stale reply, clock reversal after the provider, release error, expiry during release or failed second ledger verification keeps the incumbent. A budget of three for four assignments skips acquisition.

Both jobs need the same three-byte path. With distinct pins the comparison moves AB to AA and counts six bytes then three. If the pins alias one physical store, the same observations cost three in both plans. A restore that preserves the labels also needs a trustworthy recheck. This is a price at the observed cut. It grants no assignment or availability at launch.
:::

:::definition "worker-locality-accounting" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped") (lean := "Hydra.Controller.DurableQueue.WorkerComparison, Hydra.Controller.DurableQueue.Accounting, Hydra.Controller.DurableQueue.run, Hydra.Controller.DurableQueue.runFile, Hydra.Controller.Planning.WorkerLocality.Grouped.validate")
The named queue can opt into one comparison per configuration. The {bpref "queue-recording-forecast"}[recording] and {bpref "queue-locality-forecast"}[locality] files can cover evaluation and realization offers. With `workerLocality`, the scheduler instead queries realization workers over gRPC. If the incumbent selects even one evaluation, that comparison is unavailable and the incumbent stands.

Worker locality defaults to `perOffer`. `perStore` requires distinct pins and the scheduler’s group observer. It can veto changes independently of eligibility and admission. See {ref "worker-locality-deployment"}[configuration and upgrades].
:::

## Relating an estimate to staging

:::theorem "worker-footprint-staging" (parent := "worker-locality-implementation") (uses := "worker-footprint-selection, named-staged-start") (lean := "Hydra.Controller.Planning.WorkerLocality.Target.Measured.staged_start")
For a measured direct profile, dispatch the proposal’s key, operation, claimant and full descriptor with an assignment. With the same Nix executable and profile table in the named launch check, `.started` on the instance-bound worker witnesses a copy request for that derivation, cache and target selector. The worker checks current dispatch, stages, rechecks the pending handle and claims before submission.
:::

Changing profiles can redirect identical descriptors. Eligibility can use independent metadata. Bind selectors to intended stores and authenticate authority. The two observations establish no ordering, common Pod, stable registration, grant, availability or transfer size.

The {ref "worker-locality-checks"}[private-store comparison] remeasures winning grants before dispatch and after an interrupted staging attempt. It compares missing NAR bytes with verified input registrations and counts completed HTTP archive bodies for each destination, including replay. Losing a copied derivation can increase that count without changing the final inventory. The direct workers use fixed private stores. Managed preflight can fetch bodies even for registered inputs.

In one `WorkerLocality.py` run with default accounting, the second worker quoted 840 missing NAR bytes after admission. The fixture moved the builder to the first store and reconciled with the comparison disabled. The first store then lacked only the derivation. Before dispatch, the fixture reread the same held operation, claimant, assignment and descriptor and queried the second worker again. Its new quote of 1,324,008 bytes matched the three newly registered inputs verified after execution. The grant stayed on the second worker. Neither diagnostic query supplied advice to the scheduler.

Planning cost 1,692 HTTP metadata body bytes per worker in this run. Both later probes returned counts without fetching metadata or archive bodies. Execution served three compressed archive bodies totaling 600,412 bytes at the winner’s endpoint. These counts exclude headers and transport overhead. Neither quote recovers the planner’s original sample or guarantees that the store will remain unchanged until the copy.

:::theorem "worker-footprint-registration-balance" (parent := "worker-locality-implementation") (uses := "worker-footprint-staging, worker-footprint-missing-paths") (lean := "Hydra.Controller.Planning.WorkerLocality.registered, Hydra.Controller.Planning.WorkerLocality.registration_balance, Hydra.Controller.Planning.WorkerLocality.Target.Inventory, Hydra.Controller.Planning.WorkerLocality.Target.Measured.staged_inventory")
For the same assigned direct Start, supply two successful footprint observations of the selected offer. Recover both queries and the staging sequence through the instance claim and handoff. The source check omits contents. The receiver checks contents after the copy request, including registrations already present.

Suppose both measured source tables match the verified receiving closure. Count logical NAR bytes once per path in that closure. The second estimate equals the total for paths absent from the second inventory and present in the verified table. The first estimate plus the size of paths lost between inventories equals the second estimate plus the size of paths gained.

To interpret the readings as planning and pre-copy inventories, supply their order, faithful observations of the same backing stores and stable registrations from the second reading to the copy. Attributing all additions to this copy requires excluding concurrent imports. The measurements remain optional. They establish neither compressed traffic nor continued availability.
:::

:::proof "worker-footprint-registration-balance"
Compare each address in the common table. Each missing address contributes its size. Warming removes that contribution and eviction restores it. Sum over the table and use the actual receiver verification for the final observation.

In `DerivationReplica.lean`, a worker with the complete closure stages successfully even with the cache archives offline. Keep the selector fixed and replace the backing directory with an inaccessible store. The estimate becomes unavailable. Substitute a store with the same registrations but a changed payload of the same length. The estimate returns zero, yet staging fails. Restoring the original backing restores successful staging.
:::

:::theorem "worker-footprint-retries" (parent := "worker-locality-implementation") (uses := "worker-footprint-registration-balance") (lean := "Hydra.Controller.Planning.WorkerLocality.movements, Hydra.Controller.Planning.WorkerLocality.movements_balance")
For the assigned Start above, follow the verified input paths through an ordered list of receiver inventories beginning at the quote. Every present input must agree with the verified metadata. All inputs must be present at the final observation. Count each change of registration once per path at its logical NAR length. Total additions equal the opening quote plus observed losses. The same accounting applies to a union of selected input closures at one destination.

The provider must supply faithful inventories, stable metadata and coverage of changes. Two identical observations can hide eviction and reimport between them. Concurrent copies can share one addition. The observations do not assign it to a particular command.
:::

:::proof "worker-footprint-retries"
Apply the registration balance to adjacent observations. Each intermediate estimate cancels and the final missing sum is zero.

In `WorkerLocality.py`, the winner probe repeats the held calls. The fixture checks each copy’s source URL, destination and derivation against the configured worker and granted jobs. It orders inventory reads around the copy commands while allowing the copies to overlap. `WorkerFootprint.lean --imports` compares the source table with an independently verified receiver closure and checks the observed path changes against the quote. Holding descriptors for the rooted store, store directory and registration database distinguishes a replacement carrying identical input metadata at the same selector. The fixture restores the original before retry. Those identity checks apply only at the sampled boundaries.

With the status of the first copy lost, the warm retry adds nothing to the initial 840 NAR bytes. Evicting the 712-byte derivation raises total additions to 1,552. Completed compressed HTTP archive bodies total 532 and 928 bytes respectively. The two jobs placed together add 3,048 NAR bytes and fetch the shared archive once. Split across stores they add 2,032 bytes each. These body counts exclude metadata and transport overhead. They measure neither elapsed time nor total network traffic.
:::

:::theorem "worker-footprint-retained-inputs" (parent := "worker-locality-implementation") (uses := "worker-footprint-retries, managed-warm-input-retention") (lean := "Hydra.Controller.Planning.WorkerLocality.Target.retained_inventory")
Supply a successful footprint read for the selected grant and a fresh managed Start under the same provisioning and assigned dispatch. The retained-input check uses that derivation and cache. It passes the verified receiving receipt to the registry under the execution occurrence and exact dispatch attachment before local preparation, recheck, claim and handoff. A successful pin has a capture against the original binding.

Require the measured source metadata to match the advertisement and the verified receiving table to match the original binding. For complete registration observations of that retained closure, added NAR bytes equal the quote plus losses. The caller must order the observations and identify the physical stores. A capture alone gives no interval guarantee. Shared paths count once per observed addition. This calculation does not allocate HTTP responses to individual jobs.
:::

:::proof "worker-footprint-retained-inputs"
Resolve the same descriptor at both calls. Follow the managed preflight from advertisement through receiving verification and the attached registry operation. Apply the registration balance using the retained observation's exact metadata.

In `DerivationReplica.lean`, the SQLite worker wraps that preflight to collect garbage and interrupt before claiming. The signed file cache still advertises the derivation with its archives offline. A separate footprint call returns zero. The retained root and metadata match a fresh advertisement. Changing only the operation preserves the occurrence and zero quote, but the registry refuses the conflicting attachment. The original grant stays held and unclaimed. Its retry preserves the reference and executes once. The managed PostgreSQL worker installs the preflight without serving this footprint RPC.
:::

:::theorem "evaluation-input-locality" (parent := "worker-locality-implementation") (uses := "evaluator-input-staging, queue-locality-manifest-trace, worker-footprint-missing-paths") (lean := "Hydra.Evaluator.InputQuote.Clock, Hydra.Evaluator.InputQuote.measure_trace, Hydra.Evaluator.Profiles.Profile.estimateInput, Hydra.Evaluator.Profiles.Profile.estimateInput_binding, Hydra.Evaluator.InputStaging.Route.estimate, Hydra.Evaluator.InputStaging.Route.estimate_observed, Hydra.Store.DerivationFootprint.estimateArtifact, Hydra.Store.DerivationFootprint.estimateArtifact_trace")
A successful `InputQuote.measure` selects exactly one matching profile and one matching staging route. Between ordered clock readings it checks the provisioned journal read-only before and after obtaining the byte count. The quote carries that logical authority, profile key and exact launch binding. The estimate uses the root, hash, size and route that profile preparation would stage. The evaluator queries the supplier’s reference closure and its own daemon registrations under one two-second budget. The supplier must report the pinned root identity. Each reported local registration must match the supplier’s metadata. Count the logical NAR lengths of missing addresses once each.

An unstaged profile supplies no estimate. The root bounds only the declared input. Evaluation may access other files. Supply independent evidence that the route identifies the intended evaluator, that the metadata is faithful and stable and that registrations survive through use. A zero estimate leaves staging and verification mandatory.
:::

:::proof "evaluation-input-locality"
Follow the successful measurement through both journal checks. Recover the selected executable and profile bytes from the guard. Profile preparation returns the staging action for this same artifact and route. Follow the route to both queries. Apply the {bpref "worker-footprint-missing-paths"}[missing path count] to the table that passed the root check.

For a typed price in a {bpref "queue-locality-manifest-trace"}[changed comparison], require that the operator faithfully published this measurement as the decoded observation. Then the named call agrees on logical authority, profile and launch binding and uses the measured count within the checked interval. The file alone cannot establish how the quote was obtained. A successful measurement does not check whether the worker can serve the entire configuration.

In the Linux run of `StagedInput.lean`, both private daemons initially lack a source and its referenced payload. Copy only the payload to B. Run the packaged `hydra-lean-evaluator --estimate-input` command with explicit tool paths. An absent or wrong authority, missing or duplicated route or unavailable measurement yields a failure with empty output. A quotes both lengths. B quotes the root alone. The fixture writes the exact evaluation alternatives and their observations to a protected `localityForecast` file. Omitting B’s row retains A and its one-slot grant. A different journal, altered binding, early start, future finish or both price fields on B also retain A. Including both valid observations selects B and charges its original two slots. The fixture then invokes preparation directly. Only B reaches zero. Withhold the payload archive while keeping its metadata. B still quotes zero but staging fails.

This exercises the file comparison and the evaluator’s staging adapter separately. The scheduler has no live evaluator footprint RPC. No estimate authorizes a launch or measures compressed traffic.
:::

:::theorem "worker-locality-correspondence" (parent := "worker-locality-implementation") (uses := "queue-locality-manifest-trace, worker-locality-grouped-cost, worker-locality-roster-execution, worker-locality-accounting, worker-footprint-staging, worker-footprint-registration-balance, worker-footprint-retries, worker-footprint-retained-inputs, evaluation-input-locality, named-realization-eligibility-correspondence, nix-store-refinement") (tags := "open-obligation")
*Open obligation.* Establish a common observation for independently changing stores. Bind observations to actual stores and consistent derivations across origins. Restores can preserve obsolete labels. Establish distinct stores per claimant, faithful counts and stable metadata and registrations, accounting for changes through admission and launch. Measure verification, compression, shared imports, retries and substitutions on winning grants. The {ref "warm-transfer-checks"}[paired test] counts completed response bodies. Metadata can outweigh archive savings. Neither count measures total traffic.
:::
