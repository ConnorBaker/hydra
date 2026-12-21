import HydraDirectoryScheduler.ExecutorDirectory.Command
import HydraElasticityKubernetesLaws.Directory.ExecutorDirectory
import HydraDirectoryScheduler.ExecutorDirectory.Kubernetes.Command
import HydraDirectoryMemory.ExecutorDirectory.Memory
import HydraDirectoryPostgres.ExecutorDirectory
import HydraDirect.JobsetDispatch
import HydraPlanningFiles.Planning.LocalityFile
import HydraPlanning.Planning.Measured
import HydraSystemLaws.Placement.Planning.RecordingFile.SettledCpu
import HydraPlanningFiles.Planning.RecordingFile
import HydraQueueNix.Planning.WorkerLocality
import HydraSystemLaws.Queue.Planning.WorkerLocality.Alignment
import HydraSystemLaws.Queue.Planning.WorkerLocality.Manifest
import HydraQueueNix.Planning.WorkerLocality.Grouped
import HydraQueueNixLaws.Planning.WorkerLocality.Grouped
import HydraQueueNixLaws.Planning.WorkerLocality.Roster
import HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import HydraEvaluation.PhaseTelemetry
import HydraPlacementRpc.Envelope
import HydraPlacementRpc.Grpc
import HydraPlacementRpcLaws.Grpc.Routes
import HydraPlacementRpcLaws.Grpc
import HydraPlacementRpc.Grpc.Upload
import HydraPlacementRpcLaws.Grpc.Upload
import HydraPlanningLaws.Forecast.PhaseCollection
import HydraPlacementHighs.Highs
import HydraPlanning.PhaseAdvice
import HydraSystemLaws.Placement.RecordingForecast.Selection
import HydraPlacement.Snapshot
import HydraMetering.PhaseRecording
import HydraMeteringDarwin.ProcessTelemetry
import HydraMeteringLinux.SystemdTelemetry
import HydraPlacementLaws.Planning.Binding
import VersoBlueprint
import VersoManual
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
  * {bpref "direct-gateway-placement"}[HiGHS] or {bpref "placement-feasibility"}[first fit]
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

The {ref "queue-admission-adapters"}[queue] reserves capacity. A grant may precede {ref "pool-scaling-adapters"}[activation]. The {bpref "named-authority-exchange"}[worker] still needs launch permission.

## Snapshot planning service
## When may advice change a plan?
## Choosing and checking a planner

:::definition "direct-gateway-placement" (parent := "placement-implementation") (uses := "grpc-snapshot-planner, snapshot-placement-validation, executor-directory") (lean := "Hydra.Controller.JobsetDispatch.Planner, Hydra.Scheduler.Highs.solve, Hydra.Controller.ExecutorDirectory.Provider.localMemory, Hydra.Controller.ExecutorDirectory.Postgres.openProvider, Hydra.Controller.ExecutorDirectory.Command.runFile, Hydra.Controller.ExecutorDirectory.Kubernetes.Command.runFile")
Placement gateways, planners, and executor directories coordinate offer selection and route eligibility before admission rechecks holds under authority locks:

* *Gateway and HiGHS advice.* `JobsetDispatch.Planner` plans outside the pool lock, validates replies, and rechecks capacity under lock. `Hydra.Scheduler.Highs.solve` maximizes placed requests (`2^53 - 1` row bound), restoring original offers and checking binary values and natural charges while recording `termination` separately from `optimalityVerified: false`.
* *In-memory and PostgreSQL executor directories.* `Provider.localMemory` serializes snapshot updates under a mutex; `Postgres.openProvider` binds one reservation history and activation, locking the matching identity through commit across registrations and withdrawals.
* *Operator and Kubernetes directory commands.* `ExecutorDirectory.Command.runFile` checks `named-pins` identities before revision-compared updates; `Kubernetes.Command.runFile` (`refresh-kubernetes`) binds a claimant’s Pod UID to its enrolled realization address when ready without creating routes or granting launch permission.
:::

:::theorem "validated-placement-candidates" (parent := "placement-implementation") (uses := "direct-gateway-placement, snapshot-placement-validation, snapshot-placement-service, aligned-memory-samples") (lean := "Hydra.Scheduler.Snapshot.validate_eq_fast, Hydra.Scheduler.Snapshot.plan_eq_fast, Hydra.Scheduler.PhaseAdvice.Advice.result_refines, Hydra.Controller.Planning.candidates_bound")
Indexed snapshot planning, phase advice, HiGHS interpretation, and candidate recovery preserve hard feasibility and ordered request identities against the reference validator:

* *Indexed equivalence and order sensitivity.* `validate_eq_fast` and `plan_eq_fast` establish compiler-level equality with reservation replay (preserving greedy order dependence and subset restriction `validate_of_restriction`); validated singletons supply the placement premise for fresh grants (`fresh_grant_of_validated_choice`).
* *Phase advice and maximum cardinality.* `PhaseAdvice.Advice.result_refines` ensures that prepared or direct advice preserves hard validity and ordered request IDs, falling back to the incumbent when missing, unavailable, or declined. `maximumCardinality_advice_iff` ties maximum-count exchange existence to empty-plan feasibility, while `Highs.candidate_primal` checks primal objective headers without gating tolerances.
* *Candidate recovery.* `Planning.candidates_bound` and `compare_full_candidates` verify that successful planning recovers typed grant calls in validated request/alternative order from the captured public snapshot (excluding duplicate request IDs).
:::

## Placement inputs and alternatives

:::theorem "fixed-executor-admission" (parent := "placement-implementation") (uses := "validated-placement-candidates, durable-queue-admission, executor-directory, executor-registration, warm-pool-turns") (lean := "Hydra.Controller.LiveAdmission.Routes.guard_run, Hydra.Controller.ExecutorDirectory.Snapshot.routes_iff, Hydra.Controller.ExecutorDirectory.Admission.approved_iff, Hydra.Controller.ExecutorDirectory.Kubernetes.routes_active_iff")
Executor routing filters, directory snapshots, operator registrations, and Kubernetes Pod-UID refreshes admit only active, identity-matched routes prior to authorization:

* *Route guard.* `Routes.guard_run` filters registered placements by batch exclusions and rereads routes before authorization (including pending retries), deferring on absence or read failure while leaving receipt recovery and held charges intact.
* *Directory and registration consistency.* `Provider.localMemory_projected`, `Snapshot.routes_iff`, and `Admission.approved_iff` require matching history/activation identity, active route entry, and host/port/journal compatibility; `Command.register_submitted` traces operator updates through atomic revision comparisons.
* *Kubernetes refresh and drain readback.* `Kubernetes.routes_active_iff` and `Snapshot.stays_disabled` verify that Pod-UID refreshes preserve roster approval on enabled routes and that drained or withdrawn roles defer admission until reopened by a later registration (while leaving prior grants intact).
:::

Platform, capability, and historical-profile signals (as in Tribuchet’s load/memory ranking, `worker-speed-finish`, and Linux CPU-arbiter freeze controls) can restrict eligibility or inform advice, while placement, accounting, and timeout clocks remain separate.

# Planner RPCs and paged uploads
%%%
tag := "planner-rpc-adapters"
%%%

:::group "planner-rpc-implementation"
Planner RPCs and uploads
:::

:::definition "grpc-snapshot-planner" (parent := "planner-rpc-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Envelope.Limits, Hydra.Scheduler.Grpc.registerWithPlanner, Hydra.Scheduler.Grpc.serveH2c, Hydra.Scheduler.Grpc.planOn, Hydra.Scheduler.Grpc.Upload.register, Hydra.Scheduler.Grpc.Upload.planBefore")
`nix run .#hydra-scheduler -- HOST:PORT` serves unary `hydra.scheduler.v1.Scheduler/Plan`, `grpc.health.v1.Health/Check`, and optional paged `SnapshotUpload` over cleartext HTTP/2 (`h2c`):

* *Payload envelopes.* `Envelope.Limits` bounds uncompressed protobuf requests and replies independently (256 KiB default, 4 MiB native decoder ceiling), capping compressed requests at limit + 64 KiB and client receive budgets at reply limit + 64 KiB.
* *Unary and channel calls.* `Grpc.registerWithPlanner` validates snapshot, request, alternative, and machine IDs; callers serialize `planOn` calls on a shared channel, check success trailers, and revalidate decoded plans against the original snapshot.
* *Paged uploads.* `Upload.register` and `Upload.planBefore` coordinate bounded `Begin`, `Append`, `Finish`, `Read`, and `Release` RPCs under one client deadline, correlating handle, snapshot ID, and positions before validating the combined plan.
:::

## Reading one plan across pages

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

## Recovering an interrupted upload
## Validating inputs and finishing the upload

:::theorem "placement-upload-page-origins" (parent := "planner-rpc-implementation") (uses := "snapshot-placement-service, placement-caller-session, placement-upload-session, unary-reply-observation, native-grpc-endpoints") (lean := "Hydra.Scheduler.Grpc.Unary.success_iff, Hydra.Scheduler.Grpc.Channel.checked, Hydra.Scheduler.Grpc.Upload.registered_correspondence, Hydra.Scheduler.Grpc.Upload.plan_correspondence")
Unary `Plan` calls, channel-reused `planOn` invocations, and paged `SnapshotUpload` exchanges (`planBefore` / `planWithFinishRetryBefore`) preserve snapshot validation, ordered request/selection assembly, and service-session refinement under codec and registration correspondence:

* *Unary and window calls.* `Unary.success_iff` and `Channel.checked` verify local preflight, single-message framing (`unaryBody_decoded`), valid snapshot decoding, stream-number advancement on `planOn`, and refusal classification (`paired-placement-refusal` / `window_success`).
* *Upload lifecycle and budgets.* `Upload.Lifetime` enforces idle sweeps, at-most-once solving per handle, 64-hex monotonic handle generation, `Control`/`Read` byte budgets (`withReadBudget_request`), and `FAILED_PRECONDITION`/`NOT_FOUND` guards on incomplete or released handles.
* *Registered upload correspondence.* `Upload.registered_correspondence` and `Upload.plan_correspondence` pair `Begin`, ordered `Append`, optional `Finish` retry (`retryFinish_ok`), contiguous `Read` pages, and `Release` cleanup (`cleanup_after_publish`) with one non-reallocating `(server, table)` history to establish planner conformance (`Placement.Service.Delivered` under first fit) and global/role session projections. Attribution of physical connections and codecs remains a deployment obligation.
:::

# Measuring and forecasting worker load
%%%
tag := "forecast-adapters"
%%%

:::group "forecast-implementation"
Worker measurements and forecasts
:::

## Measuring one execution

:::definition "queue-recording-forecast" (parent := "forecast-implementation") (uses := "validated-placement-candidates, phase-measurement-source, scoped-load-exchange") (lean := "Hydra.Evaluator.PhaseTelemetry.source, Hydra.Usage.PhaseRecording.collectFrom, Hydra.Usage.SystemdTelemetry.attachPinned, Hydra.Usage.Darwin.source, Hydra.Scheduler.PhaseTelemetry.project, Hydra.Scheduler.RecordingForecast.project, Hydra.Controller.Planning.Measured.refineWithCoverage, Hydra.Controller.Planning.RecordingFile.refine")
Worker telemetry adapters, phase collectors, and queue forecast feeders measure elapsed execution intervals and project comparable resource grids for advisory replanning:

* *Platform meters and collectors.* `PhaseTelemetry.source` and `PhaseRecording.collectFrom` collect monotonic elapsed chains (`validateAttribution`, `ManagedIets` marker/binding handoff, `RealizationTelemetry` unit pinning). Linux (`SystemdTelemetry.attachPinned`) reads descendant-inclusive cgroup v2 counters with optional boot/device/inode pinning; macOS (`Darwin.source`) polls `RUSAGE_INFO_V0` with birth-token and Mach timebase checks.
* *Forecast feeds and alignment.* `PhaseTelemetry.project` and `RecordingForecast.project` align partial recordings by reference offset and first-reading lag, projecting interval-mean CPU (milli-threads) and sampled peak gauges onto uniform slots while dropping dimensions unsupported across all offered workers (`CommonDimensions`).
* *Live and file-backed queue refinement.* `Measured.refineWithCoverage` and `RecordingFile.refine` (plus `Baseline.FilePolicy.generate` for metered held-load cuts) check lineage, `originMs ≤ now < validUntilMs` expiry guards, and `"common"` vs `"complete"` grid coverage before invoking the second planner.
:::

## Projecting historical demand
## Aligning partial recordings
## What can recorded CPU usage establish?
## Checking live readings and historical forecasts

:::theorem "recording-settled-cpu" (parent := "forecast-implementation") (uses := "queue-recording-forecast, snapshot-placement-validation") (lean := "Hydra.Usage.PhaseAccounting.collected, Hydra.Usage.PhaseRecording.Allocation.resume_totals, Hydra.Scheduler.RecordingForecast.Offer.cpu_bound, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.checked")
Monotonic sampler chains, resumed collector allocations, projected recording grids, and settled-CPU audits enforce endpoint counter conservation and capacity bounds across measurement, planning, and execution:

* *Sampler chains and resumed billing.* `PhaseAccounting.collected` and `Allocation.resume_totals` preserve elapsed spans and telescope CPU deltas across shared complete boundary readings (rejecting missing/decreasing counters, clock stalls, or replaced incarnations); Linux/macOS reading laws (`ManagedIets.Telemetry.Segment.verified`, `Pin.collect_cpu`, `CpuWindow.total_iff`, `Darwin.checkedReading_iff`) bind retained samples to markers, scopes, and epochs.
* *Forecast slots and held load.* `RecordingForecast.Offer.cpu_bound` and `HeldLoad.cpu_cell_iff` bound recorded CPU microseconds by `∑ rate × width`, track paused/frozen intervals (`Pause.slot_bound`), and reject expired or incomplete projections (`complete` requires all configured slots).
* *File-backed planner and settlement audits.* `RecordingFile.changed_manifest`, `changed_rates`, `auditCpu_iff`, `Run.fits_selected`, and `SettledCpu.Observation.checked` tie changed placements back to ordered file reads, verify `1000 × recorded_cpu ≤ ∑ rate × width ≤ ∑ spare × width` across every alternative and slot, and check post-run settled rosters against the planned capacity limits.
:::

:::theorem "managed-evaluation-phase-attachment" (parent := "forecast-implementation") (uses := "queue-recording-forecast, recording-settled-cpu") (tags := "open-obligation")
*Open obligation.* Establish the physical premises of {bpref "recording-settled-cpu"}[checked interval replay] across restarts. A journal begin can precede spawn failure. An earlier producer can survive evaluator restart. In `ManagedEvalJobs.lean` a replacement directory presents the same invocation and path with CPU increasing from 71 to 106. The pinned handles alone still read 71. The additional directory check stops the original reader. The replacement reader sees 106 under a different scope. Neither its scope nor a path-only scope reopens the original interval. Historical replay under the original scope still works without consulting the current service.

In the {ref "managed-iets-recording-check"}[Linux guest], replacing the evaluator listener after the first report preserved the capture owner, Iets process, command cgroup and original grant. After only the fixture’s detached descendant remained in the group, another listener replacement preserved the same charge. The guest observed release after the group drained. This run kept the same manager and protected histories throughout.

The {ref "managed-iets-recording-check"}[extended Linux check] audited 24 intervals while the first report was visible, the journal was open and the original grant remained charged. Independent reads bracketed a sample before listener replacement and another after replacement and the CPU burst. The driver observed the same detached capture process, command invocation and meter epoch at the checked points. The audit covers the recorded prefix.

Justify continuity between {bpref "recording-settled-cpu"}[the two manager observations], binding publication and later samples. Protect the command directory and retain the {bpref "recording-settled-cpu"}[first meter binding] across observer retries. Absence permits first attachment, so deletion, rollback or a legacy capture without the file can admit another meter. The hard link alone gives no power-loss guarantee. Historical replay still uses independently pinned evidence. Keep an independent record of the original scope, epoch and admission. Justify coverage of the actual producers for the {bpref "recording-settled-cpu"}[optional audit]. Attribute the {bpref "recording-settled-cpu"}[per-reading audit] brackets independently to their actual time, invocation and uninterrupted meter epoch. Checks can miss replacement before attachment, a swap reversed between observations or reuse of an inode on the same device and boot. A matching directory alone cannot establish who opened or used it.

Protect the marker and recording and establish manager identity, cgroup membership and clock and counter semantics. Linux reads CPU, memory and the timestamp sequentially. Work delegated outside the service, including Nix daemon builds, needs separate accounting.
:::

:::theorem "macos-realization-telemetry" (parent := "forecast-implementation") (uses := "queue-recording-forecast, recording-settled-cpu") (tags := "open-obligation")
*Open obligation.* Establish the supervisor’s launch binding to the admitted execution and retire the source with that child across retries and restarts. The process meter excludes descendants and delegated builds. Missing members invalidate unaccounted population readings. Population CPU must include departed members. Terminal `wait4` totals and largest-process RSS cannot substitute for live metrics. Tribuchet illustrates reaped usage and owned-UID sampling. [Reaped usage](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/rusage.rs#L1-L24) [Footprint sample](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/darwin.rs#L143-L171)
:::

:::theorem "recording-forecast-correspondence" (parent := "forecast-implementation") (uses := "queue-recording-forecast, recording-settled-cpu, managed-evaluation-phase-attachment") (tags := "open-obligation")
*Open obligation.* Establish history availability, comparable events and scopes, concurrent baseline coverage and locality of demand. Model shared demand separately. Establish when the installation supplies the original inputs for {bpref "recording-settled-cpu"}[replay of every projected alternative], when those alternatives cover all required placements and when the grid aligns with the actual start. Establish the origin of the readings and rule out double counting between held and proposed work. The {bpref "recording-settled-cpu"}[worker settlement check] requires independent evidence of the complete physical roster, truthful separation and elapsed clock calibration. Dropping incompatible slots or ending the grid early can omit the busiest phase. Physical limits require reservations and enforcement.
:::

# Comparing worker stores
%%%
tag := "store-comparison-adapters"
%%%

:::group "worker-locality-implementation"
Worker store comparisons
:::

Count missing bytes. A large builder and a small data file each add one path.

:::definition "queue-worker-locality" (parent := "worker-locality-implementation") (uses := "queue-recording-forecast, nix-cited-publication-bridge") (lean := "Hydra.Controller.Planning.LocalityFile.refine, Hydra.Controller.Planning.WorkerLocality.refine, Hydra.Controller.Planning.WorkerLocality.Grouped.refine, Hydra.Controller.Planning.WorkerLocality.Roster.refine, Hydra.Controller.DurableQueue.WorkerComparison")
Queue locality adapters compare missing uncompressed NAR bytes across candidate workers and evaluator staging environments while preserving original hard capacity and eligibility bindings:

* *File-backed locality forecast.* `LocalityFile.refine` (and `refineWithInput`) reads a lineage- and expiry-pinned `localityForecast` JSON manifest binding offers to `transferBytes` or `evaluationInput` observations (`hydra-evaluator-worker --estimate-input`).
* *Live worker gRPC probes.* `WorkerLocality.refine` (`perOffer` default) queries realization endpoints over gRPC for per-offer missing NAR bytes; `WorkerLocality.Grouped.refine` (`perStore`) checks grouped destination probes when distinct claimant store pins are present.
* *Joint roster minimum.* `WorkerLocality.Roster.refine` checks an assignment budget, queries missing path sets under a scoped observation window (optionally enforcing `commonSource`), and selects a hard-valid plan minimizing joint missing NAR bytes per receiving store.
:::

## Comparing individual offers
## What does a worker measure?
## Counting shared inputs once per store
## Relating an estimate to staging

:::theorem "worker-locality-roster-execution" (parent := "worker-locality-implementation") (uses := "queue-worker-locality, validated-placement-candidates, durable-jobset-evaluator-adapter, named-realization-eligibility") (lean := "Hydra.Controller.Planning.LocalityFile.changed_manifest, Hydra.Controller.Planning.WorkerLocality.Grouped.refine_changed, Hydra.Controller.Planning.WorkerLocality.Roster.candidates_trace, Hydra.Controller.Planning.WorkerLocality.movements_balance")
File-backed locality comparison, live scalar/grouped worker footprint probes, joint roster minimization, and pre-copy inventory tracking preserve hard feasibility and account for logical NAR additions across retries:

* *Strict cost improvement and hard preservation.* `Locality.prefer_spec`, `LocalityFile.changed_manifest`, and `WorkerLocality.refine_changed` preserve ordered request IDs and hard validity while strictly lowering the summed missing bytes within the half-open `originMs ≤ now < validUntilMs` window.
* *Challenged gRPC probes and grouped/roster minimization.* `Footprint.decodeReply_exact`, `Grpc.Exchange.observed`, and `Grpc.Group.measured` bind 32-byte challenged requests to bounded counts (`estimateGroup_trace` deduplicating shared dependencies per store); `Grouped.moved_cost` and `Roster.candidates_trace` (`commonSource`, `minimum_checked`) minimize joint missing bytes across all hard-valid placements under a coherent inventory.
* *Staging and evaluator-input accounting.* `Target.Measured.staged_start`, `registration_balance`, `movements_balance`, `Target.retained_inventory`, and `InputQuote.measure_trace` relate opening quotes and store inventory losses/additions through retries and managed preflight retention.
:::

:::theorem "worker-locality-correspondence" (parent := "worker-locality-implementation") (uses := "queue-worker-locality, worker-locality-roster-execution, named-realization-eligibility-correspondence, nix-store-refinement") (tags := "open-obligation")
*Open obligation.* Establish a common observation for independently changing stores. Bind observations to actual stores and consistent derivations across origins. Restores can preserve obsolete labels. Establish distinct stores per claimant, faithful counts and stable metadata and registrations, accounting for changes through admission and launch. Measure verification, compression, shared imports, retries and substitutions on winning grants. The {ref "warm-transfer-checks"}[paired test] counts completed response bodies. Metadata can outweigh archive savings. Neither count measures total traffic.
:::
