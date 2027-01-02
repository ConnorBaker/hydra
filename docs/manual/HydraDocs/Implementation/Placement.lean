import HydraDirectoryScheduler.ExecutorDirectory.Command
import HydraElasticityKubernetesLaws.Directory.ExecutorDirectory
import HydraDirectoryScheduler.ExecutorDirectory.Kubernetes.Command
import HydraDirectoryMemory.ExecutorDirectory.Memory
import HydraDirectoryPostgres.ExecutorDirectory
import HydraDirectLaws.JobsetDispatch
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
import HydraSystemLaws.Placement.RecordingForecast.Rate
import HydraPlacement.Snapshot
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Telemetry.Report
import HydraMetering.PhaseRecording
import HydraMeteringDarwin.ProcessTelemetry
import HydraMeteringDarwinLaws.ProcessTelemetry
import HydraMeteringLinux.SystemdTelemetry
import HydraMeteringLinuxLaws.SystemdTelemetry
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

A planner selects offers from one {ref "admission-interface"}[snapshot]. Validation establishes feasibility for its stated limits and charges. The {ref "check-planner"}[planner checks] exercise this boundary.

:::table +header
* * Operation
  * Implementation
  * Limit
* * Validate a plan
  * {bpref "snapshot-placement-validation"}[Snapshot validator]
  * Supplied inventory
* * Choose offers
  * {bpref "direct-gateway-placement"}[HiGHS] or {bpref "snapshot-placement-validation"}[first fit]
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

The {bpref "durable-queue-admission"}[remote queue client] sends bounded windows through `Plan`. Only the reference server offers positional uploads, enabled by `--upload-bytes`. The placement API supplies snapshots and plans. The `placement-rpc-config` package owns the adapter’s endpoint configuration and byte limits.

# Build placement and worker supervision
%%%
tag := "build-placement-and-supervision"
%%%

:::group "placement-implementation"
Placement advice and validation
:::

The {ref "queue-admission-adapters"}[queue] reserves capacity. A grant may precede {ref "pool-scaling-adapters"}[activation]. The {bpref "named-authority-exchange"}[worker] still needs launch permission.

:::definition "direct-gateway-placement" (parent := "placement-implementation") (uses := "grpc-snapshot-planner, snapshot-placement-validation, executor-directory") (lean := "Hydra.Controller.JobsetDispatch.Planner, Hydra.Scheduler.Highs.solve, Hydra.Controller.ExecutorDirectory.Provider.localMemory")
Placement gateways, planners, and executor directories coordinate offer selection and route eligibility before admission rechecks holds under authority locks:

* *Gateway and HiGHS advice.* `JobsetDispatch.Planner` plans outside the pool lock, validates replies, and rechecks capacity under lock. The default HiGHS objective favors placing more requests. The executable `Highs.interpretSolution` checks the primal columns, the objective against selected weights and the candidate against the snapshot. Solver termination is not a proof of optimality.
* *In-memory and PostgreSQL executor directories.* `Provider.localMemory` serializes snapshot updates under a mutex; `Postgres.openProvider` binds one reservation history and activation, locking the matching identity through commit across registrations and withdrawals.
* *Operator and Kubernetes directory commands.* `ExecutorDirectory.Command.runFile` checks `named-pins` identities before revision-compared updates; `Kubernetes.Command.runFile` (`refresh-kubernetes`) binds a claimant’s Pod UID to its enrolled realization address when ready without creating routes or granting launch permission.
:::

:::theorem "direct-one-slot-choice" (parent := "placement-implementation") (uses := "direct-gateway-placement, snapshot-placement-validation") (lean := "Hydra.Controller.JobsetDispatch.Offers.firstFit_eq, Hydra.Controller.JobsetDispatch.Offers.choose_eq")
One local call consumes one slot of its own worker. After checking every baseline and the request schema, the first free eligible position gives the same machine, deferral or error as validated reference planning. The shared width witness is not a price. Advisory planners still receive full charge vectors. Neither selection reserves capacity: the pool checks the charge under its mutex and retries on contention.
:::

:::theorem "placement-schema-preflight" (parent := "placement-implementation") (uses := "snapshot-placement-service") (lean := "Hydra.Scheduler.Snapshot.validate_empty, Hydra.Scheduler.Snapshot.checked_baseline")
A synthetic empty plan with the snapshot’s own ID has exactly the schema check’s result, including the first error. A checked baseline already fits before any selections. Unary RPC, upload, forecast and solver preflights need no dummy plan. An actual empty reply with a foreign ID must still fail validation.
:::

:::theorem "validated-placement-candidates" (parent := "placement-implementation") (uses := "direct-gateway-placement, checked-placement-load, snapshot-placement-service, scoped-cpu-accounting") (lean := "Hydra.Scheduler.Snapshot.validate_eq_fast, Hydra.Scheduler.Snapshot.plan_eq_fast, Hydra.Scheduler.PhaseAdvice.Advice.result_refines, Hydra.Controller.Planning.candidates_bound")
The validator and first-fit planner agree with their reference definitions, including errors. The validator retains the request table built by the schema check. A successful check without its link to that table cannot justify a lookup. Validation allows reordered subsets. First fit follows the supplied request and alternative order. For a valid incumbent, `Advice.result_refines` preserves hard validity and ordered request IDs. Missing, unavailable and declined comparisons retain the incumbent. A bare effect from a custom refiner proves neither a planner invocation nor a transfer saving or grant.

`Planning.candidates_bound` recovers an actual successful planner call, a valid incumbent and a valid final plan bound to the returned grant calls. The selected request IDs are unchanged and in order; their alternatives may differ. The {bpref "snapshot-placement-validation"}[grant authority] still checks its own premises.
:::

:::definition "checked-forecast-incumbent" (parent := "placement-implementation") (uses := "validated-placement-candidates") (lean := "Hydra.Scheduler.PhaseAdvice.Incumbent, Hydra.Scheduler.PhaseAdvice.Incumbent.prepare")
The refiner receives an incumbent validated against this exact snapshot. A matching snapshot ID alone does not establish that the held loads agree. `Incumbent.prepare` carries evidence that checking the raw first reply would produce this same comparison.
:::

:::theorem "projection-work-order" (parent := "placement-implementation") (uses := "checked-forecast-incumbent, checked-placement-load") (lean := "Hydra.Scheduler.PhaseAdvice.Comparison.projection_checked, Hydra.Scheduler.Snapshot.checked_alternatives, Hydra.Scheduler.Snapshot.validate_iff_constraints")
The checked projection follows the incumbent’s request order, which can select a reordered subset of the original snapshot. Test the reply against those positions, including request ID, kind, the complete offered alternative and joint capacity. Only then use the alternative ID within its own source request to recover the original charges. The comparison keeps one reference per selected request while awaiting the reply, not another request index. Different requests can use the same alternative ID.
:::

:::theorem "projected-reply-decision" (parent := "placement-implementation") (uses := "projection-work-order") (lean := "Hydra.Scheduler.PhaseAdvice.finishObserved_eq, Hydra.Scheduler.PhaseAdvice.finishObserved_valid")
The hard prefix of every valid reply is feasible, even for a subset or permutation. Advice additionally requires the same ordered work. Missing projection or reply gives `unavailable`; invalid or differently ordered work gives `declined`. Otherwise exact equality of the restored plan and incumbent distinguishes `preserved` from `changed`. Even with zero hard columns, reject an understated forecast charge.
:::

:::theorem "prepared-placement-decision" (parent := "placement-implementation") (uses := "projected-reply-decision") (lean := "Hydra.Scheduler.PhaseAdvice.Advice.compared_result, Hydra.Scheduler.PhaseAdvice.Advice.compared_changed, Hydra.Scheduler.Locality.prefer_changed")
For a prepared comparison, `Advice.compared_result` ties the checked decision to this snapshot, incumbent and optional reply. A change requires a valid projected reply and restoration to a different hard plan. For empty work `Advice.result` omits the effect. Consumers can use the same checked proposal without repeating validation. Pricing and the time window are separate checks; custom advice alone is not evidence of a second planner call.
:::

## Placement inputs and alternatives

:::theorem "captured-first-calls" (parent := "placement-implementation") (uses := "validated-placement-candidates") (lean := "Hydra.Controller.Planning.candidates_mem, Hydra.Controller.LiveAdmission.Inventory.batch_enrolled, Hydra.Controller.LiveAdmission.realizations_kind, Hydra.Controller.LiveAdmission.Inventory.mask_enrolled")
`candidates_mem` identifies each whole call in the original capture. Replaying the same plan against a different capture with identical public fields can name a different operation. Every call returned by a successful live batch is the first call of an original placement, even after filtering, comparison or replanning. Native work contains only realizations; masking retired operations creates no new placement.
:::

:::theorem "recovered-first-calls" (parent := "placement-implementation") (uses := "captured-first-calls") (lean := "Hydra.Controller.LiveAdmission.firstCalls_of_enrolled, Hydra.Controller.LiveAdmission.offeredFirst_eq")
On such a call the full inventory lookup would succeed if all source kinds are admitted. The converse fails: a registered placement can lose its route or be omitted by the planner. A pending preparation can predate the capture. Recovery checks the *whole* original call, not just its generation or operation. A takeover cannot be a first call; rejecting it after inventory acquisition need not force the index. Neither a receipt lookup nor this membership test proves permission to submit.
:::

:::theorem "fixed-executor-admission" (parent := "placement-implementation") (uses := "recovered-first-calls, durable-queue-admission, executor-directory, executor-registration, warm-pool-turns") (lean := "Hydra.Controller.LiveAdmission.Routes.guard_run, Hydra.Controller.ExecutorDirectory.Snapshot.routes_iff, Hydra.Controller.ExecutorDirectory.Kubernetes.routes_active_iff, Hydra.Controller.LiveAdmission.firstCalls_eq")
* *Enrollment.* `firstCalls_eq` checks whole first-call membership in an immutable inventory, including distinct alternatives under repeated keys. The native gateway and full SQLite sweep need no second index for fresh selections. Paged SQLite checks the source by key for both fresh and pending calls: a changed descriptor visible at the authorization read prevents preparation. The provider must keep enrollment immutable through commit. The binding check verifies identities, not row contents. Current eligibility, withdrawals, binding checks and the authority’s decision are separate observations.
* *Route guard.* `Routes.guard_run` invokes authorization on the same submission only after an affirmative route observation. A negative answer or reader failure defers in the state left by that reader.
* *Directory.* `Snapshot.routes_iff` requires the expected identity, resolved role, a non-draining entry and approval. For a resolved role, `Kubernetes.routes_active_iff` characterizes an exact active entry by agreement of *every* approval policy. One address-only policy need not distinguish two Pod identities. See the {bpref "executor-directory"}[revision checks] for directory updates.
:::

Platform, capability, and historical-profile signals (as in Tribuchet’s load/memory ranking, `worker-speed-finish`, and Linux CPU-arbiter freeze controls) can restrict eligibility or inform advice, while placement, accounting, and timeout clocks remain separate.

# Planner RPCs and paged uploads
%%%
tag := "planner-rpc-adapters"
%%%

:::group "planner-rpc-implementation"
Planner RPCs and uploads
:::

:::definition "grpc-snapshot-planner" (parent := "planner-rpc-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Grpc.registerWithPlanner, Hydra.Scheduler.Grpc.serveH2c, Hydra.Scheduler.Grpc.planOn")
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

:::theorem "placement-upload-page-origins" (parent := "planner-rpc-implementation") (uses := "snapshot-placement-service, placement-caller-session, unary-reply-observation, native-grpc-endpoints") (lean := "Hydra.Scheduler.Grpc.Unary.success_iff, Hydra.Scheduler.Grpc.Channel.checked, Hydra.Scheduler.Grpc.Upload.plan_correspondence")
Unary `Plan` calls, channel-reused `planOn` invocations, and paged `SnapshotUpload` exchanges (`planBefore` / `planWithFinishRetryBefore`) preserve snapshot validation, ordered request/selection assembly, and service-session refinement under codec and registration correspondence:

* *Unary and window calls.* `Unary.success_iff` and `Channel.checked` verify local preflight, single-message framing (`unaryBody_decoded`), valid snapshot decoding, stream-number advancement on `planOn`, and refusal classification (`paired-placement-refusal` / `window_success`).
* *Upload lifecycle and budgets.* `Upload.Lifetime` enforces idle sweeps, at-most-once solving per handle, 64-hex monotonic handle generation, `Control`/`Read` byte budgets, and `FAILED_PRECONDITION`/`NOT_FOUND` guards on incomplete or released handles.
* *Registered upload correspondence.* `Upload.registered_correspondence` and `Upload.plan_correspondence` pair `Begin`, ordered `Append`, optional `Finish` retry (`retryFinish_ok`), contiguous `Read` pages, and `Release` cleanup with one non-reallocating `(server, table)` history to establish planner conformance (`Placement.Service.Delivered` under first fit) and global/role session projections. Attribution of physical connections and codecs remains a deployment obligation.
:::

# Measuring and forecasting worker load
%%%
tag := "forecast-adapters"
%%%

:::group "forecast-implementation"
Worker measurements and forecasts
:::

## Measuring one execution

:::definition "queue-recording-forecast" (parent := "forecast-implementation") (uses := "validated-placement-candidates, placement-snapshot-interface, snapshot-placement-service") (lean := "Hydra.Usage.PhaseRecording.collectFrom, Hydra.Scheduler.RecordingForecast.project, Hydra.Controller.Planning.RecordingFile.refine")
Worker telemetry adapters, phase collectors, and queue forecast feeders measure elapsed execution intervals and project comparable resource grids for advisory replanning:

* *Platform meters and collectors.* `PhaseTelemetry.source` and `PhaseRecording.collectFrom` collect monotonic elapsed chains (`validateAttribution`, `ManagedIets` marker/binding handoff, `RealizationTelemetry` unit pinning). Linux (`SystemdTelemetry.attachPinned`) reads descendant-inclusive cgroup v2 counters with optional boot/device/inode pinning; macOS (`Darwin.source`) polls `RUSAGE_INFO_V0` with birth-token and Mach timebase checks.
* *Forecast feeds and alignment.* `PhaseTelemetry.project` uses the supplied grid and keeps only complete offer rows under a complete held baseline. `RecordingForecast.project` aligns recordings by offer and recording offsets and retains common supported metric slots across the offered destinations (`CommonDimensions`). A missing reading is not a zero charge.
* *Live and file-backed queue refinement.* `Measured.refineWithCoverage` and `RecordingFile.refine` (plus `Baseline.generate` for metered held-load cuts) check lineage, `originMs ≤ now < validUntilMs` expiry guards, and `"common"` vs `"complete"` grid coverage before invoking the second planner.
:::

:::theorem "recording-meter-sources" (parent := "forecast-implementation") (uses := "queue-recording-forecast") (lean := "Hydra.Usage.PhaseAccounting.collected, Hydra.Usage.PhaseRecording.Allocation.resume_totals, Hydra.Usage.SystemdTelemetry.pinned, Hydra.Usage.Darwin.process_telemetry_refinement")
Successful nonempty collection retains the source labels and a chain of consecutive readings (`PhaseAccounting.collected`). Resuming at a fresh offset and redelivering the checked batch preserves each owner's two shares (`Allocation.resume_totals`). On Linux, `SystemdTelemetry.pinned` brackets counter opening with matching invocation and configured directory checks, not continuous monitoring. The Darwin adapter checks process identity and retires an exited child (`process_telemetry_refinement`).
:::

:::theorem "recording-offset" (parent := "forecast-implementation") (uses := "recording-meter-sources") (lean := "Hydra.Usage.PhaseAccounting.acquired, Hydra.Usage.PhaseAccounting.recorded")
For a nonempty capture the starting timestamp comes from the chain’s first accepted reading. A successful event-relative recording uses the supplied source’s first read, with `first.clockUsec = event + recording.offsetUsec`. The implementation treats a later pre-event reading as source loss, not a stalled clock. The initial delay is not a measured interval. The provider must bind the event and meter to the same occurrence and clock.
:::

:::theorem "recording-settled-cpu" (parent := "forecast-implementation") (uses := "recording-meter-sources, queue-recording-forecast, snapshot-placement-validation") (lean := "Hydra.Scheduler.RecordingForecast.Offer.cpu_bound, Hydra.Usage.Pause.slot_bound, Hydra.Controller.Planning.RecordingFile.SettledCpu.forecast_correspondence, Hydra.Controller.Planning.RecordingFile.SettledCpu.Observation.checked")
* *Recorded CPU.* For a successfully selected recording aligned at the grid origin and tiled by a nonempty CPU series on its destination worker with successful cells, `Offer.cpu_bound` gives `used × 1000 ≤ ∑ rate × slotWidth`. For a successful local CPU cell and duration split, `Pause.slot_bound` bounds an overlapping sampled interval using its paused plus eligible duration. An unselected offer need not fit spare capacity.
* *Settled CPU.* A changed file-backed refinement identifies a validated comparison plan and ties successfully replayed rates to its input (`forecast_correspondence`). When the settled observation checks those same inputs and plan, `Observation.checked` bounds each slot's combined owner bill: `∑ paid × 1000 ≤ limit × slotWidth`.
:::

# Comparing worker stores
%%%
tag := "store-comparison-adapters"
%%%

:::group "worker-locality-implementation"
Worker store comparisons
:::

Count missing bytes. A large builder and a small data file each add one path.

:::definition "queue-worker-locality" (parent := "worker-locality-implementation") (uses := "queue-recording-forecast, nix-cited-publication-bridge") (lean := "Hydra.Controller.Planning.LocalityFile.refine, Hydra.Controller.Planning.WorkerLocality.refine, Hydra.Controller.Planning.WorkerLocality.Roster.refine, Hydra.Controller.Planning.WorkerLocality.Roster.selectPlan")
Queue locality adapters compare missing uncompressed NAR bytes across candidate workers and evaluator staging environments while preserving original hard capacity and eligibility bindings:

* *File-backed locality forecast.* `LocalityFile.refine` (and `refineWithInput`) reads a lineage- and expiry-pinned `localityForecast` JSON manifest binding offers to `transferBytes` or `evaluationInput` observations (`hydra-evaluator-worker --estimate-input`).
* *Live worker gRPC probes.* `WorkerLocality.refine` (`perOffer` default) queries realization endpoints over gRPC for per-offer missing NAR bytes; `WorkerLocality.Grouped.refine` (`perStore`) checks grouped destination probes when distinct claimant store pins are present. The listener checks each canonical member, the common invocation and the ordered envelope before passing the decoded jobs to one observer. A repeated request-generation key is invalid, but distinct keys can cite the same derivation. A missing estimate is not a measured zero.
* *Bounded roster comparison.* `WorkerLocality.Roster.refine` takes the checked incumbent, checks an assignment budget, queries missing path sets under a scoped observation window (optionally enforcing `commonSource`), and compares valid assignments for the incumbent requests. It counts a shared path once per claimant and changes the incumbent only for a strict decrease. This is not a search over all feasible request sets.
:::

:::theorem "worker-locality-roster-execution" (parent := "worker-locality-implementation") (uses := "queue-worker-locality, validated-placement-candidates, durable-jobset-evaluator-adapter, fresh-admission-after-error") (lean := "Hydra.Controller.Planning.LocalityFile.changed_manifest, Hydra.Controller.Planning.WorkerLocality.Roster.candidates_trace, Hydra.Controller.Planning.WorkerLocality.correspondence, Hydra.Controller.Planning.WorkerLocality.movements_balance")
Changing a valid plan via a file requires the pinned comparison. Pricing prepares one lookup over the accepted readings, scanning small batches and indexing larger ones. Each enumerated combination comes from the checked incumbent’s request groups, so pricing checks only the joint load for each combination. The trace agrees with `selectPlan`, which uses full validation. Neither a reading alone nor separate per-offer checks imply joint feasibility. Roster candidates retain validated calls and a changed plan requires a checked, released observation window; this trace result does not prove a global optimum. For the same assigned dispatch and direct managed launch, a successful probe and fresh start align the measured and staged derivation and store. On a complete trace of one closure, logical additions equal the initial quote plus intervening losses. Physical overhead is separate; the {ref "warm-transfer-checks"}[paired test] counts completed response bodies.
:::

:::theorem "charged-footprint-selection" (parent := "worker-locality-implementation") (uses := "worker-locality-roster-execution") (lean := "Hydra.Controller.Planning.WorkerLocality.Target.selected_probe")
The checked selection comes from the captured charged descriptor (`Target.selected_probe`), not a caller-supplied store path. This identifies the proposed job; it neither proves that the receiving store supplied a reading nor authorizes execution.
:::

:::theorem "grouped-probe-comparison" (parent := "worker-locality-implementation") (uses := "queue-worker-locality, validated-placement-candidates") (lean := "Hydra.Scheduler.Locality.Grouped.covered_iff, Hydra.Scheduler.Locality.Grouped.improves_spec, Hydra.Controller.Planning.WorkerLocality.Grouped.refine_changed, Hydra.Scheduler.Locality.Grouped.improves_cost")
A move from a valid incumbent requires the actual additive comparison, a strictly smaller sum of checked group readings and a final lineage check before expiry. Two comparisons for the same claimant fail. A root shared by both plans at that claimant must have the same scalar reading even when totals fall. To infer fewer missing NAR bytes counted once per store and path, one inventory must account for both plans and the omitted common groups must be disjoint from the changed stores. Two distinct pins on one physical store do not establish that premise.
:::
