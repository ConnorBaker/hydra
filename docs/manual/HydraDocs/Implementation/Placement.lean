import Grpc.Health
import Hydra.Agent.ExecutionBoundary
import Hydra.Agent.Grpc.Footprint
import Hydra.Agent.Grpc.Footprint.Group
import Hydra.Agent.LaunchScope.Preparation
import Hydra.Agent.NixExecutionBoundary
import Hydra.Agent.RealizationTelemetry
import Hydra.Controller.DurableQueue
import Hydra.Controller.JobsetDispatch
import Hydra.Controller.Planning
import Hydra.Controller.Planning.Baseline
import Hydra.Controller.Planning.LocalityFile
import Hydra.Controller.Planning.Measured
import Hydra.Controller.Planning.RecordingFile
import Hydra.Controller.Planning.Scope
import Hydra.Controller.Planning.WorkerLocality
import Hydra.Controller.Planning.WorkerLocality.Alignment
import Hydra.Controller.Planning.WorkerLocality.Grouped
import Hydra.Controller.Planning.WorkerLocality.Grouped.Cost
import Hydra.Controller.Planning.WorkerLocality.Grouped.Groups
import Hydra.Controller.Planning.WorkerLocality.Grouped.Trace
import Hydra.Controller.Planning.WorkerLocality.Grpc
import Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange
import Hydra.Controller.Planning.WorkerLocality.Grpc.Group
import Hydra.Controller.Planning.WorkerLocality.Trace
import Hydra.Evaluator.ManagedIets
import Hydra.Evaluator.ManagedIets.Descriptor
import Hydra.Evaluator.ManagedIets.Detached
import Hydra.Evaluator.ManagedIets.Telemetry
import Hydra.Evaluator.PhaseTelemetry
import Hydra.Evaluator.Usage.Execution
import Hydra.Hex.Injective
import Hydra.Protocol.PlacementUpload
import Hydra.Scheduler.CommonDimensions
import Hydra.Scheduler.Envelope
import Hydra.Scheduler.ForecastGuard
import Hydra.Scheduler.Grpc
import Hydra.Scheduler.Grpc.Upload.Allocation
import Hydra.Scheduler.Grpc.Upload.Correspondence
import Hydra.Scheduler.Grpc.Upload.Delivery
import Hydra.Scheduler.Grpc.Upload.Finish
import Hydra.Scheduler.Grpc.Upload.Global
import Hydra.Scheduler.Grpc.Upload.History
import Hydra.Scheduler.Grpc.Upload.Input
import Hydra.Scheduler.Grpc.Upload.Lifetime
import Hydra.Scheduler.Grpc.Upload.Ordered
import Hydra.Scheduler.Grpc.Upload.Provenance
import Hydra.Scheduler.Grpc.Upload.Read
import Hydra.Scheduler.Grpc.Upload.Response
import Hydra.Scheduler.Grpc.Upload.Server
import Hydra.Scheduler.Grpc.Upload.Session
import Hydra.Scheduler.Grpc.Upload.Table
import Hydra.Scheduler.Grpc.Upload.Trace
import Hydra.Scheduler.Grpc.Upload.Transaction
import Hydra.Scheduler.HeldLoad
import Hydra.Scheduler.Highs
import Hydra.Scheduler.Locality
import Hydra.Scheduler.Locality.Coverage
import Hydra.Scheduler.Locality.Grouped
import Hydra.Scheduler.Locality.Grouped.Cost
import Hydra.Scheduler.Locality.Grouped.Coverage
import Hydra.Scheduler.PhaseAdvice
import Hydra.Scheduler.PhaseTelemetry
import Hydra.Scheduler.Placement
import Hydra.Scheduler.Placement.Refinement
import Hydra.Scheduler.Placement.Validation
import Hydra.Scheduler.PlacementComposition
import Hydra.Scheduler.RecordingForecast
import Hydra.Scheduler.RecordingForecast.Duration
import Hydra.Scheduler.RecordingForecast.Rate
import Hydra.Scheduler.RecordingForecast.Selection
import Hydra.Scheduler.Snapshot
import Hydra.Usage.Pause
import Hydra.Usage.PhaseAccounting
import Hydra.Usage.PhaseAlignment
import Hydra.Usage.PhaseProfile
import Hydra.Usage.PhaseProjection
import Hydra.Usage.PhaseRecording
import Hydra.Usage.SystemdTelemetry
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Placement advice" =>

A planner chooses among the alternatives in a {ref "placement-snapshots"}[snapshot]. The service validates proposals against that snapshot. Estimates of load or missing inputs can influence which proposal the caller prefers. The {ref "check-planner"}[planner checks] cover the proposal. Reserving capacity requires a separate grant.

# Build placement and worker supervision
%%%
tag := "build-placement-and-supervision"
%%%

:::group "placement-implementation"
Placement advice and validation
:::

A planner proposes a placement. The {ref "queue-admission-adapters"}[queue] must still reserve capacity and the {bpref "named-instance-claim"}[worker] must claim permission to start. A grant can precede {ref "pool-scaling-adapters"}[worker activation].

:::theorem "finite-placement-validation" (parent := "placement-implementation") (uses := "placement-feasibility, placement-feasibility-composition") (lean := "Hydra.Scheduler.Placement.plan_valid, Hydra.Scheduler.Placement.validate_iff")
The validator accepts a supplied batch exactly when the selections are offered, have distinct work identities, and remain admissible in the simulated states left by earlier selections. The finite reference planner visits work in supplied order and selects the first fitting offer for each identity. It satisfies the same contract.
:::

:::theorem "greedy-placement-order" (parent := "placement-implementation") (uses := "finite-placement-validation") (lean := "Hydra.Scheduler.Placement.reordered_plans_admit_different_work")
With two one-slot workers, the greedy planner can put a flexible job on the only worker eligible for a restricted job. Processing the restricted job first lets the flexible job use the second worker so both fit.
:::

:::theorem "executable-placement-grant" (parent := "placement-implementation") (uses := "finite-placement-validation, validated-placement-grant") (lean := "Hydra.PlacementAuthority.fresh_grant_of_validated_choice")
The validator's correspondence supplies the placement premise of a fresh grant when the checked singleton matches the exact grant request and the validator sees the authority's current state. A successful comparison installs the assignment. The {bpref "sql-unit-reserved-grants"}[SQL unit pool] charges one slot per accepted grant and checks its current holds at the transaction.
:::

## Snapshot planning service

:::theorem "snapshot-placement-validation" (parent := "placement-implementation") (uses := "finite-placement-validation, placement-snapshot-interface") (lean := "Hydra.Scheduler.Snapshot.Valid, Hydra.Scheduler.Snapshot.validate_iff, Hydra.Scheduler.Snapshot.plan_valid, Hydra.Scheduler.Snapshot.validate_selections, Hydra.Scheduler.Snapshot.validate_capacity")
A snapshot supplies a correlation identity, finite resource limits and held charges, and ordered requests with offered machine alternatives. Each request has a stable identifier and an evaluation or realization kind. Resource names can describe machine-local or shared capacity. The caller accounts for still-charged work, including superseded assignments that have yet to settle.

The snapshot adapter interprets held load as the starting allocation and each selected offer as another allocation. Its validator accepts exactly when the input is well formed, the reply names that snapshot, and the interpreted selections satisfy the placement model. A successful reference plan passes this check. Lean proves that an accepted result selects distinct request identities, each with its exact offered kind, machine, and demand. For each declared resource, its held load plus the sum of the selected charges is at most its limit. The caller supplies the coherent inventory and eligible offers. The reservation authority rechecks current eligibility and capacity before recording a grant.
:::

:::theorem "snapshot-validation-equivalence" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Snapshot.validateFast, Hydra.Scheduler.Snapshot.validate_eq_fast")
For every snapshot and candidate plan, the indexed validator returns exactly the result of the validator that replays reservations. This includes the error message for a malformed snapshot, a mismatched identifier or an invalid selection. Lean registers the equality as a compiler simplification.

After checking the snapshot and its identifier, the indexed validator uses hash sets to check that the selected request identifiers are distinct and each selection matches an entire offer. For each resource it adds all selected charges to the held load and checks the total against the limit. Since charges are nonnegative, this bound also holds for every prefix of the batch.
:::

:::theorem "snapshot-planner-equivalence" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Snapshot.planFast, Hydra.Scheduler.Snapshot.plan_eq_fast")
For every snapshot the indexed planner returns exactly the reference result, including error messages, skipped requests and the order of selected offers. It starts with the held load, tracks selected request identifiers and updates a running total for each resource after each placement. The first fitting offer still wins. Lean registers this equality as a compiler simplification.
:::

Both equalities preserve the snapshot semantics. The {bpref "greedy-placement-order"}[order example] still applies. Neither equality bounds the running time of the compiled program or establishes that the supplied loads are current.

:::theorem "snapshot-restricted-placements" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Snapshot.validate_of_restriction")
Restricting a snapshot to some of its requests preserves every accepted placement for the restriction. Each included request retains its entire offer list, and both snapshots account for the same resource limits and held load. If the original snapshot is well formed, the same selections pass its validator once the correlation identity is restored. The law applies to one window at a time. Scheduling several windows can require new capacity observations.
:::

## When may advice change a plan?

:::theorem "phase-advice-preserves-hard-plan" (parent := "placement-implementation") (uses := "snapshot-placement-validation, aligned-memory-samples") (lean := "Hydra.Scheduler.PhaseAdvice.Comparison, Hydra.Scheduler.PhaseAdvice.prepare, Hydra.Scheduler.PhaseAdvice.finish, Hydra.Scheduler.PhaseAdvice.finish_refines, Hydra.Scheduler.PhaseAdvice.prepare_finish_refines, Hydra.Scheduler.PhaseAdvice.plan, Hydra.Scheduler.PhaseAdvice.plan_refines")
Suppose preparation succeeds for a snapshot, a planner's first answer and a forecast. For any second answer, including no answer, the final plan preserves the first answer's request identifiers in order and passes the original snapshot validator. The machine and offer can change. The same guarantee holds for the built-in planner when its ordinary and advised calls succeed.

The capacity bound concerns the original hard limits, held load and offer charges. Forecast accuracy, actual resource consumption and the availability of a live grant require separate evidence.
:::

:::theorem "phase-advice-fallback" (parent := "placement-implementation") (uses := "phase-advice-preserves-hard-plan") (lean := "Hydra.Scheduler.PhaseAdvice.finish_none, Hydra.Scheduler.PhaseAdvice.finish_unavailable, Hydra.Scheduler.PhaseAdvice.finish_rejected")
After preparation, the exact first placement survives a missing comparison reply. If no comparison snapshot exists, even an unsolicited reply leaves that placement unchanged. If the comparison validator rejects a reply, restoring the original charges cannot rescue it.
:::

:::theorem "phase-advice-effect" (parent := "placement-implementation") (uses := "phase-advice-fallback") (lean := "Hydra.Scheduler.PhaseAdvice.Effect, Hydra.Scheduler.PhaseAdvice.finishObserved, Hydra.Scheduler.PhaseAdvice.finishObserved_changed_iff, Hydra.Scheduler.PhaseAdvice.Advice, Hydra.Scheduler.PhaseAdvice.Advice.result, Hydra.Scheduler.PhaseAdvice.Advice.result_refines, Hydra.Scheduler.PhaseAdvice.Advice.changed_iff, Hydra.Scheduler.PhaseAdvice.Advice.omitted_iff")
The advice is indexed by the input snapshot and the first plan. If that plan passes hard validation, the final plan preserves its ordered request identifiers and passes the same validator. The result omits its effect exactly when the first selection is empty or comparison is disabled.

The effect is `changed` exactly when the final proposed plan differs from the first plan. The comparison uses complete offers after restoring the hard charges. An accepted comparison that restores the same plan yields `preserved`.

For a nonempty selection with comparison enabled, a missing forecast, unusable projection or absent second plan gives `unavailable`. A second plan that fails validation, restoration or the ordered work check yields `declined`. Both outcomes retain the first plan.
:::

The controls in `lean-tests/PhaseAdvice.lean` separate these observations. A valid reply to the projected snapshot can still reverse the selected requests and be declined. With all forecast charges zero, the planner can choose a different offer on the same machine and report a change. A change alone establishes neither its cause nor an improvement in execution time.

## Choosing and checking a planner

Use the {ref "local-planner-deployment"}[local launcher] to try the reference or HiGHS planner. For the exchange itself, see {ref "planner-rpc-adapters"}[planner RPCs]. The queue can also compare {ref "forecast-adapters"}[recorded load] or {ref "store-comparison-adapters"}[input locations].

:::definition "direct-gateway-placement" (parent := "placement-implementation") (uses := "grpc-snapshot-planner, snapshot-placement-validation") (lean := "Hydra.Controller.JobsetDispatch.Pool.openWith, Hydra.Controller.JobsetDispatch.Pool.run, Hydra.Scheduler.Grpc.configuredPlanner")
The process-local gateway supplies its trusted worker inventory to the realization dispatcher. For each selected output, the dispatcher's offers contain the workers eligible for its observed derivation system. The snapshot includes each worker's slot limit and the gateway's current charges. The dispatcher uses the finite planner by default and can instead ask the same advisory gRPC service used by other scheduling callers.

The dispatcher waits for advice outside the pool lock. It checks the result against the submitted snapshot, then rechecks capacity and charges the exact selected worker under the pool lock. A competing charge can require another snapshot. Empty, invalid, and unavailable advice issue no worker call. Charges count live calls in that gateway process. Durable gateway admission requires a route chosen before the grant and recoverable with that exact grant.
:::

:::definition "highs-snapshot-advice" (parent := "placement-implementation") (uses := "grpc-snapshot-planner, snapshot-placement-validation") (lean := "Hydra.Scheduler.Highs.solve, Hydra.Scheduler.Highs.Outcome, Hydra.Scheduler.Highs.interpretSolution")
The opt-in HiGHS planner makes one binary variable for each offered alternative. It constrains each request to at most one alternative and the cumulative charge on each dimension to the observed remaining capacity. Its objective is to maximize the number of placed requests in the supplied snapshot. This is a policy for competing ready placements. Precedence and total work budgets belong to other planning models.

The adapter accepts active resource rows whose residual capacity and sum of coefficients are at most `2^53 - 1`. HiGHS can use numerical tolerances within that domain. The adapter requires exactly one binary value per generated column and uses the original offers and natural-number charges to validate the candidate. The returned type carries that exact validation. Tie choices and solver-reported optimality belong to HiGHS.

The solve records the termination reason separately from a usable incumbent. An empty checked plan can be returned when no proposal fits. A time limit without an incumbent is a planner error. The service uses the same protobuf request and reply as the built-in planner, and the reservation authority rechecks current eligibility and capacity.
:::

:::definition "validated-placement-candidates" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Controller.Planning.OfferedAlternative, Hydra.Controller.Planning.Offers.capture, Hydra.Controller.Planning.Offers.callFor, Hydra.Controller.Planning.candidates")
Each offered alternative carries its original grant call and a proof that the call belongs to the offered request generation. The controller derives the snapshot and the local lookup table from those same offers. Lookup returns the call with a proof that its generation matches the selected request identity. The controller validates the entire planner reply against the captured snapshot before recovering calls in reply order. A planner failure, invalid plan, or missing binding prevents the batch from supplying candidates. The caller supplies the eligible placements, and authorization and capacity remain the authority's responsibility at submission.
:::

## Placement inputs and alternatives

The caller can use per-machine platform and feature capabilities to form eligible offers. It can also use observations of which source or derivation closures are already available at a candidate machine, and profiled demand or duration, to order offers or choose their charges. The snapshot service consumes the resulting offers, exact limits, and held charges. Availability and historical measurements can change before dispatch. [Worker capability reports](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/worker/caps.rs#L52-L86) [Worker input availability checks](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/worker/build.rs#L188-L233) [Profile recording](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L86-L120)

Tribuchet illustrates alternative policies for ranking eligible workers. Its public placement branch ranks eligible workers with idle agents by projected load relative to their cores and, where comparable, their memory. Estimates use prior runs of a build's package name, with fallbacks for sparse history. This branch logs placements above predicted memory. A later branch checks memory for workers with a running-time limit and known memory. An oversized build can try the largest of those eligible workers when it holds no work. [Placement ranking](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement/rank.rs#L45-L105) [Demand history](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement/history.rs#L260-L290) [Dispatch accounting](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement.rs#L158-L163) [Memory admission](https://github.com/ConnorBaker/tribuchet/blob/69d625a24257183662ca561acf8a09acbf2f62ab/crates/tribuchet/src/hub/placement.rs#L118-L126)

Tribuchet's `worker-speed-finish` branch implements its own linear solver for estimating relative worker speeds. It compares runs of the same build key and uses Gaussian elimination to solve the ridge regression's normal equations. The queue scan uses those factors to rank eligible workers for each ready build by estimated finish time under projected load. It can favor slower workers for short builds and falls back to projected load when timing data are missing. The solve estimates speeds across workers. The placement rule makes a greedy choice for each build. [Worker speed model](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/speed.rs#L1-L44) [Linear solve](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/speed.rs#L283-L322) [Placement using speed estimates](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/rank.rs#L148-L203)

The {bpref "highs-snapshot-advice"}[HiGHS planner] is one producer of placement advice from these observations. Concurrent planners can each find a feasible assignment from the same last free slot. The {bpref "authority-and-capacity"}[reservation authority] adjudicates the competing grants.

Tribuchet's Linux CPU arbiter samples demand and can freeze parallel followers behind an older saturated build. It checks the memory those followers would keep pinned and observes whether a requested freeze takes effect. The agent thaws a build when its local control lease ends. The worker separately supervises cancellation and counts build timeouts and log silence in running time. An implementation that enforces physical capacity must keep charging resources a frozen or superseded process can still consume. Revoking an assignment can immediately fence its reports while the process still runs, and a running-time limit alone gives no wall-clock bound for a paused process. [CPU arbiter](https://github.com/ConnorBaker/tribuchet/blob/9770ad56ae90af452d22ef032cb28ddf6b6aed8c/crates/tribuchet/src/worker/arbiter.rs#L1-L21) [Freeze control and cleanup](https://github.com/ConnorBaker/tribuchet/blob/539430f846447008a47f31498e6b7723568a6ef8/crates/tribuchet/src/worker/agent/cgroup.rs#L88-L120) [Timeout supervision](https://github.com/ConnorBaker/tribuchet/blob/3a669231227b5638bc94f69954a38b9516341fed/crates/tribuchet/src/worker/build/agent_exec.rs#L252-L290)

Tribuchet records up to 64 points of running time, CPU use, runnable threads, and sampled memory per build. Its profile test distinguishes a long serial phase followed by a parallel burst. The integration branch stores the profile alongside the result, and its placement policy uses aggregate estimates of cores, peak memory, and running time. A future Hydra planner could stagger builds so one build's parallel burst overlaps another's serial phase. Duration and demand estimates can be wrong, so any guaranteed capacity bound still needs corresponding reservations and enforcement. [Late-burst test](https://github.com/ConnorBaker/tribuchet/blob/2fdf37e34928ea166568ccb51d67b37eafc90716/crates/tribuchet/src/worker/arbiter/profile.rs#L156-L180) [Profile recording](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L86-L117) [Aggregate placement](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/placement.rs#L409-L465)

Tribuchet correlates staging diagnostics with build IDs. Its VM scenarios cover cases where memory pressure should prevent freezing and where a freeze should pause timeout accounting. A delayed progress report can still describe an earlier attempt. The guarded completion interface determines which attempt can resolve the request. Hydra already uses {bpref "phase-forecast-feed"}[recorded profiles] for optional placement advice and supervises {bpref "managed-local-nix-execution"}[managed builds]. The {ref "cpu-arbitration-deployment"}[optional local arbiter] reuses the pinned decision policy. It leaves placement, CPU accounting and timeout clocks unchanged. Using staging diagnostics for placement remains open. [Staging diagnostics](https://github.com/ConnorBaker/tribuchet/blob/f96527d5fbc62cefbb10963c6ac43900867be6af/crates/tribuchet/src/worker/build/report.rs#L8-L27) [Freezing VM scenarios](https://github.com/ConnorBaker/tribuchet/blob/43dcfc70471f11e93a6528b9e1f5f91e01768573/crates/tribuchet/tests/e2e/pairs.rs#L26-L45)

# Planner RPCs and paged uploads
%%%
tag := "planner-rpc-adapters"
%%%

:::group "planner-rpc-implementation"
Planner RPCs and uploads
:::

:::definition "scheduler-payload-envelopes" (parent := "planner-rpc-implementation") (lean := "Hydra.Scheduler.Envelope.Limits, Hydra.Scheduler.Envelope.Limits.checked, Hydra.Scheduler.Envelope.Limits.requestWireBytes, Hydra.Scheduler.Envelope.Limits.receiveWireBytes")
Each endpoint chooses a request and a reply limit for the serialized protobuf payload before compression and gRPC framing. Both default to 256 KiB and can be set independently up to the pinned native decoder's 4 MiB ceiling. A smaller receiving envelope can refuse an otherwise valid message. This leaves the snapshot and placement validation contract unchanged.

The dedicated scheduler listener also bounds the framed request before decoding. Its compressed payload budget allows up to 64 KiB over the application request limit, capped at 4 MiB. The owned client bounds all incoming HTTP/2 bytes on its connection, using the reply limit plus 64 KiB for compression overhead, framing, headers, and control frames. These wire budgets apply independently of the decoded protobuf limits and the headless queue's planning window.
:::

:::definition "grpc-snapshot-planner" (parent := "planner-rpc-implementation") (uses := "snapshot-placement-validation, scheduler-payload-envelopes") (lean := "Grpc.Health.register, Hydra.Scheduler.Grpc.register, Hydra.Scheduler.Grpc.registerWithPlanner, Hydra.Scheduler.Grpc.serveH2c, Hydra.Scheduler.Grpc.planOn")
The `hydra-scheduler` app serves the unary `hydra.scheduler.v1.Scheduler/Plan` RPC over h2c. Start it with `nix run .#hydra-scheduler -- HOST:PORT`. Each protobuf request carries the complete planning input and supplies an explicit held quantity for every declared resource, including zero. Each offer can omit demand entries that have zero charge. All quantities are canonical unsigned decimal strings. The caller establishes every required baseline quantity and offers only machines whose eligibility it has established.

The server validates the full result against the supplied snapshot before replying. The reply echoes the snapshot identity and gives the selected request, alternative, and machine identifiers. A Lean client uses one call at a time per channel, checks successful trailers, reconstructs selected offers from the original request, and validates the decoded plan. The service computes advisory placements. History, reservation, assignment, and dispatch belong to the caller and the services that own those effects.

Both standalone planners expose `grpc.health.v1.Health/Check`, including the reference planner with uploads enabled. The local supervisor probes the listener with an empty service name. The handler ignores that name and returns `SERVING` without invoking the planner. A successful probe can therefore precede a validation error or an unavailable HiGHS solver.
:::

## Reading one plan across pages

:::theorem "placement-upload-lifetime" (parent := "planner-rpc-implementation") (uses := "native-placement-upload") (lean := "Hydra.Scheduler.Grpc.Upload.Lifetime.finish, Hydra.Scheduler.Grpc.Upload.Lifetime.complete, Hydra.Scheduler.Grpc.Upload.Lifetime.release, Hydra.Scheduler.Grpc.Upload.Lifetime.retain, Hydra.Scheduler.Grpc.Upload.Lifetime.finish_compute_iff, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_finish, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_release, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_retain, Hydra.Scheduler.Grpc.Upload.Lifetime.finished_retry, Hydra.Scheduler.Grpc.Upload.Lifetime.expired_receiving, Hydra.Scheduler.Grpc.Upload.Lifetime.expired_finished, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_step, Hydra.Scheduler.Grpc.Upload.Lifetime.compute_once, Hydra.Scheduler.Grpc.Upload.Lifetime.finished_stable, Hydra.Scheduler.Grpc.Upload.Lifetime.lookup_sweep, Hydra.Scheduler.Grpc.Upload.Lifetime.retry_lookup, Hydra.Scheduler.Grpc.Upload.Lifetime.sweep_steps")
For one retained entry, Finish hands pages to the computation exactly when the entry is receiving and both its cursor and the requested extent equal the declared request count. While planning, the entry survives idle checks, refuses Release and answers an exact Finish retry with an unavailable status.

Over any finite sequence of modeled edits for this entry, Finish can hand off the computation at most once. The recorded outcome remains unchanged until removal. Recording it starts a new idle interval. While retained, an exact Finish retry replays the stored success or failure and refreshes that interval. The server sweeps the table before each edit. At or beyond the idle limit the sweep drops receiving and finished entries, even if the caller lost a reply.
:::

The proof assumes that edits follow these transitions for one allocation of the handle. The service serializes edits under a mutex and checks assembly and validity before calling the planner. A stalled computation can keep its slot indefinitely. A new Begin for the same snapshot can start a separate computation.

:::theorem "placement-upload-reader" (parent := "planner-rpc-implementation") (uses := "native-placement-upload, snapshot-placement-service") (lean := "Hydra.Scheduler.Grpc.Upload.Response.Page, Hydra.Scheduler.Grpc.Upload.Response.checkAck, Hydra.Scheduler.Grpc.Upload.Response.push, Hydra.Scheduler.Grpc.Upload.Response.push_decoded, Hydra.Scheduler.Grpc.Upload.Response.Contiguous.within_budget, Hydra.Scheduler.Grpc.Upload.Response.complete, Hydra.Scheduler.Grpc.Upload.Response.reconstruct, Hydra.Scheduler.Grpc.Upload.Response.Contiguous, Hydra.Scheduler.Grpc.Upload.Response.reconstruct_exact, Hydra.Scheduler.Grpc.Upload.Response.caller_trace, Hydra.Scheduler.Grpc.Upload.Response.Slices, Hydra.Scheduler.Grpc.Upload.Response.retained_eq, Hydra.Scheduler.Grpc.Upload.Response.delivered")
Apply the client's checks to a finite list of decoded result pages. Successful reconstruction requires the same upload handle, snapshot identifier and declared count throughout. Each page starts at the next selection and advances the cursor, so the page count cannot exceed the selection count. The result contains exactly the declared count in page order, passes validation against the original snapshot and gives an accepted caller trace.

Suppose Finish supplied the true count for a retained plan with that snapshot identifier and each page supplies its exact slice. The result then equals the retained plan. If the planner produced it for this snapshot, the projected service exchange delivers that plan.
:::

:::theorem "placement-upload-read-calls" (parent := "planner-rpc-implementation") (uses := "placement-upload-reader") (lean := "Hydra.Scheduler.Grpc.Upload.Read.readPlan, Hydra.Scheduler.Grpc.Upload.Read.Trace, Hydra.Scheduler.Grpc.Upload.Read.decode, Hydra.Scheduler.Grpc.Upload.Read.readPlan_trace, Hydra.Scheduler.Grpc.Upload.Read.caller_trace")
Start after Finish with the acknowledged selection count. If the client's Read loop returns a plan, its IO calls form a sequence from offset zero. Each request encodes the handle and current offset. Decoding the response supplies the next page, and the pages reconstruct that exact plan.
:::

:::theorem "placement-upload-delivery" (parent := "planner-rpc-implementation") (uses := "placement-upload-read-calls, placement-upload-lifetime") (lean := "Hydra.Scheduler.Grpc.Upload.Delivery.encodeRows, Hydra.Scheduler.Grpc.Upload.Delivery.pack, Hydra.Scheduler.Grpc.Upload.Delivery.pack_prefix, Hydra.Scheduler.Grpc.Upload.Delivery.Codec, Hydra.Scheduler.Grpc.Upload.Delivery.Matched, Hydra.Scheduler.Grpc.Upload.Delivery.delivered, Hydra.Scheduler.Grpc.Upload.Delivery.false_zero")
The server packs a contiguous prefix of the remaining encoded selections at the requested offset. That prefix may be empty if the next row exceeds the reply budget.

Fix a plan produced for the original snapshot with its identifier. For each decoded Read reply, suppose the bytes match the server's packing at the requested offset in a surviving entry from the same upload, initially holding that encoded plan. These matches can use separate histories of edits. Assume successful decoding recovers the original selections from any contiguous batch.

For a positive count, the first Read must supply the retained selection count. If Finish reports zero, independently require that the retained plan is empty. Under these conditions a successful Read loop returns the producer's exact plan and realizes the projected placement exchange.
:::

A false zero from Finish lets the loop accept an empty plan without a single Read, even when the reference planner selected work. In that case the result cannot be a delivery from that planner. The {bpref "grpc-placement-session-refinement"}[network correspondence] must account for the Finish reply.

:::theorem "placement-upload-client" (parent := "planner-rpc-implementation") (uses := "placement-upload-delivery, placement-upload-session") (lean := "Hydra.Scheduler.Grpc.Upload.Client.sendPages_trace, Hydra.Scheduler.Grpc.Upload.Client.Submitted, Hydra.Scheduler.Grpc.Upload.Client.Cleanup, Hydra.Scheduler.Grpc.Upload.Client.run_return, Hydra.Scheduler.Grpc.Upload.Client.run_success, Hydra.Scheduler.Grpc.Upload.Client.planBefore_trace, Hydra.Scheduler.Grpc.Upload.Client.Calls, Hydra.Scheduler.Grpc.Upload.Client.planBefore_session")
A successful `planBefore` realizes the {bpref "placement-upload-session"}[upload caller session] using the same request and result pages as the native calls. The client's IO calls include an acknowledged Begin, Append calls encoding a partition of the original requests in order, an acknowledged Finish, the reads that reconstruct the plan and a Release attempt. The number of selections declared at Finish cannot exceed the submitted request count.

Once Begin supplies a well-formed handle, even an ordinary error result from the exchange goes through cleanup. Release uses the earlier of the original deadline and 250 milliseconds from the cleanup clock reading. Its returned status can indicate failure. Thrown IO exceptions fall outside this account of ordinary returns.
:::

:::theorem "placement-upload-conversation" (parent := "planner-rpc-implementation") (uses := "placement-upload-client, projected-upload-session") (lean := "Hydra.Scheduler.Grpc.Upload.Client.Matches, Hydra.Scheduler.Grpc.Upload.Client.delivered, Hydra.Scheduler.Grpc.Upload.Client.planBefore_global")
Suppose each acknowledged submission meets the {bpref "placement-upload-delivery"}[producer, retained result and decoding assumptions], including independent evidence for a zero count. The exact request and result pages of a successful native call then give a service path for the returned plan. Both projected endpoints can exchange its messages in order. This leaves the physical server history open, including whether Release reached it.
:::

Matching page headers alone can hide a change of plan. Suppose two requests each fit on either of two workers in any combination. Taking one row from a plan using only the first worker and the other from a plan using only the second can yield a third valid plan.

## Recovering an interrupted upload

:::theorem "placement-upload-handler" (parent := "planner-rpc-implementation") (uses := "placement-upload-conversation, placement-upload-lifetime") (lean := "Hydra.Scheduler.Grpc.Upload.Server.solve, Hydra.Scheduler.Grpc.Upload.Server.solve_ok, Hydra.Scheduler.Grpc.Upload.Server.lookup, Hydra.Scheduler.Grpc.Upload.Server.lookup_stable, Hydra.Scheduler.Grpc.Upload.Server.refresh_until, Hydra.Scheduler.Grpc.Upload.Server.render, Hydra.Scheduler.Grpc.Upload.Server.render_ok, Hydra.Scheduler.Grpc.Upload.Server.Served, Hydra.Scheduler.Grpc.Upload.Server.served_matched, Hydra.Scheduler.Grpc.Upload.Server.Origin, Hydra.Scheduler.Grpc.Upload.Server.origin_matches")
A successful solve invokes the planner on the assembled snapshot, validates the plan and encodes its selections within the retained byte budget. During one handle generation, a successful Read lookup after the idle sweep copies that completed result and refreshes its idle timer. Even if the page then fails to fit, the new timer applies. A later Release cannot change the copied bytes.

Match each acknowledged submission to a completed solve for the original snapshot and each decoded Read to a compatible lookup and rendered reply. Suppose zero counts are truthful, the planner implements the producer relation on success and decoding preserves validated selections. These conditions supply the {bpref "placement-upload-conversation"}[delivery premises]. Different lookups may have separate histories. Physical routing, generation identity and a common order of edits remain open.
:::

Reusing a handle after expiry can give identical acknowledgments for two different selections. Matching the reply headers cannot establish which computation supplied a page.

:::theorem "placement-upload-recovery" (parent := "planner-rpc-implementation") (uses := "placement-upload-handler, placement-upload-conversation") (lean := "Hydra.Scheduler.Grpc.Upload.Server.recovery_iff, Hydra.Scheduler.Grpc.Upload.Server.false_zero, Hydra.Scheduler.Grpc.Upload.Client.Submitted.session, Hydra.Scheduler.Grpc.Upload.Client.run_correspondence")
Fix a successful handler solve for the assembled snapshot and a successful Read loop. Suppose every decoded Read matches a compatible lookup from that completed generation and decoding preserves validated selections. The caller recovers the exact planner result if and only if a zero declaration at Finish is truthful. A positive count is checked against the first Read. A false zero after any nonempty solve yields empty advice without calling Read. A different invocation might legitimately return empty advice even though the witnessed invocation did not.

Given the {bpref "placement-upload-handler"}[handler evidence], including a truthful zero count, and the decoding premise, a successful client run gives one planner computation whose returned plan and retained encoding agree with the caller's result. That computation supplies the service trace on the client's ordered input and validated response pages, with a Release attempt after the reads. This result permits separate lookup histories. The {bpref "placement-upload-table"}[table argument] instead assumes one serialized history. Physical execution identity, correspondence to that order and cleanup receipt remain {bpref "grpc-placement-session-refinement"}[open].
:::

:::theorem "placement-upload-table" (parent := "planner-rpc-implementation") (uses := "placement-upload-recovery, placement-upload-lifetime") (lean := "Hydra.Scheduler.Grpc.Upload.Edit.run, Hydra.Scheduler.Grpc.Upload.Edit.Change, Hydra.Scheduler.Grpc.Upload.Edit.history_steps, Hydra.Scheduler.Grpc.Upload.Server.published, Hydra.Scheduler.Grpc.Upload.Server.History, Hydra.Scheduler.Grpc.Upload.Server.Paired, Hydra.Scheduler.Grpc.Upload.Server.History.served, Hydra.Scheduler.Grpc.Upload.Server.History.recovery_iff, Hydra.Scheduler.Grpc.Upload.Server.History.absent, Hydra.Scheduler.Grpc.Upload.Server.History.after_release")
Fix one serialized history of the handler’s table edits without a successful reallocation at the same key. Start at the Finish edit that hands the sealed pages to the planner. Suppose those pages assemble to the submitted snapshot, solving succeeds and the table commits its answer. Match the decoded Reads to an ordered prefix of the observations in this history. Each observation pairs a lookup with a rendered copy. With faithful selection decoding, the successful Read loop recovers this computation exactly if and only if a zero count at Finish is truthful.

A rejected edit still applies its idle sweep. After a sweep removes the key or a Release edit succeeds, no further copy at this key is possible in that generation. Copies already taken can still render.
:::

:::theorem "placement-upload-allocation" (parent := "planner-rpc-implementation") (uses := "placement-upload-table, placement-upload-client") (lean := "Hydra.Hex.encode_injective, Hydra.Scheduler.Grpc.Upload.Server.draw, Hydra.Scheduler.Grpc.Upload.Server.draw_ok, Hydra.Scheduler.Grpc.Upload.Server.begin_ok, Hydra.Scheduler.Grpc.Upload.Edit.commit, Hydra.Scheduler.Grpc.Upload.Server.Log, Hydra.Scheduler.Grpc.Upload.Server.Log.after_begin, Hydra.Scheduler.Grpc.Upload.Server.Log.history, Hydra.Scheduler.Grpc.Upload.Server.Log.reuse, Hydra.Scheduler.Grpc.Upload.Server.Log.stale_release, Hydra.Scheduler.Grpc.Upload.Server.release_effect, Hydra.Scheduler.Grpc.Upload.Server.Log.cleanup")
Begin requests 32 random bytes before taking the lock. In one registered handler, order the edits by table commit. A refused Begin table edit contributes no allocation. A committed allocation still counts if its reply is lost or exceeds the size limit. If later allocations avoid the original draw, the acknowledged key satisfies the {bpref "placement-upload-table"}[single-generation history] condition. Other draws can repeat. After removal, a later successful Release of the same key requires an intervening allocation with exactly the original bytes.

Once an outcome is stored, apply that freshness condition from completion through a delivered Release. The key is then absent even if the caller misses the reply. During planning, Release leaves the key in place. In both cases other keys undergo only the idle sweep.
:::

The history is proof evidence. Its correspondence with concurrent calls, continuity from Begin to completion, freshness and delivery remain external. Drawing bytes earlier need not imply committing first. A new handler after restart has a separate table. The {bpref "placement-upload-client"}[cleanup attempt] alone cannot establish deletion.

After a new allocation reuses the key, a delayed Release can erase the replacement. The proof assumes the interleaving and delivery evidence. It does not establish physical routing, clock behavior, cleanup delivery or eventual progress.

## Validating inputs and finishing the upload

:::theorem "placement-upload-input" (parent := "planner-rpc-implementation") (uses := "placement-upload-table, placement-upload-allocation, placement-upload-conversation") (lean := "Hydra.Protocol.Placement.Upload.assemble_page, Hydra.Scheduler.Grpc.Upload.Edit.history_keeps, Hydra.Scheduler.Grpc.Upload.Server.Appended, Hydra.Scheduler.Grpc.Upload.Server.Appended.assembled, Hydra.Scheduler.Grpc.Upload.Server.Executed, Hydra.Scheduler.Grpc.Upload.Server.Executed.recovery_iff, Hydra.Scheduler.Grpc.Upload.Client.Submitted.ordered, Hydra.Scheduler.Grpc.Upload.Client.run_transcript")
Start from one successful client run. Pair Begin with a committed allocation carrying the complete header. Match each generated Append to its own successful edit in order, within one handle generation. Match the encoded byte charge as well as the batch. Other edits may intervene. An exact replay can find its page already stored. The receiving table preserves accepted pages while the entry remains open for input.

Suppose Finish hands the pages to a successful solve and the result is committed. With faithful request decoding, the planner saw the original snapshot, including all held resources and the request order. Pair Read replies with ordered reads from that generation and assume faithful selection decoding. The client recovers this computation if and only if a zero count announced at Finish implies that the retained result was empty. For that result both roles admit the projected dialogue on the client’s page partitions, with a cleanup attempt.
:::

:::theorem "placement-upload-finish" (parent := "planner-rpc-implementation") (uses := "placement-upload-input, placement-upload-table") (lean := "Hydra.Scheduler.Grpc.Upload.Server.finishReply, Hydra.Scheduler.Grpc.Upload.Server.retained_exact, Hydra.Scheduler.Grpc.Upload.Server.Execution, Hydra.Scheduler.Grpc.Upload.Server.Confirmed, Hydra.Scheduler.Grpc.Upload.Server.Sent, Hydra.Scheduler.Grpc.Upload.Server.Sent.exact, Hydra.Scheduler.Grpc.Upload.Server.Confirmed.count, Hydra.Scheduler.Grpc.Upload.Server.paired_zero, Hydra.Scheduler.Grpc.Upload.Server.Confirmed.recovered, Hydra.Scheduler.Grpc.Upload.Client.run_confirmed, Hydra.Scheduler.Grpc.Upload.Server.release_alias")
The handler forms the Finish count from the number of retained selection rows. A retry that returns a stored outcome in the same generation preserves the header and the outcome, including a solver failure. For a successful run, match the bytes received by the client’s Finish call to the response from the original computation or its replay. Assume the generated acknowledgment round trips through the checked decoder.

With the {bpref "placement-upload-input"}[matched input edits and request decoding], this gives the exact count. A count of zero is equivalent to no Read calls. The result is then the planner’s empty answer without a selection codec premise. For a positive count, pair the Read replies and assume faithful selection decoding. The projected dialogue and the caller’s Release attempt describe the same ordered session.

A `Release` of a live handle with a nonempty result can return the acknowledgement of an empty `Finish` for the same snapshot identifier. If the snapshot admits an empty plan, substituting that reply would suppress every `Read`. The client attempts cleanup and discards its reply. Acknowledgement bytes alone cannot establish the method, invocation, handle generation or successful cleanup.
:::

Two batches with requests in opposite orders can produce identical acknowledgments. Replacing the rejection of a conflicting replay with an earlier acknowledgment can hide the wrong solver input. A reply alone cannot establish delivery of the matching request. A retained Finish needs a link to the original computation. A lost Begin can consume capacity without reaching this successful session.

# Measuring and forecasting worker load
%%%
tag := "forecast-adapters"
%%%

:::group "forecast-implementation"
Worker measurements and forecasts
:::

## Measuring one execution

:::definition "evaluation-phase-source" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Evaluator.Usage.Execution, Hydra.Evaluator.ManagedIets.profileDescriptor, Hydra.Evaluator.ManagedIets.enabled, Hydra.Evaluator.PhaseTelemetry.source, Hydra.Usage.PhaseProfile.Kind, Hydra.Usage.PhaseProfile.validateAttribution, Hydra.Usage.PhaseProfile.RetainedProfile.validate")
An evaluator client can identify a physical execution and recognize the managed profile policy without importing the Linux execution or meter adapters. The execution identity lives in `Hydra.Evaluator.Usage.Execution` and the policy descriptor in `Hydra.Evaluator.ManagedIets.Descriptor`. The `PortableImports.lean` check examines transitive imports of the evaluator profiles, telemetry and queue clients. It leaves the platform provider and its runtime behavior to separate checks.

A provider can supply live readings for one evaluation. The adapter binds the journal authority, invocation, attempt number and physical execution identifier. The provider supplies the meter incarnation, worker, work key, clock and measurement scope. The sampler retains the work kind with the measured intervals. Attribution checks require nonblank names for the execution, incarnation, worker and work key, and for the provider and identity of a supplied scope.

An unavailable reading, an I/O error while reading or a change of meter incarnation ends observation. The sampler retains only complete intervals. It computes CPU use by subtraction when both counters are present and the second is at least the first. Otherwise the increment is unknown. It assigns the ending reading’s memory and runnable gauges to the interval that just ended. A burst between readings can go unseen. An error in the caller's wait action still propagates. Historical Iets wall time and arena allocation alone cannot supply the intervals.
:::

:::theorem "consecutive-phase-accounting" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.PhaseAccounting.Chain, Hydra.Usage.PhaseAccounting.Chain.append, Hydra.Usage.PhaseAccounting.Chain.comparable, Hydra.Usage.PhaseAccounting.exists_chain_iff, Hydra.Usage.PhaseAccounting.Chain.elapsed, Hydra.Usage.PhaseAccounting.Advances, Hydra.Usage.PhaseAccounting.cpuTotal, Hydra.Usage.PhaseAccounting.Chain.cpu_exact, Hydra.Usage.PhaseAccounting.Chain.cpu_delta, Hydra.Usage.PhaseAccounting.cpuTotal_append, Hydra.Usage.PhaseAccounting.Chain.cpu_gap")
A nonempty list of readings forms a chain of sampler intervals exactly when each adjacent pair has the same incarnation and a strictly advancing clock. One reading yields no interval. Two such chains compose at a shared boundary reading. The sum of the interval durations equals the difference between the final and initial clock readings, even if a CPU reading is missing.

A CPU total exists exactly when there is at least one interval and the cumulative counters are present and nondecreasing throughout. The total then agrees with the {bpref "scoped-cpu-accounting"}[CPU delta] of any meter matching the endpoint readings. For two nonempty segments the totals add, and either missing total makes the combined total unavailable. These laws assume one interpretation of the clock and counters throughout the chain.
:::

:::definition "elapsed-phase-recording" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting, phase-measurement-source") (lean := "Hydra.Usage.PhaseRecording.collectFrom")
Both managed collectors supply an elapsed source and a reference event on the same monotonic clock. The shared sampler records the delay from that event to the first reading separately from the measured intervals. It rejects a source that measures running time instead of elapsed time. A pre-event reading ends collection, and without a complete interval the caller gets no recording. The provider must bind the event and source to the same occurrence. The evaluation marker follows spawn. The realization timestamp denotes the managed service launch.
:::

:::theorem "phase-counter-gap" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting") (lean := "Hydra.Usage.PhaseAccounting.gap_not_zero, Hydra.Usage.PhaseAccounting.unequal_boundary")
Three samples one microsecond apart have first and last CPU readings of 3 and 5 microseconds. A middle reading of 3 gives measured increments of 0 and 2. If the middle reading is absent, both increments are unknown. A middle reading of 2 leaves the first increment unknown and gives 3 for the second. The elapsed time is the same in all three traces. Only the first supplies a CPU total.

Matching timestamps alone cannot join two recordings. Suppose the CPU counter advances from 3 to 5 in the first interval and from 4 to 6 in the next. The two increments sum to 4. No chain with outer readings 3 and 6 can justify those increments.
:::

:::definition "linux-phase-meter" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.SystemdTelemetry.Attachment, Hydra.Usage.SystemdTelemetry.Attachment.scope, Hydra.Usage.SystemdTelemetry.attach")
The Linux adapter attaches to one systemd service and can require an independently observed invocation identifier. It reads the manager's invocation and cgroup path before and after sampling the cgroup v2 counters. Both observations must match the attachment. Replacing a service at the same path invalidates the reading even when its CPU counter is higher.

The meter supplies a monotonic elapsed timestamp, cumulative CPU use and current charged memory for the service group including descendants. An unavailable counter leaves that metric unknown. A measured zero remains zero. There is no runnable demand reading. Attribution relies on a trusted manager and cgroup mount, a fresh identifier per invocation and a stable cgroup for its lifetime.
:::

:::definition "managed-evaluation-phase-observer" (parent := "forecast-implementation") (uses := "elapsed-phase-recording, evaluation-phase-source, linux-phase-meter, consecutive-phase-accounting, detached-managed-evaluator-capture") (lean := "Hydra.Evaluator.ManagedIets.validNonce, Hydra.Evaluator.ManagedIets.commandUnit, Hydra.Evaluator.ManagedIets.Telemetry.Config, Hydra.Evaluator.ManagedIets.Telemetry.Config.check, Hydra.Evaluator.ManagedIets.Telemetry.Attachment, Hydra.Evaluator.ManagedIets.Detached.Authority.start, Hydra.Evaluator.ManagedIets.Detached.execute, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.execute, Hydra.Evaluator.ManagedIets.Telemetry.markStarted, Hydra.Evaluator.ManagedIets.Telemetry.observe")
An evaluator with a protected journal can enable telemetry for one managed profile. The detached capture opens that journal under the expected authority. The observation settings travel with the private handoff and leave the journal source unchanged. Replaying an existing begin starts no observer.

After spawning either producer, the helper can publish a marker containing the command nonce, the producer unit's invocation and a monotonic timestamp. A separate task in the capture service waits for that marker, derives the unit name from the same nonce and asks the meter for that invocation. The execution identity combines the journal authority, invocation and attempt number with the command nonce. The meter follows the systemd invocation of the producer service, including the helper and its descendants.

With at least one complete interval, the observer can publish a recording containing the unit, profile, stop reason and `postSpawn` reference. Its `offsetUsec` measures the delay from the helper's post-spawn timestamp to the first reading. This offset omits any time before that timestamp. Using the profile on a forecast grid requires accounting for the unmeasured start and any missing tail. A sample limit or lost meter gives no evidence of idle time or capacity release.

Capture requests cancellation after processing the journal outcome. An interrupted observation can still leave a measured prefix. Report delivery and sealing require no observer result. Timely shutdown assumes responsive local storage and bounded calls to the trusted manager.
:::

:::theorem "managed-evaluation-phase-attachment" (parent := "forecast-implementation") (uses := "managed-evaluation-phase-observer, evaluator-cgroup-usage") (tags := "open-obligation")
*Open obligation.* Relate every retained interval to one physical producer launch across retries and service replacement. A journal begin can precede a failed spawn. An evaluator can restart while an earlier producer runs. An invocation identifier reused at the same path could hide a replacement even if the counters increase.

Establish the integrity of the private marker and recording, the manager's invocation identity, the cgroup membership and the meter's clock and counter semantics. Account separately for work outside the service, including work delegated to the Nix daemon. The interval laws alone cannot establish these physical observations.
:::

:::definition "managed-realization-cgroup-telemetry" (parent := "forecast-implementation") (uses := "elapsed-phase-recording, linux-phase-meter, phase-forecast-feed, managed-worker-recovery") (lean := "Hydra.Agent.ExecutionBoundary.Boundary.observesUnjoinedAdmission, Hydra.Agent.NixExecutionBoundary.buildUnitName, Hydra.Agent.RealizationTelemetry.Target.openAdmitted, Hydra.Agent.RealizationTelemetry.openSystemd, Hydra.Agent.RealizationTelemetry.collectRecording")
The realization observer verifies the exact admitted assignment before a join is recorded and derives the build unit name from that occurrence. The managed executor owns the name. Run the observer outside the build cgroup. It pins the first invocation it sees at attachment. The default `hydra-phase-collect CONFIG` output is an array of bare profiles without launch offsets. A profile identifies both the boundary occurrence and the invocation. The observer issues no launch, settlement or result commands.

With `--recording`, the collector requires a positive `ExecMainStartTimestampMonotonic` for that same invocation. Here `launch` means creation of the managed build service's main process. The helper can start before Nix. The manager and observer must share the same monotonic clock, and each start must have a distinct invocation. The collector emits one {bpref "aligned-recording-forecast"}[recording] with the unit, delay to the first reading and stop reason. Without a verified start and at least one complete interval the command fails without emitting a recording. The initial delay and any tail after observation stops remain unmeasured.
:::

:::theorem "macos-realization-telemetry" (parent := "forecast-implementation") (uses := "phase-measurement-source, phase-forecast-feed") (tags := "open-obligation")
*Open obligation.* A macOS observer can offer the same measurement interface for a supervised process or an explicitly owned process population. Its supervisor must bind that population to the retained execution and distinguish process incarnations before attributing readings. Sampled physical footprint can use its declared memory basis. A missing process observation leaves a whole-population reading unavailable when the provider cannot account for that process. A cumulative CPU counter over a changing population must account for exited processes included in its scope. A terminal `wait4` total and a largest-process RSS observation describe separate quantities from live interval metrics. Tribuchet's macOS worker illustrates both reaped usage and samples of an owned UID's footprint. Hydra's adapter and the runtime checks for its scope and identity remain open. [Reaped usage](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/rusage.rs#L1-L24) [Footprint sample](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/darwin.rs#L143-L171)
:::

## Projecting historical demand

:::theorem "phase-forecast-guard" (parent := "forecast-implementation") (lean := "Hydra.Scheduler.ForecastGuard, Hydra.Scheduler.ForecastGuard.validate, Hydra.Scheduler.ForecastGuard.parse, Hydra.Scheduler.ForecastGuard.accepts, Hydra.Scheduler.ForecastGuard.acceptsAt?, Hydra.Scheduler.ForecastGuard.accepts_expiring_iff")
For a forecast with an explicit `validUntilMs`, the guard accepts a supplied time exactly when `originMs` is present, the time is at or after that origin and strictly before expiry, and any supplied `snapshotId` is nonblank and matches the parent snapshot exactly. Times are milliseconds since the Unix epoch. An expiring forecast requires a clock reading.

Without an expiry, only the optional identity restriction applies. The grid origin, slot width and slot count imply no age limit. A queue snapshot identifier can repeat after restart. A file scoped to `1/0/0` can match two captures within its time window even if their held quantities differ. Two identical snapshots can also hide different source descriptors for the same alternative. The file can influence which offer wins in both captures. The controller recovers the current call, but the guard cannot establish that the history describes its workload. The {bpref "scoped-load-observation"}[live comparison] gives local policy access to those calls.
:::

:::definition "phase-forecast-feed" (parent := "forecast-implementation") (uses := "phase-advice-preserves-hard-plan, conservative-phase-envelope, phase-measurement-source, evaluation-phase-source, phase-forecast-guard") (lean := "Hydra.Scheduler.ForecastGuard.fields, Hydra.Usage.PhaseProfile.Kind.fromObject, Hydra.Scheduler.PhaseTelemetry.Measurement, Hydra.Scheduler.PhaseTelemetry.Offer, Hydra.Scheduler.PhaseTelemetry.readTribuchet, Hydra.Scheduler.PhaseTelemetry.project, Hydra.Scheduler.PhaseTelemetry.generate, Hydra.Scheduler.PhaseTelemetry.Report.forecast")
The forecast app can read an array of native profiles without explicit timing offsets. For recordings with a known reference event, use the {bpref "aligned-recording-forecast"}[aligned projection]. A collector can compact intervals with the extracted `phase-profile` crate and pass the retained record to a separate reporting process. Each offer must identify exactly one record by work kind and citation. The citation includes the meter incarnation, worker, work key and recording time. The adapter records when it acquired the profile for projection. A missing or ambiguous match leaves the offer without a charge vector.

On the profile array path an evaluation requires `"kind":"evaluation"` on both the native profile and the offer. An omitted kind means realization for compatibility with earlier profiles and offers. An explicit null or unknown kind fails decoding. Archive rows always describe realizations.

The optional Tribuchet archive importer accepts profiles from successful recorded builds. It rejects an ambiguous result join and checks the archive build ID, record time, work key, and worker. The result row and acquisition time accompany the report. The archive omits the physical `RunId` and measurement scope. The caller can supply the recording's population and memory basis as an explicit per-offer archive assumption. This assumption stays in the report alongside the archive row. The archive read supplies no launch or recovery evidence. [Archive schema](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record.rs#L35-L74) [Record writer](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L181-L198)

A phase contributes consumed CPU averaged over its recorded interval, optional sampled runnable demand, or sampled memory in bytes. Each worker's slot uses the maximum of the projected phase values that overlap it. A Tribuchet profile uses its running clock, which excludes time spent frozen. The separate Linux collector records elapsed time. Work outside the measured scope and activity finer than one point remain unknown. The upstream archive uses zero when no runnable or memory reading is available, so its importer treats those zeroes as unknown. The native format and extracted `phase-profile` crate preserve an observed zero. [Tribuchet sampling and compaction](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/profile.rs#L6-L39)

The caller supplies one clock for the future grid and a measurement population for each worker series. Memory series additionally declare charged bytes or physical-footprint bytes. Held values and limits use their series' declared basis. For a bare profile or archive row, projection starts at slot zero on the historical worker. Removing a recording’s offset can shift its measured load into earlier slots. A projected reading requires the same clock and series basis, regardless of provider identity. The report retains the attribution, tracked duration, clock and scope of the observed profile. It distinguishes missing metadata from incompatible declarations and omits the affected offers. Older inputs can decode with missing metadata and leave advice unavailable. Clock conversion and calibration of historical observations remain open.

The generator takes the origin from `grid.originMs` and rejects a second origin at the top level. It validates the declarations and copies the origin and optional restrictions into the report. Historical reports can be regenerated after expiry. The lower-level `PhaseTelemetry.project` operation alone adds no restrictions.

For direct Lean callers, `PhaseTelemetry.Report.forecast` checks the identifier and time at conversion. If the guard fails or a required time is missing, the forecast supplies no usable charges. Convert the report again for each use because the resulting value has no clock.

For bare profiles and archive rows, an unknown held value leaves the whole forecast unavailable. The generated offers carry the worker and work kind through to the snapshot comparison. Choosing the historical runs and supplying a current fleet baseline remain the caller's responsibility.
:::

:::theorem "phase-forecast-rejection" (parent := "forecast-implementation") (uses := "phase-forecast-feed, phase-advice-effect") (lean := "Hydra.Scheduler.PhaseTelemetry.Report.forecastGuard, Hydra.Scheduler.PhaseAdvice.prepare_empty_dimensions, Hydra.Scheduler.PhaseTelemetry.Report.prepare_rejected")
Suppose the first plan passes validation and the report's guard rejects the snapshot identifier or time. Converting that report for the same observation gives an empty set of forecast dimensions. Preparation succeeds with no comparison snapshot. For every possible second reply, `finishObserved` returns the exact first plan and `unavailable`. The separate {bpref "phase-advice-effect"}[reporting rule] omits the effect for an empty selection.
:::

## Aligning partial recordings

:::theorem "recording-selection" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.PhaseRecording.Reference, Hydra.Usage.PhaseRecording.Recording, Hydra.Usage.PhaseRecording.Recording.validate, Hydra.Usage.PhaseRecording.Selection, Hydra.Usage.PhaseRecording.Selection.check, Hydra.Usage.PhaseRecording.Selection.check_ok_iff, Hydra.Usage.PhaseRecording.Selection.select, Hydra.Usage.PhaseRecording.select_ok_iff, Hydra.Usage.PhaseRecording.select_perm, Hydra.Scheduler.RecordingForecast.duplicate_rejected")
A recording identifies its reference event, the delay to the first reading, the profile and the reason sampling stopped. The reference can be the launch or a marker observed after spawning the producer. The {bpref "managed-evaluation-phase-observer"}[managed evaluator] supplies the latter. A recording requires an explicit work kind, a measured scope, an elapsed clock and at least one interval. Every duration must be positive.

The requested citation must occur exactly once in the supplied history, even if only one of several matches would pass the remaining checks. For that candidate, the check succeeds exactly when the recording passes validation, its citation and historical execution match, the worker, workload key, work kind and reference event agree with the target, and the age test passes. The recording timestamp must be at or before `cutMs`, with age at that cut at most `maxAgeMs`. The earliest reading can be older. Reordering the supplied history preserves the selection result, including the reason for any refusal.
:::

:::theorem "measured-slot-projection" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting") (lean := "Hydra.Usage.PhaseAlignment.Overlaps, Hydra.Usage.PhaseAlignment.estimate, Hydra.Usage.PhaseAlignment.estimate_eq_some_iff")
Place consecutive intervals at a supplied offset. A slot has estimate `v` exactly when the slot has positive width, all interval durations are positive, the slot fits entirely in the recording, every overlapping interval supplies a value at most `v` and at least one attains `v`. Slots and intervals include their start and exclude their end. An interval that merely touches a slot at a boundary contributes nothing.

The maximum bounds only the values assigned to intervals. It leaves peaks between readings and demand on a later execution unconstrained.
:::

:::theorem "sampled-slot-peak" (parent := "forecast-implementation") (uses := "measured-slot-projection, aligned-memory-samples") (lean := "Hydra.Usage.PhaseProjection.samples, Hydra.Usage.PhaseProjection.mem_samples, Hydra.Usage.PhaseProjection.estimate_eq_observeSampledPeak")
For a positive-width slot fully covered by consecutive positive intervals, the estimate equals the sampled peak over points with an occurrence overlapping the slot. Equal points count once. A missing value makes the peak unavailable. An interval crossing a slot boundary contributes to both slots, even when its final gauge reading falls outside the earlier slot.
:::

:::theorem "uniform-slot-sweep" (parent := "forecast-implementation") (uses := "measured-slot-projection") (lean := "Hydra.Usage.PhaseAlignment.sweep, Hydra.Usage.PhaseAlignment.sweep_eq_map")
The sweep visits slots in order and discards intervals that end by the current slot's right edge. For every input, its result equals the array of independent estimates at starts `i * width`, with the same recording offset. This includes missing values. Zero width or a zero-duration interval leaves every slot unavailable.
:::

:::theorem "common-forecast-support" (parent := "forecast-implementation") (uses := "measured-slot-projection") (lean := "Hydra.Scheduler.CommonDimensions.Dimension, Hydra.Scheduler.CommonDimensions.Row, Hydra.Scheduler.CommonDimensions.Supported, Hydra.Scheduler.CommonDimensions.keep, Hydra.Scheduler.CommonDimensions.mem_keep_iff, Hydra.Scheduler.CommonDimensions.peer_kept, Hydra.Scheduler.CommonDimensions.keep_strict, Hydra.Scheduler.CommonDimensions.project?, Hydra.Scheduler.CommonDimensions.project_keep, Hydra.Scheduler.CommonDimensions.project_exact")
Give each alternative one row of estimates and each worker and measurement key one column. A column has support when its held load and the value in every row are known. A column survives exactly when the matrix has the expected shape, it has support on an offered worker and every offered worker has support for that key. The corresponding columns on those workers also survive. Several alternatives can name the same worker. Retained indices are strictly increasing, so the projection preserves the original order without repeating a column.

Projecting the baseline or any of the supplied rows succeeds even for an empty selection of columns. Each result contains exactly one value per retained index, equal to the known value at that index in the source row.

The comparison operates on supplied keys. The caller must use distinct worker and key pairs and give equal keys the same measurement meaning.
:::

:::definition "aligned-recording-forecast" (parent := "forecast-implementation") (uses := "recording-selection, uniform-slot-sweep, common-forecast-support, phase-forecast-feed") (lean := "Hydra.Scheduler.RecordingForecast.Config, Hydra.Scheduler.RecordingForecast.Offer, Hydra.Scheduler.RecordingForecast.Alignment, Hydra.Scheduler.RecordingForecast.Report, Hydra.Scheduler.RecordingForecast.project, Hydra.Scheduler.RecordingForecast.generate, Hydra.Scheduler.PhaseTelemetry.Grid.validate, Hydra.Scheduler.PhaseTelemetry.pointValue, Hydra.Scheduler.PhaseTelemetry.checkMeasurement")
In `recordings` mode the generator reads one recording per file. The operator chooses the history and an age cut no later than the grid origin. For each match the report distinguishes the time the operator chose for this comparison (`cutMs`) from the time the generator acquired the files (`acquiredAtMs`). A later replay can use the same cut. A timestamp before the cut cannot establish that the recording was already available then.

For each matched offer, add the proposed delay from grid origin to the reference event and the measured delay from that event to the first reading. The report records both delays and their sum in microseconds. For example, a proposed post-spawn marker at 300 ms and a first reading 200 ms later place the first reading 500 ms after the grid origin. A slot starting at 400 ms lacks full coverage even if the recording extends past its end. The generator cannot fill either tail from a stop reason.

The adapter averages CPU over each recorded interval, rounding up to milli-threads. The other metrics use the sampled gauges. The adapter sweeps each compatible series on the proposed worker. A measurement key combines metric, slot and population, with the memory basis included for memory. Each destination needs the same key with a known baseline and complete estimates. Missing a reading or held quantity removes that key across destinations. A failed selection leaves the entire row unknown, so no key survives. Without common support, the report supplies no placement comparison.
:::

The zero assigned to an offer on another worker's column assumes that the demand is local. Suppose A has a CPU estimate and B has none. Keeping A's column alone would charge the offer on A while the offer on B contributes zero there. Requiring the key on both workers prevents that asymmetry. Neither worker's missing demand can be inferred from the other's reading.

:::theorem "forecast-selection-coverage" (parent := "forecast-implementation") (uses := "aligned-recording-forecast, phase-forecast-rejection") (lean := "Hydra.Scheduler.RecordingForecast.project_perm, Hydra.Scheduler.RecordingForecast.charge_matches_offer, Hydra.Scheduler.RecordingForecast.charge_requires_selection, Hydra.Scheduler.RecordingForecast.project_missing, Hydra.Scheduler.RecordingForecast.rejected_preserves_incumbent")
Reordering the supplied history preserves the projection at fixed configuration and acquisition time. Suppose a projected report supplies a charge, even a zero vector. Some configured offer matches the request and alternative identifiers, worker and work kind. Every configured offer must have a unique recording by citation that passes its selection checks at the cut.

If even one offer fails selection, any resulting report has empty resource and offer arrays. Preparing a comparison against a valid first plan then yields no comparison snapshot. For any second reply, `finishObserved` keeps the first plan and reports `unavailable`.
:::

Citation uniqueness leaves the measurements unauthenticated. Replacing the only recording with another valid series under that citation can change the estimate.

## What can recorded CPU usage establish?

:::theorem "recorded-cpu-slots" (parent := "forecast-implementation") (uses := "aligned-recording-forecast, consecutive-phase-accounting, uniform-slot-sweep") (lean := "Hydra.Scheduler.RecordingForecast.Offer.recordedCharges, Hydra.Scheduler.RecordingForecast.ComparableCpu, Hydra.Scheduler.RecordingForecast.Offer.recorded_cpu_iff, Hydra.Scheduler.RecordingForecast.Bounds, Hydra.Scheduler.RecordingForecast.bounds_interval_iff, Hydra.Scheduler.RecordingForecast.pointValue_le_iff, Hydra.Scheduler.RecordingForecast.rates, Hydra.Scheduler.RecordingForecast.cpu_estimate_iff, Hydra.Scheduler.RecordingForecast.sampling_hides_burst")
Consider the CPU series on the proposed worker after selection and before filtering for common support. For a slot in the held array, the projector supplies a local rate exactly when the clocks and population domains are present and agree, the slot has positive width and full coverage after adding both offsets, every interval has positive duration and at least one interval overlaps the slot with all overlapping CPU increments known.

The rate is the least whole number of milli-threads covering each overlapping interval's average. For a sampler interval this means that the counter increase times 1000 is at most the rate times elapsed microseconds. The calculation uses the whole interval even for a partial overlap. Ten microseconds of CPU over twenty microseconds give two ten-microsecond slots 500 each. A reading at the boundary can expose the same total as 1000 followed by zero. The rate alone cannot bound a burst.
:::

:::theorem "duration-and-cpu-totals" (parent := "forecast-implementation") (uses := "recorded-cpu-slots") (lean := "Hydra.Scheduler.RecordingForecast.totals_hide_phase")
Elapsed time and total CPU use cannot determine a job's first CPU slot. For any valid profile attribution with a measurement scope, consider two possible recordings with identical metadata. Both sample at 0, 10 and 20 microseconds and use ten microseconds of CPU. One uses all ten before the middle reading, the other after it.

The same offer selects each recording in its own singleton history. With both offsets zero, the first ten-microsecond slot receives 1000 milli-threads or zero, respectively. These are recorded prefixes. Neither establishes completion, future demand or a grant decision.
:::

:::theorem "paused-forecast" (parent := "forecast-implementation") (uses := "recorded-cpu-slots, paused-accounting") (lean := "Hydra.Usage.Pause.slot_bound, Hydra.Usage.Pause.compression_changes_forecast")
On the proposed worker, a successful local CPU estimate bounds each overlapping sample’s average over its full elapsed duration. With an accepted split, CPU microseconds times 1000 are at most the rate in milli-threads times the sum of paused and eligible microseconds.

Deleting eight microseconds with zero CPU use and 30 sampled bytes moves a later interval into the first slot. That slot now shows 500 milli-threads and 10 bytes. Halving the duration of the later sample doubles its rate with no change in CPU work.
:::

:::theorem "held-load-projection" (parent := "forecast-implementation") (uses := "aligned-recording-forecast, consecutive-phase-accounting") (lean := "Hydra.Scheduler.HeldLoad.Plan, Hydra.Scheduler.HeldLoad.Binding, Hydra.Scheduler.HeldLoad.Sample, Hydra.Scheduler.HeldLoad.Config, Hydra.Scheduler.HeldLoad.observe, Hydra.Scheduler.HeldLoad.held, Hydra.Scheduler.HeldLoad.grid, Hydra.Scheduler.HeldLoad.cell_eq_some_iff, Hydra.Scheduler.HeldLoad.held_prefix, Hydra.Scheduler.HeldLoad.held_of_observe_none, Hydra.Scheduler.HeldLoad.project")
A Lean caller estimates competing load from one expected meter and one reading pair per worker. Duplicate bindings or samples leave estimates unknown, as do bindings that reuse a scope identity or incarnation across workers on one provider and clock. The {bpref "common-forecast-support"}[recording comparison] preserves measured zero and drops unsupported metric and slot pairs across destinations.

An advisory cell carries `v` exactly when the matched observation yields `v` and these conditions hold. The slot index is in range and its width is positive. The cut lies between the last reading and grid origin inclusive. The first reading is at most `maxAgeUsec` old at the cut. The slot ends within `persistUsec` of the last reading, including the delay from cut to grid origin. Before the common support check, every earlier slot in that series carries the same value. Without a matching observation all its slots remain unknown.

The forecast carries forward average CPU rounded up to milli-threads or the final memory or runnable reading. Even measured zero can precede a burst.

`project` supplies a snapshot identifier and exclusive deadline for {bpref "phase-forecast-feed"}[separate checks at use]. It acquires no readings. Operators must establish the mapping from UTC to each elapsed clock, counter continuity and disjoint populations covering all competing work, including superseded executions, while excluding proposed work.
:::

:::theorem "recording-forecast-correspondence" (parent := "forecast-implementation") (uses := "recorded-cpu-slots, held-load-projection, forecast-selection-coverage, managed-evaluation-phase-attachment, queue-recording-forecast") (tags := "open-obligation")
*Open obligation.* Establish that the input history was available at the decision, that its reference events and measurement scopes describe comparable work, and that each worker's baseline accounts for concurrent demand. Justify the assumption that other destinations incur no charge, or model shared demand separately. Determine what coverage remains after dropping incomparable slots. The retained values can omit the busiest part of an execution. A physical bound needs separate reservations and enforcement.
:::

## Checking live readings and historical forecasts

:::definition "scoped-load-observation" (parent := "forecast-implementation") (uses := "validated-placement-candidates, scoped-load-exchange, held-load-projection, phase-advice-effect") (lean := "Hydra.Controller.DurableQueue.LiveComparison, Hydra.Controller.Planning.OfferedRefinement, Hydra.Controller.Planning.Measured.Policy, Hydra.Controller.Planning.Measured.refine, Hydra.Controller.Planning.Scope.Capture.check, Hydra.Controller.Planning.Scope.Capture.check_eq_some_iff")
A Lean caller can supply a live comparison to `DurableQueue.run`. Combining it with a file input is an error. For a validated nonempty first plan, `Measured.refine` verifies the reservation lineage. Local policy selects a recording target from the original grant call for every alternative of each selected request. The adapter checks the request, alternative, machine and work kind. It takes the offers and parent snapshot identity from this capture, overriding the policy template.

The observation callback receives a tag with the ledger domain, identity, pool and a challenge drawn from 32 random bytes. The gate returns the exact payload if and only if all three names are nonblank, the challenge has the required length and the reply echoes the whole tag. Challenge uniqueness is assumed. A repeated tag could admit an earlier reply.

Policy supplies the history before fetching readings. The adapter timestamps acquisition after the fetch. It checks applicability at that time and on both sides of the second planner call, requires nondecreasing clock readings and verifies the lineage again after the call. A missing binding, failed check or caught I/O error leaves the first plan available. The caller must bound the callbacks and establish workload selection, history availability at the cut, clock alignment, meter coverage and truthful observations. This library interface supplies neither a meter service nor grant authorization.

In `lean-tests/MeasuredAdmission.lean`, changing the source on an initially unselected alternative leaves the entire snapshot unchanged. The fixture policy checks that alternative’s call and declines to choose a recording. The original plan survives. This check depends on the policy’s knowledge of the workload.
:::

:::definition "queue-recording-forecast" (parent := "forecast-implementation") (uses := "durable-queue-admission, scoped-load-observation, recorded-cpu-slots, forecast-selection-coverage") (lean := "Hydra.Controller.Planning.RecordingFile.Expected, Hydra.Controller.Planning.RecordingFile.matchesCalls, Hydra.Controller.Planning.RecordingFile.matchesCalls_iff, Hydra.Controller.Planning.RecordingFile.refine, Hydra.Controller.Planning.Measured.compareReport")
Set the queue's `recordingForecast` to the path of a protected {bpref "aligned-recording-forecast"}[recording configuration]. Choose at most one of `forecast`, `recordingForecast`, `localityForecast`, `workerLocality` or a library comparison. The queue rereads the configuration for each nonempty checked plan. Protect it like the queue configuration. It contains local descriptors and selects the files the queue will read. Relative paths use the queue process's working directory.

Supply the reservation lineage's `domain` and identity (`ledger`), its `pool`, the parent `snapshotId` and an exclusive `validUntilMs`. On each recording offer include `operation` and `claimant` as canonical decimal strings and the exact first-grant `descriptor`, including the capacity binding for a named pool. Every listed request and alternative must match a captured call with these inputs. For each request in the incumbent, the comparison needs charges matching the worker and kind on every alternative. A changed descriptor on the second worker can therefore disable the comparison even when the first worker won and the planner sees an identical snapshot.

The queue checks the lineage before reading and after planning. It checks the validity window after projection and on both sides of the advisory call. A failed check leaves the hard plan available. The planner receives projected resources and alternatives. The planner request omits the grant descriptor, claimant and operation. The local planning report can include the operation. Snapshots and calls can recur within the window. With a supplied grid, the queue checks recording age at the configured cut. The operator must establish baseline relevance, workload comparability, history authenticity and bounded reads.
:::

:::theorem "metered-recording-cut" (parent := "forecast-implementation") (uses := "queue-recording-forecast, held-load-projection") (lean := "Hydra.Controller.Planning.Baseline.Pair, Hydra.Controller.Planning.Baseline.Policy, Hydra.Controller.Planning.Baseline.bindAt, Hydra.Controller.Planning.Baseline.bindAt_window_iff, Hydra.Controller.Planning.Baseline.generate, Hydra.Scheduler.RecordingForecast.readHistory")
For a metered baseline the queue reads history files and worker readings before taking a single UTC cut. That cut determines recording age and the start of the elapsed grid. The same execution, worker, kind, reference and deadline checks apply. The alignment records the proposed event offset, first-reading lag and exclusive end of the measured prefix (`observedEndUsec`) on the proposed grid. A sample limit leaves later demand unknown.

For two readings from one worker with increasing elapsed timestamps, let the delay be the time from the final reading to this cut. Binding and both window checks hold exactly when the meter matches, the final timestamp is at or before the cut, the interval duration plus delay fits the age limit, and the delay plus the time from the cut to the slot's end fits the persistence horizon. A 100 μs interval delivered 1 ms later needs at least 1100 μs of age allowance. A slot ending 200 μs after the cut needs at least 1200 μs of persistence. A missing counter supplies no CPU estimate.

The provider must relate its UTC stamp to the final elapsed reading, including clock offset, drift and rounding. Operators must ensure counter continuity, disjoint coverage of competing work, historical attribution including the original population, and bounded reads. A repeated valid file can still pass. A planning reply within the explicit deadline can arrive after a predicted slot ends. The comparison grants no physical capacity.
:::

# Comparing worker stores
%%%
tag := "store-comparison-adapters"
%%%

:::group "worker-locality-implementation"
Worker store comparisons
:::

Two eligible workers can each lack two paths. One needs the derivation and a large builder. The other needs the same derivation and a small data file. Counting paths cannot distinguish them. Compare the uncompressed sizes of the missing inputs before committing either assignment.

:::theorem "placement-transfer-estimate" (parent := "worker-locality-implementation") (uses := "phase-advice-effect, phase-advice-fallback") (lean := "Hydra.Scheduler.Locality.Estimate, Hydra.Scheduler.Locality.total, Hydra.Scheduler.Locality.forecast, Hydra.Scheduler.Locality.prefer, Hydra.Scheduler.Locality.prefer_spec")
Given a validated first plan, the transfer comparison preserves its selected requests in order and passes validation under the original hard limits. Whenever the returned plan differs, both plans have complete transfer estimates and the returned sum is strictly smaller.
:::

:::definition "queue-locality-forecast" (parent := "worker-locality-implementation") (uses := "placement-transfer-estimate, queue-recording-forecast, phase-forecast-guard") (lean := "Hydra.Controller.Planning.LocalityFile.refine")
Set `localityForecast` to a protected JSON file. Supply the same reservation `domain`, `ledger`, `pool`, parent `snapshotId` and first-grant call fields as for a {bpref "queue-recording-forecast"}[recording]. Require `originMs` and `validUntilMs` in Unix milliseconds. The queue checks lineage and checks the clock before and after comparison within that half-open interval. Each entry in `offers` names a distinct `request` and `alternative`, the exact `operation`, `claimant` and `descriptor`, a `machine`, a `kind` of `evaluation` or `realization`, and a natural number `transferBytes`. Every listed call must match. For every alternative of every selected request the comparison also needs a matching machine and kind.

The queue asks the same planner once more, adding a resource named `transferBytes` with a limit one byte below the first sum. Unknown costs, a zero first sum, a resource name collision, an expired estimate or a partial reply leave the first plan intact. A complete reply must pass the {bpref "placement-transfer-estimate"}[strict comparison]. For example, a cheaper worker needing three cores cannot displace the first choice under a two-core limit. A different offer is possible only if it was eligible for the initial observation. The grant still uses the original binding and demand.
:::

The operator supplies comparable estimates for the actual stores and routes, including expected verification and import traffic. Even a warm store may require remote verification. A snapshot identifier can recur after restart. Keep estimates tied to the same worker instance and store history until expiry. Adding independent estimates can double-count a dependency shared by two jobs. The comparison establishes neither minimum cost nor actual network savings. For live derivation staging observations, see {bpref "queue-worker-locality"}[worker locality].

## Comparing individual offers

:::theorem "worker-footprint-reply" (parent := "worker-locality-implementation") (uses := "placement-transfer-estimate") (lean := "Hydra.Agent.Grpc.Footprint.encodeRequest, Hydra.Agent.Grpc.Footprint.decodeRequest, Hydra.Agent.Grpc.Footprint.encodeReply, Hydra.Agent.Grpc.Footprint.decodeReply_exact, Hydra.Agent.Grpc.Footprint.register, Hydra.Agent.Grpc.Footprint.client")
The unary body decoder accepts a number only in the canonical reply encoding for that number and the SHA-256 digest of the exact request bytes. Each request binds a 32-byte challenge, the configured store scope and the proposed call including its claimant, generation, operation, replacement expectation and named descriptor. A zero requires the explicit decimal string `0`. The `WorkerFootprint.lean` fixture rejects a dropped count and a measured zero replayed for a different invocation of the same proposal.

Requests carry at most 32 KiB and replies at most 132 bytes of protobuf data. The descriptor allows up to 16384 UTF-8 bytes and the count up to 64 decimal digits. The scalar counts missing uncompressed NAR bytes in the requested derivation closure. A trusted route, distinct challenges, stable canonical encoding, absence of digest collisions for the compared calls and a fixed store incarnation over the advice window remain assumptions. The digest authenticates no peer. This check establishes neither physical presence at execution nor actual traffic savings.
:::

:::theorem "worker-locality-probe" (parent := "worker-locality-implementation") (uses := "named-realization-eligibility-adapter, validated-placement-candidates") (lean := "Hydra.Controller.Planning.WorkerLocality.Observe, Hydra.Controller.Planning.WorkerLocality.Target, Hydra.Controller.Planning.WorkerLocality.Observed, Hydra.Controller.Planning.WorkerLocality.probe, Hydra.Controller.Planning.WorkerLocality.probe_observed")
Every score returned by a successful probe batch, including zero, has a successful observation for that captured offer. The call uses the exact request generation and named grant inputs, the endpoint and store scope for its claimant, and the comparison deadline. Matching this observation to a physical store requires trusted routing and worker evidence.
:::

:::theorem "worker-locality-comparison" (parent := "worker-locality-implementation") (uses := "placement-transfer-estimate") (lean := "Hydra.Controller.Planning.WorkerLocality.finish, Hydra.Controller.Planning.WorkerLocality.finish_spec")
Starting with a checked plan, the comparison preserves its ordered work and original hard limits. A change requires a strictly smaller reported sum and both planning clock readings in order, at or after the start and strictly before the deadline.
:::

:::definition "queue-worker-locality" (parent := "worker-locality-implementation") (uses := "worker-locality-probe, worker-locality-comparison, worker-footprint-reply, derivation-footprint-estimate") (lean := "Hydra.Controller.Planning.WorkerLocality.Config, Hydra.Controller.Planning.WorkerLocality.Config.validate, Hydra.Controller.Planning.WorkerLocality.refine")
For an eligible batch of realizations the queue requests each worker's {bpref "derivation-footprint-estimate"}[missing uncompressed NAR bytes] for staging the selected derivation closure. It checks all routes before asking. For one request, the alternatives must agree on the derivation path, output name, optional output path and store directory. Operators must ensure the origins agree on the actual derivation and its closure.

The queue checks ledger lineage before probing and again after the second planner call. A missing {bpref "worker-footprint-reply"}[reply] or a failed comparison keeps the original placement. The extra dimension `transferBytes` carries only this staging measure. Admission checks the original binding, eligibility and resources. New probes cannot move an existing grant.
:::

The sum counts each job’s missing inputs separately. Suppose both stores lack each job’s 984-byte derivation and a 1024-byte input for each job. Only job two needs another 128 bytes missing on A and present on B. Moving job two from A to B while keeping job one on A lowers the sum from 4144 to 4016 bytes. If the jobs share the missing 1024-byte path, counting each missing path once per store gives 3120 bytes before the move and 4016 after it. For separate paths the distinct totals are 4144 and 4016. The four scores cannot distinguish these cases. A successful {bpref "worker-footprint-group"}[group observation] of both jobs on A under one profile can distinguish them under stable registrations. The default comparison accepts the smaller sum in either case if all other checks pass. The optional {bpref "worker-locality-grouped"}[per-store check] keeps both jobs on A in the shared case.

The {ref "worker-locality-checks"}[synthetic comparison] concerns proposals. A proposed grant can still lose a race. The estimate excludes source verification, compression, later substitutes and build traffic.

:::theorem "worker-locality-change" (parent := "worker-locality-implementation") (uses := "queue-worker-locality, validated-placement-candidates") (lean := "Hydra.Scheduler.Locality.coverage, Hydra.Scheduler.Locality.total_sum, Hydra.Controller.Planning.WorkerLocality.Improvement, Hydra.Controller.Planning.WorkerLocality.Compared, Hydra.Controller.Planning.WorkerLocality.refine_changed, Hydra.Controller.Planning.WorkerLocality.Bound, Hydra.Controller.Planning.WorkerLocality.candidates_trace")
Suppose candidate generation succeeds with per-offer locality and uses the same planner for initial placement and any comparison. The first call produced a plan that passed validation. The returned calls match the captured bindings in plan order. They follow either that first plan or the result of a successful comparison.

A change requires an observation for every alternative of every selected request, including alternatives selected by neither plan. The two ledger lineage checks succeeded. The same planner’s second answer passed validation on the projected snapshot. The clock reading after the second lineage check was strictly before the deadline. The restored plan satisfies the original hard limits, preserves the ordered requests and has a strictly smaller sum of reported missing bytes. A returned call still needs admission.
:::

With scores of 7, 3 and 0 bytes, a change from 7 to 3 can pass even though 0 is cheaper. Without a reply from the third worker, that change cannot pass. The comparison assumes a reliable clock. It does not use its pool argument to authenticate the ledger.

## What does a worker measure?

:::theorem "worker-footprint-exchange" (parent := "worker-locality-implementation") (uses := "authority-call-exchange, worker-footprint-reply") (lean := "Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Query, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.answers, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Delivered, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.exchange_iff, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.caller_trace, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.absent, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.old_zero")
The two projected endpoints can finish with the caller receiving a given count exactly when the request decodes back to the submitted proposal and the worker callback on its descriptor returns that count within the reply field bound. The request includes the store scope and challenge. Completion projects to the caller's request and correlated response. A missing reading cannot supply even zero. If a previous query is reused, a canonical zero can still decode under the codec assumption even when the new observation is missing.
:::

:::theorem "worker-footprint-observation" (parent := "worker-locality-implementation") (uses := "worker-footprint-exchange, worker-locality-probe") (lean := "Hydra.Agent.Grpc.Footprint.fetch, Hydra.Controller.Planning.WorkerLocality.Grpc.endpoint, Hydra.Controller.Planning.WorkerLocality.Grpc.observe, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Paired, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Roundtrip, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.client_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.stale, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.handler_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.observed, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.score")
Each returned estimate using the scheduler's worker observer admits such an exchange at the captured claimant and store scope. The client validates its own request, fetches the reply and checks time again. A post-fetch reading at either deadline excludes every score. An OK handler response requires the corresponding callback to have returned a count.

This bridge assumes that successful fetches for the checked requests correspond to OK handler runs on identical bytes at the provisioned worker and that bounded canonical reply values round-trip. Client and worker IO states are separate. The result gives a matching execution for each score, with no chronology across hosts or inventory guarantee at execution time. Protect routing, use distinct challenges and keep store identity fixed.
:::

:::theorem "worker-footprint-selection" (parent := "worker-locality-implementation") (uses := "worker-footprint-observation, named-realization-eligibility-adapter, derivation-footprint-estimate") (lean := "Hydra.Agent.LaunchScope.Preparation.directStores, Hydra.Agent.LaunchScope.Preparation.ProvisionedScope.supportsFootprint, Hydra.Agent.LaunchScope.Preparation.footprintSelection, Hydra.Agent.LaunchScope.Preparation.footprint, Hydra.Controller.Planning.WorkerLocality.Target.Measured, Hydra.Controller.Planning.WorkerLocality.Target.measured, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.measured, Hydra.Controller.Planning.WorkerLocality.Target.Measured.direct, Hydra.Controller.Planning.WorkerLocality.Target.split_stores")
Suppose each worker route and store pin select a Nix executable and a table of launch profiles. Assume the footprint reply codec round trip and pair successful fetches with the configured handler. Each observed score then has a completed exchange for the captured proposal. On that exchange’s worker step the callback estimates the derivation named by the offer, using a profile that resolves the same work and output.

For a direct cache, the estimate uses the profile’s cache and target. The worker and offer agree on the origin and target selectors and store directory. If the origin and target selectors differ, this direct profile cannot report even a measured zero. The probe invokes no staging or launch claim. A matching registration can outlive damaged contents.
:::

## Counting shared inputs once per store

:::theorem "worker-footprint-group" (parent := "worker-locality-implementation") (uses := "authority-call-exchange, worker-footprint-selection") (lean := "Hydra.Agent.Grpc.Footprint.Group.decodeRequest, Hydra.Agent.Grpc.Footprint.Group.register, Hydra.Agent.LaunchScope.Preparation.footprintGroup, Hydra.Controller.Planning.WorkerLocality.Grpc.observeGroup, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.Query, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.answers, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.Delivered, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.exchange_iff, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.unavailable, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.unsupported, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.client_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.handler_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.Paired, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.measured")
The projected endpoints can deliver a count from any initial service cell exactly when the reply cites the same query, decoding recovers the exact ordered proposals and its callback on the ordered descriptors returns the count within the reply bound. Reordering distinct proposals changes the query even if their descriptors coincide. A missing reading cannot supply zero. If no fetch can succeed for this group, the client returns no estimate.

For a successful group observation, the client’s clock readings before and after the fetch precede both the route and comparison deadlines. Assume the bounded reply codec round trip and pair each successful fetch with an OK handler run on identical bytes using `footprintGroup` with the configured profile table. The observation then admits such an exchange. The worker resolved every descriptor against the supplied table and selected one profile name. The {bpref "derivation-footprint-estimate"}[group estimator] returned that count for the selected derivation paths using the first selection’s cache or origin, target and store directory.
:::

:::theorem "worker-locality-union" (parent := "worker-locality-implementation") (uses := "worker-locality-change") (lean := "Hydra.Scheduler.Locality.Grouped.compatible, Hydra.Scheduler.Locality.Grouped.improves, Hydra.Scheduler.Locality.Grouped.improves_spec, Hydra.Scheduler.Locality.Grouped.Inventory.cost, Hydra.Scheduler.Locality.Grouped.Inventory.reports, Hydra.Scheduler.Locality.Grouped.Inventory.accounts, Hydra.Scheduler.Locality.Grouped.improves_cost")
The grouped check accepts only a strict decrease in the sum of the changed stores’ joint readings. It requires distinct store identifiers. Each group total must cover every individual estimate and cannot exceed their sum. At each receiving store, a root on both sides must have the same individual estimate. In either direction, adding roots can increase the total by at most their individual estimates.

Interpret every selected offer as its receiving store and derivation. Assume stable missing closures and sizes. Require the changed groups and the same omitted roots to cover each placement exactly, with the omitted groups at other stores. Each group reading must count a complete duplicate-free list of paths missing from its roots’ closures. Acceptance then strictly reduces missing bytes for the full placement. Two roots at one store count a shared path once. A second store missing that path counts it again.

These checks cannot establish complete replies, identify aliases between destinations or guarantee stable registrations. A plausible but incorrect joint reading can pass all the numeric bounds. This comparison establishes neither a global minimum nor fewer bytes on the network.
:::

:::definition "worker-locality-grouped" (parent := "worker-locality-implementation") (uses := "worker-locality-union, worker-footprint-group") (lean := "Hydra.Controller.Planning.WorkerLocality.ObserveGroup, Hydra.Controller.Planning.WorkerLocality.Grouped.costs, Hydra.Controller.Planning.WorkerLocality.Grouped.decideChange, Hydra.Controller.Planning.WorkerLocality.Grouped.refine")
Only a proposed change with a lower additive sum reaches this check. Recover the selected offers from the captured batch. Group them in plan order by claimant and its pinned route, independently of the planner’s machine labels. Require one launch profile per claimant across both plans. Scalar readings for the same claimant, profile and derivation must agree across the batch, including unselected offers.

Identical ordered groups cancel. For each remaining store compare both sides. An empty group costs zero. One job reuses its scalar reading. A larger group requires one joint observation with every exact proposal, including distinct requests for the same derivation. Each derivation contributes once to the bounds. Missing, inconsistent, unsupported or late readings and a tie or increase in the combined cost leave the first plan in place with `unavailable`. There is no third planner call.
:::

:::theorem "worker-locality-grouped-change" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped") (lean := "Hydra.Controller.Planning.WorkerLocality.Grouped.refine_changed")
Given a valid first plan, a successful `Grouped.refine` that changes the placement supplies the additive comparison trace, successful scalar probes and the strict improvement on the restored offers. Pricing the same two plans with that scalar table returned compatible readings whose combined sum strictly decreased. A final lineage check succeeded and the next clock reading preceded the original deadline.

Stable registrations matter even when the numbers pass every check. Two roots missing 100 bytes each can have 80 bytes in common, giving a joint cost of 120. If the missing paths become disjoint, the same individual scores now give a joint cost of 200. Acting on the earlier reading can reverse the apparent saving.
:::

:::theorem "worker-locality-grouped-cost" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped-change, worker-locality-union") (lean := "Hydra.Controller.Planning.WorkerLocality.Grouped.destination, Hydra.Controller.Planning.WorkerLocality.Grouped.destination_target, Hydra.Controller.Planning.WorkerLocality.Grouped.costs_groups, Hydra.Scheduler.Locality.Grouped.coverage, Hydra.Controller.Planning.WorkerLocality.Grouped.moved_cost")
Suppose `Grouped.refine` changes a valid first plan. For any stable inventory that explains both totals at each compared store in that run, including reused singleton counts, the new plan strictly reduces the uncompressed NAR bytes missing across the full placement. Each path counts once per claimant. To interpret this as a physical store comparison, distinct claimants must identify distinct receiving stores.

For every probe target, the original proposal gives exactly the claimant and derivation path used in pricing. At each compared store the priced roots on each side form exactly the selected set. At each omitted store the two sets agree. Adding those common roots back covers both plans without counting a compared store again. This supplies the coverage and separation required by the {bpref "worker-locality-union"}[cost theorem].

In the shared-input example above, dropping B from the comparison would show a fall from 3120 to 2008 bytes at A. The additional 2008 at B brings the total to 4016. B cannot be omitted because its selected roots changed.
:::

:::definition "worker-locality-accounting" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped") (lean := "Hydra.Controller.DurableQueue.WorkerComparison, Hydra.Controller.DurableQueue.Accounting, Hydra.Controller.DurableQueue.run, Hydra.Controller.DurableQueue.runFile, Hydra.Controller.Planning.WorkerLocality.Grouped.validate")
The named queue defaults to `perOffer` when worker locality is enabled. Selecting `perStore` requires distinct store pins and the group observer supplied by the scheduler. This choice can veto a placement change. Eligibility and hard grant checks remain separate. See {ref "worker-locality-deployment"}[configuration and upgrades].
:::

## Relating an estimate to staging

:::theorem "worker-footprint-staging" (parent := "worker-locality-implementation") (uses := "worker-footprint-selection, named-staged-start") (lean := "Hydra.Controller.Planning.WorkerLocality.Target.Measured.staged_start")
Consider a measured direct profile. Suppose a dispatch carries the proposal’s key, operation, claimant and full reservation descriptor with an assignment. Install the named launch check using the same Nix executable and profile table. If the instance-bound worker returns `.started` for that dispatch, it requested a copy of the measured derivation from the same cache. The receiving store has the measured target selector. The worker still checked the current dispatch, staged the inputs, rechecked the pending handle and acquired the instance claim before submitting work.
:::

Changing only the operator’s profile table can point the same descriptor at a different cache. The scheduler’s eligibility reader can also use its own metadata source. The deployment must bind selectors to the intended stores and authenticate the claim authority. The two calls are separate observations. The theorem establishes neither their temporal order nor whether they reached the same Pod. Registration can change between observations. Neither the estimate nor agreement on selectors establishes a grant, availability or actual transfer size.

:::theorem "worker-locality-correspondence" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped-cost, worker-locality-accounting, worker-footprint-staging, named-realization-eligibility-correspondence, nix-store-refinement") (tags := "open-obligation")
*Open obligation.* Relate each observed registration to the configured worker’s actual store and to a common interpretation of the selected derivation at every origin. The worker and scheduler can agree on an obsolete identifier if the operator restores a different store under the same label. Justify distinct physical stores for distinct claimants and faithful counts under consistent metadata and registrations across calls. Account for changes between observation, admission and launch. To claim less network traffic, measure verification, compression, shared imports, retries and substitutions for the grants that actually won. The {ref "warm-transfer-checks"}[paired cache test] counts completed response bodies. Extra metadata can outweigh a smaller archive. Neither the proposal sum nor this count establishes total network cost.
:::
