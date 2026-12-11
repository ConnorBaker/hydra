import Hydra.Denotation.JobPublication
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Status and roadmap" =>
%%%
tag := "status"
%%%

The design centers on what callers can establish from partial discovery, realization outcomes, and durable observations. The first end-to-end obligation is to justify that a discovered job leads to a usable named output in a specified destination. Replacing the controller process, the worker, and the authority each adds a different failure to that obligation.

# Checked models and open specifications

The Blueprint attaches Lean declarations to individual claims. The prose specifications mark the parts that still need formal definitions or preservation laws.

* *Evidence and discovery.* Lean checks finite supports and {bpref "job-membership"}[historical membership] indexed by invocation. Equal effective inputs can have distinct histories. {bpref "evaluation-promotion-observations"}[The promotion law] preserves covered reports and retained terminal markers when the serving history extends the protected prefix through promotion. Absence still requires certified coverage. The evaluator correspondence must establish provenance and coverage.
* *Realization and destinations.* Lean checks {bpref "attributed-job-publication"}[the composed publication witness] and {bpref "joint-artifact-capabilities"}[joint realization and destination capabilities]. The {bpref "nix-verified-output-transfer"}[Nix adapter] checks the entire receiving closure against the origin. The {bpref "gateway-retained-publication"}[opt-in SQLite gateway] preserves recorded success and recovers the published path when current retention verifies. General provenance, coherent live capture, and mutable publication authority remain open.
* *Requests and standing policies.* Lean checks immutable terminal decisions, rejection of stale attempts, and {bpref "grant-receipt-replay"}[receipt replay]. {bpref "protected-authority-promotion-history"}[Promotion] preserves protected decisions, report prefixes, and grant receipts in the guarded journal model. The {bpref "sqlite-evidenced-completion"}[SQLite adapter] commits the exact success reference with its status. {bpref "shared-work-reasons"}[Withdrawal] preserves work that still has an outstanding reason. Aggregate judgments, the physical effect of withdrawal, retention, and subscriptions need further policy and correspondence.
* *Scheduling.* Lean checks {bpref "selected-job-admission"}[one-output admission] and {bpref "realization-registration-replay"}[stable registration before a grant]. A fresh grant commits capacity and assignment together. {bpref "bounded-prepared-grant-progress"}[Bounded progress] covers a stable exact offer and a later receipt observation. {bpref "exact-prepared-proposal-retirement"}[Retirement] models how to fence an obsolete pending proposal. {bpref "worker-replacement-settlement"}[Worker settlement] requires accounting for work and exercisable launch permissions.
* *Sessions and choreography.* Lean checks role-local paths for {bpref "worker-completion-session"}[worker completion], {bpref "remote-evaluation-page-session"}[report paging], {bpref "report-registration-session"}[registration before checkpoint], and {bpref "placement-caller-session"}[placement advice]. The {bpref "async-evaluation-start-projection"}[asynchronous Start model] projects delayed replies and retries onto its local session. The {bpref "shard-settlement-receipt"}[shard settlement model] relates a lost reply to exact authority replay. Native wire and failure correspondence and {bpref "scheduler-progress"}[progress under churn] remain open.

# Current implementation

## Local orchestration and placement

`hydra-run schedule` reads supplied reports for one selected job output. `hydra-run agent` delegates an admitted output to external Nix. `hydra-run controller` uses `iets` through the {bpref "evaluator-report-interface"}[evaluator interface] and starts work as soon as an accepted report supports admission. It returns evaluation and work outcomes separately. The Lean library also exposes {bpref "nix-derivation-handoff"}[separate-store realization], replayable {bpref "selection-registration-interface"}[pre-grant registrations], and a {bpref "bounded-dispatch-reconciliation"}[bounded concurrent sweep] that checks each current dispatch before starting work. An assigned evaluation can acquire a journal for its attempt and expose reports before its terminal outcome.

`hydra-scheduler` serves {bpref "grpc-snapshot-planner"}[standalone gRPC placement] for evaluation and realization. Its {bpref "durable-queue-admission"}[headless admission queue] reads a configured scope of both registration types and uses inline planning with optional phase forecasts or a {bpref "remote-queue-placement"}[configured gRPC planner]. The remote path submits {bpref "remote-planning-windows"}[byte-bounded windows] of whole requests and durably records the last considered window, including across `--once` invocations. The grant authority adjudicates every placement independently of that cursor. The queue supports a unit pool with optional {bpref "retiring-live-admission"}[retirement-aware admission] or a SQLite {bpref "headless-named-capacity-admission"}[shared named capacity scope]. Bounded registration reads, service under churn, fleet discovery, vector-aware execution and settlement, and archiving confirmed retirements remain deployment work.

{bpref "highs-snapshot-advice"}[The HiGHS service] implements the same finite placement interface as the reference planner. Optional {bpref "phase-forecast-feed"}[phase forecasts] supply the inline planner with recorded realization demand over time. They can be generated from native profile records or from an existing Tribuchet archive. The optional {bpref "managed-realization-cgroup-telemetry"}[Linux observer] captures samples for one exact admitted realization. Automatic collection, equivalent providers on other hosts, evaluation forecasts, and simultaneous planning across known and unknown phase profiles remain open. {bpref "iets-attribute-cost"}[Iets report costs] already carry the evaluator attempt and report position.

## Packaged web app

Run `nix run .#hydra-web -- ./jobsets.json` with the {ref "lean-web-deployment"}[web launcher configuration]. The app runs the Perl UI and Lean jobset gateway together. The local configuration uses one evaluator and an in-memory run registry. The `jobset-gateway` VM submits browser triggers and observes a selected output before evaluation closes. The `stock-nix-distribution` fixture separates the gateway, evaluator, and worker and stages signed closures between stock Nix stores. The `jobset-distribution` fixture exercises the optional store-plugin adapter.

`nix run .#hydra -- ./deployment.json` can also supervise separate {ref "local-hydra-deployment"}[local evaluator and managed realization worker services]. The gateway connects to their gRPC interfaces and uses the same deployment contracts as with remote workers. The `local-hydra` fixture checks a browser trigger, a real evaluation and build, and exact recovery after restarting the bundle.

## Evaluation on separate hosts

The {ref "remote-evaluator-deployment"}[native evaluator app] serves configured Iets profiles and durable report pages. The gateway's {bpref "remote-jobset-registration-recovery"}[recovery sweep] resumes an exact retained attempt. A gateway can also retain a {bpref "web-shard-orchestration"}[static sharded plan] with its trigger and stage early realization from each report's cited source store. The sharded gateway fixture exercises independent origins and recovery of the same run while one producer is open.

The SQLite {bpref "shared-gateway-evaluation"}[shared producer quota] covers configured single-evaluator and {bpref "shared-shard-evaluator-admission"}[static sharded routes]. The {bpref "postgres-gateway-evaluation"}[PostgreSQL quota] covers the single-evaluator route and shares the gateway's writer authority, including cooperative handoff. The configured shard reader limit separately bounds concurrent report readers. In the {bpref "detached-managed-evaluator-capture"}[managed evaluator mode], the capture owner continues recording reports if the gRPC frontend is replaced. Its cgroup supplies whole-attempt evidence within the configured Linux boundary.

The {bpref "sqlite-shard-positive-receipts"}[report authority] preserves the first citation and reuses its realization key. The {bpref "sqlite-shard-parent-seal"}[guarded seal] replays the retained producers before recording success or an unmet finite request. Names outside the established observations remain unknown. {bpref "web-shard-runtime-refinement"}[Sharded runtime correspondence], {bpref "distributed-evaluator-refinement"}[common evaluation interpretation], and {bpref "iets-unrestricted-discovery-coverage"}[unrestricted coverage] remain open.

The optional {bpref "web-mixed-shard-orchestration"}[mixed collector] retains branch inventories alongside reports. Closure checks each replay and {bpref "iets-overlapping-inventory-agreement"}[compares overlapping child membership] across producers. The gateway uses the finite positive requirements of the configured run.

## Realization and publication

The remote gateway can call Nix store endpoints directly. A {bpref "shared-gateway-realization"}[shared realization quota] covers gateway-issued calls and preserves a slot while a reply is uncertain. With {bpref "shared-gateway-historical-realizations"}[historical realization receipts], the gateway can recover the winning worker and selected path after restart. The {bpref "gateway-retained-publication"}[retained publication mode] adds evidence at a colocated destination and can share that registry and quota. Its fixture recovers recorded success and separately observes loss of current retention.

The {bpref "web-native-worker-realization"}[native worker route] gives a single-evaluator jobset status-only completion with a fixed profile and a colocated SQLite ledger or a {bpref "postgres-managed-worker-launches"}[shared fixed PostgreSQL writer]. The {bpref "managed-local-nix-execution"}[managed local worker] can settle a consumed launch after its whole execution boundary is quiescent. The `managed-nix-worker` fixture observes a successful output while a descendant stays live and checks that capacity becomes available after the whole boundary closes. It also recovers the result after supervisor loss. The {bpref "controller-worker-trace-refinement"}[native session correspondence], {bpref "remote-execution-boundary"}[external execution boundary], dynamic placement, and retained publication through native worker control remain open.

# First end-to-end workflow

Start with one accepted job and follow the selected output through one generated derivation into a named store. The proof must preserve which input observation and evaluation supplied the job, which realization supplies each selected output, and what the destination promises to serve. A direct request offers a comparison under the same resolution and output selection.

:::group "end-to-end"
Job to publication
:::

:::theorem "ci-and-direct-realization" (parent := "end-to-end") (uses := "job-membership, realization-witness") (lean := "Hydra.JobPublication.citedResults_of_lookup, Hydra.JobPublication.image_citedResults_of_lookup, Hydra.JobPublication.citedResults_foldl_record")
For an accepted historical job lookup, projecting the results of the attributed request to their outputs gives the corresponding direct request's results. The projection keeps the same selection and acceptance conditions. Extending the accepted history preserves that demand at the original lookup.
:::

:::theorem "attributed-job-publication" (parent := "end-to-end") (uses := "ci-and-direct-realization, compose-output-lookups, reference-closure-certificate") (lean := "Hydra.JobPublication.mem_directResults_iff, Hydra.JobPublication.mem_cited_publication_iff")
An attributed publication requires one accepted historical membership, one coherent generated-output realization for all selected names, and one closed reference certificate for those outputs at the requested destination. The admissible results have exactly those witnesses.
:::

:::theorem "job-output-to-store" (parent := "end-to-end") (uses := "iets-derivation-correspondence, attributed-job-publication, joint-artifact-capabilities, nix-realization-refinement, nix-store-refinement, nix-verified-output-transfer, artifact-publication")
Starting with accepted membership, interpret the job's derivation and the requested output names under that membership's provenance. Resolve generated derivations in a coherent witness and establish that the requested artifacts and their reference closure are accessible in the named destination for the advertised availability guarantee.
Show that composing the adapters yields one destination observation of those exact selected artifacts. Establish the common interpretation of the evaluation report, build witnesses, and destination observation, including when evaluation, realization, and transfer run on different systems.
:::

:::proof "job-output-to-store" (uses := "compose-output-lookups, generated-output-publication, reference-closure-certificate, nix-cited-publication-bridge")
Apply the checked attributed publication theorem once the adapters supply its witnesses. Relate independently captured observations to the same work and destination. A request for availability over an interval carries the separate {bpref "publication-retention-contract"}[retention contract].
:::

## Configured web jobset

:::group "running-jobset"
Configured jobset execution
:::

:::theorem "web-jobset-publication" (parent := "running-jobset") (uses := "job-output-to-store, remote-discovery-refinement, evaluation-start-transport-refinement, jobset-gateway-transport-refinement, assignment-grant-recovery, publication-acknowledgment-refinement")
Relate a configured web jobset and its durable trigger to observed publication of a selected output. After a gateway replacement, recover outstanding work from retained authority and resume the same attributed attempt when its evaluator is available. Show that an eligible selected positive can reach realization while the evaluator remains open, and that the web observation cites the exact decision and publication evidence after a covered failure.
:::

:::proof "web-jobset-publication" (uses := "remote-jobset-registration-recovery, gateway-retained-publication")
Interpret the retained trigger, recovered evaluator report, exact dispatch, and guarded publication receipt as observations of the same request. The tested recovery and retention adapters supply parts of this interpretation under their deployment premises.
:::

:::theorem "replicated-web-jobset-publication" (parent := "running-jobset") (uses := "web-jobset-publication, recoverable-dispatch-refinement, worker-execution-refinement, database-failover-refinement")
Preserve the configured jobset's observations when gateways contend, workers are replaced, or the persistence authority changes. Check shared capacity at the grant, preserve the charge on an uncertain physical attempt, and establish the surviving committed prefix before the successor serves authoritative reads. A deployment that updates a mutable publication name also needs the {bpref "mutable-publication-refinement"}[destination guard].
:::

# Next refinements

## Fixed writer with replaceable gateways

Use the {ref "remote-evaluator-deployment"}[durable remote gateway configuration] to replace gateways while keeping the request registry, producer journals, and their authorities available. The `remote-jobset-gateway` fixture recovers a run through a new gateway and observes the same evaluator invocation. The `sharded-jobset-gateway` fixture exercises early realization from one child while another stays open. The `postgres-native-worker-gateway` VM exercises two gateways and one managed native worker sharing a fixed writer. After gateway loss, replay returns the same trigger and terminal result, and the worker releases the original slot after quiescence.

Reproduce these scenarios using `remote-jobset-gateway`, `sharded-jobset-gateway`, and `reserved-grants` in the {ref "verification"}[pinned test command]. Extend the same workflow to cut execution after trigger acceptance, after the first attributed report, and after realization or publication commits. Assert that a replacement can account for the exact report and retained decision, and that a lost realization reply preserves the original launch claim and capacity hold until the authority can settle it. Relate those observations to {bpref "web-jobset-publication"}[web workflow correspondence], {bpref "job-output-to-store"}[artifact correspondence], and {bpref "recoverable-dispatch-refinement"}[recoverable dispatch]. Connect placement advice to both work classes with a fresh eligibility and capacity check at grant time.

Controller replacement and persistence-authority replacement cover different failures. In the local deployment, the SQLite state and controller can share a host. A fixed PostgreSQL deployment can replace a gateway while its writer remains reachable. The cooperative PostgreSQL route also depends on its separate route ledger and an obtainable writer cutoff. A deployment intended to tolerate loss of any one control-plane host needs replicated ingress, a surviving authority and route for each required scope, and recoverable evaluator and worker state for outstanding attempts. Test those losses through the same client interfaces.

## Cooperative authority handoff

The {bpref "authority-handoff-history"}[checked history] permits a cached route to reach the old writer while it drains. Closing the writer protects the final cut and excludes new old-epoch operations. The {bpref "fenced-route-refinement"}[conditional refinement] lets a successor serve after it applies that protected cut and publishes the route. An earlier authorized reply may arrive during handoff and still have its decision in the surviving history.

Exercise `nix run .#hydra-postgres-promote` with the provision and promote plans in {ref "deployment"}[Deployment and failover]. The direct PostgreSQL adapter handles one gated completion scope on a dedicated primary and direct standby with an independent SQLite route ledger. The direct-handoff fixture checks a draining transaction, unapplied WAL, and rejection of a cached old route after restart. The separate `completion-failover` VM exercises retained completion and report journals with the former writer offline and explicit endpoint replacement. When the coordinator cannot close the former writer and recover its cutoff, the cooperative route stays pending.

The `postgres-routed-worker-gateway` fixture carries a durable trigger, selected registration, held grant, and consumed launch claim through one direct promotion. It holds off reads while the candidate has received the protected cut but has yet to apply it. A successor records the result and settlement of the original live builder. See the {ref "routed-realization-deployment"}[gateway and worker configuration]. The covered route serves status-only realization with a retained worker-local execution boundary. Additional authority scopes, retained artifact evidence, and a general runtime correspondence remain open in {bpref "database-failover-refinement"}[database failover] and {bpref "postgres-worker-launch-refinement"}[worker launch].

## Fenced topology across authority loss

Serving after an unreachable writer requires an independent fence and a recoverable protected cut. The {bpref "partition-promotion-cut"}[checked promotion cut] combines the two. The private PostgreSQL fixture in {ref "verification"}[Verification] exercises endpoint loss, independent stop and restart exclusion, and refusal while the successor has only received the protected WAL. Each invariant needs a logical authority. A shared quota or conditional decision defines the scope of coordination, and independent scopes can progress in parallel. A worker action can outlive the writer that issued it, so the successor needs exact launch identity and whole-attempt evidence before it releases capacity. If the deployment promises a mutable publication name, install the {bpref "destination-publication-authority"}[destination fence] at the update boundary and establish the {bpref "replicated-controller-refinement"}[replica and mutable-publication correspondence]. Recover outstanding work through durable authorities so replicas can reconcile after missing a {bpref "notification-contract"}[wake-up].

Extend the earlier tests to partition the former writer and keep a cached client, a remote producer, and a realization active. Allow a successor to serve only after the affected authorities supply fence and applied-cut evidence. Retry initial operations and send delayed old-epoch requests. Check that the accepted prefix survives, the closed epoch cannot authorize new writes or replies, and every possibly live execution remains charged. Exercise conditional publication at the destination when the workflow offers it. These are open tests and correspondence obligations for {bpref "replicated-web-jobset-publication"}[replicated web publication] and {bpref "worker-execution-refinement"}[worker effects].

## Backend substitution

Reuse the same scenario through each adapter that claims the required guarantees. Compare the authoritative replies, accepted evidence, and outstanding work under the same fault assumptions. The {bpref "finite-backend-substitution"}[checked finite composition result] explains substitutability for a modeled client. The deployed {bpref "backend-substitution"}[substitution obligation] extends it to actual asynchronous adapter behavior and promised progress.

The {ref "distribution-study"}[distribution study] tracks independent candidates for transfer encoding, telemetry, and local executor supervision. Each candidate needs a conformance check at its own boundary. A transfer must establish destination identity and availability, a profile must retain its measurement provenance, and an executor must account for the exact launch and its physical closure. Credential validation belongs at the principal boundary. Hydra's orchestration and durable grant decisions stay in Lean.

## Safety and progress

Safety preserves protected observations and capacity accounting through the covered failures. It permits a pending handoff or charged work when the required evidence is unavailable. The {bpref "bounded-prepared-grant-progress"}[checked progress law] assumes a ready window long enough for an exact retry and its receipt observation. The general {bpref "scheduler-progress"}[progress obligation] requires availability of the relevant authorities and compatible workers, eventual delivery or fair retry, and overlap between eligibility and capacity for each class promised service. Test progress by restoring those conditions after each injected fault and observing the same outstanding operation advance.
