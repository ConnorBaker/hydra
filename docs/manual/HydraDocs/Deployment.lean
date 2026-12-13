import Hydra.Completion.Postgres.Promotion
import Hydra.Completion.Promotion.PartitionFence
import Hydra.Completion.Promotion.SharedWriter
import Hydra.Completion.PromotionRoute.Postgres
import HydraDocs.Deployment.Web
import HydraDocs.Deployment.Queue
import HydraDocs.Deployment.Workers
import HydraDocs.Deployment.Evaluators
import HydraDocs.Deployment.Placement
import HydraDocs.Deployment.Autoscaling
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Deployment and failover" =>
%%%
tag := "deployment"
%%%

Start with the smallest setup that exercises the work you need. For a local jobset, run the {ref "lean-web-deployment"}[web app]. To submit work from CI, try the {ref "headless-admission-deployment"}[headless example].

:::table +header
* * Task
  * Configuration
  * Check
* * Share a queue between jobsets
  * {ref "named-queue-deployment"}[Register a browser trigger] and {ref "queue-loops-deployment"}[run the scheduler loops].
  * {ref "local-scheduled-checks"}[Queued evaluator comparison]
* * Run services on separate hosts
  * Connect {ref "remote-evaluator-deployment"}[evaluators] and {ref "named-authority-deployment"}[direct workers].
  * {ref "scheduled-cross-host-checks"}[Cross-host builds]
* * Choose where a job runs
  * Configure {ref "placement-inputs-deployment"}[placement and scheduling inputs].
  * {ref "worker-locality-checks"}[Input locality]
* * Deploy with Helm
  * Choose {ref "kubernetes-helm-deployment"}[web gateways or reusable workers].
  * {ref "kubernetes-failure-checks"}[Gateway failover] and {ref "warm-worker-checks"}[worker scaling]
* * Recover from an interruption
  * Check {ref "queue-recovery-deployment"}[evaluation attempts], {ref "warm-worker-inspection"}[worker gates] or {ref "promotion-deployment"}[writer handoff].
  * {ref "prelaunch-checks"}[Lost starts] and {ref "partition-fence-fixture"}[writer isolation]
:::

For an existing deployment, identify {ref "shared-authority-deployment"}[which decisions need shared authority] before adding {ref "replicated-controllers-deployment"}[controller replicas]. The {ref "service-lifecycle"}[Rust and Perl services] have their own restart behavior.

{include 0 HydraDocs.Deployment.Web}

{include 0 HydraDocs.Deployment.Queue}

{include 0 HydraDocs.Deployment.Workers}

{include 0 HydraDocs.Deployment.Evaluators}

{include 0 HydraDocs.Deployment.Placement}

# Kubernetes and Helm
%%%
tag := "helm-overview-deployment"
%%%

Use the web and backend releases together for browser jobsets with managed builders. Use the worker release separately for the {ref "warm-worker-deployment"}[direct worker pool]. The queue and authority services for that pool run outside the chart.

## Example setups with the Hydra Helm chart
%%%
tag := "kubernetes-helm-deployment"
%%%

The chart in `deploy/helm/hydra` supplies three example values files. All roles default to disabled. To inspect the four tested manifests without a cluster, run the following from the repository root.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
examples=$(nix build --no-link --print-out-paths .#hydra-helm-examples)
ls "$examples"
```

The output contains rendered Kubernetes resources. Compare `web.yaml` with `web-concurrent.yaml` to see how the replica counts and routing change. To try your own values, render the corresponding release with Helm.

```
chart=deploy/helm/hydra
helm template hydra-backend "$chart" -n hydra -f "$chart/examples/backend.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml" --set web.concurrent=true
helm template hydra-workers "$chart" -n hydra -f "$chart/examples/workers.yaml"
```

Replace placeholder images, node names, addresses, profiles and authority pins before installing. See `deploy/helm/hydra/README.md` for backend and web installation commands.

## Configure the backend and web releases

* *Fixed backend* (`examples/backend.yaml`) — The evaluator Deployment requests one Pod on a named host with a local journal, Nix store and daemon socket. Run the {bpref "kubernetes-managed-builder-endpoints"}[managed builders] under systemd on their hosts. Each `builders` entry creates a Service and EndpointSlice for a configured IPv4 address. Probe each worker separately because its endpoint declares readiness even when the process is down.
* *Web gateways* (`examples/web.yaml`) — In the `hydra` namespace, install `hydra-backend` first and supply its assigned Service addresses to `hydra-web`. Provide Envoy Gateway, its listener, the CloudNativePG cluster, writer Service and application Secret separately. Each jobset has a hostname, HTTPRoute and Service. The Perl UI and Lean gateway run together. Separate registries sharing an evaluator journal need disjoint invocation ranges. The primary serves alone by default. The test driver starts the replacement and switches Service selectors. Set `web.concurrent=true` to serve both frontends on separate hosts.

Neither web mode autoscales. Adding a frontend leaves worker capacity unchanged. One desired evaluator replica cannot exclude a second producer during an update. The tests retain the original journal disk. A surviving PostgreSQL trigger alone cannot recover lost reports. See {bpref "replicated-jobset-service"}[continued service after host loss] for the open obligations.

## Configure a worker release

* *Reusable workers* (`examples/workers.yaml`) — Each `workers` entry creates a ConfigMap, Deployment and Service for a direct worker using the host Nix daemon. The example starts A with one Pod and B at zero. Follow the {ref "warm-worker-deployment"}[installation walkthrough] to configure the separate named queue, {ref "named-authority-deployment"}[authority listeners] and {bpref "kubernetes-warm-worker-scaling"}[scaler] on one protected SQLite ledger. The walkthrough disables the example’s `trustDirectSuccess` setting on both workers. Enable it only if success proves that all work charged to the attempt has stopped, including descendants.

For external CI, choose a {ref "headless-admission-deployment"}[headless build entry point] before installing workers.

## Verify the deployed behavior

The K3s tests use their own values. See `nixos-tests/kubernetes-hydra.nix` for the {ref "kubernetes-failure-checks"}[browser and failure scenarios] and `nixos-tests/kubernetes-warm-pool.nix` for {ref "warm-worker-checks"}[worker scaling] and {ref "warm-jobset-checks"}[jobset submission with worker Pods].

To check the optional worker features, follow {ref "warm-pressure-checks"}[the pressure experiment] and {ref "warm-transfer-checks"}[the input transfer checks]. For failure assumptions see {ref "replicated-controllers-deployment"}[replicated controllers].

{include 0 HydraDocs.Deployment.Autoscaling}

# What needs shared authority
%%%
tag := "shared-authority-deployment"
%%%

A caller addresses a request generation and expects any committed terminal decision to remain readable after a covered failure. An operation that loses its reply has an uncertain outcome. The caller can retry with the same identity and payload or query by generation. A conflict must leave the committed decision intact. The {bpref "recover-committed-completion"}[completion contract] makes the conditions on durability and visibility explicit.

Coordinate changes that jointly determine an observation promised to callers. Examples include one terminal decision per request generation, a release pointer shared by readers, and a quota promised across workers. Partition by request, jobset, or destination where operations commute in their state effects and preserve allowed replies and shared invariants. Different storage keys can still participate in one quota or release condition.

Two controllers can each see a pending generation and acknowledge different terminal decisions. Neither order of those acknowledgments fits the {bpref "sequential-completion-history"}[completion history]. Reserving the last slot in each of two independent pools satisfies both capacity bounds. If those same jobs compete for one shared slot, both grants together violate {bpref "authority-and-capacity"}[the capacity contract]. The bound's scope determines which grants require coordination, even for jobs with independent completion histories.

An evaluator can work from its own input snapshot and replay accepted reports for its invocation. Sharing realization work for the same derivation is optional where separate attempts yield allowed observations. A reuse decision must account for freshness, trust, and any promised cost or attempt attribution. Immutable artifact replicas and caches may have different contents. Establish usability at the requested destination, and coordinate updates to its current pointer under the release policy.

Under the {bpref "notification-contract"}[notification contract], a missed wake-up can delay a reconciliation. A promised obligation remains recoverable. After a send with an uncertain acknowledgment, a replacement may see an obligation as pending even when the receiver already performed its effect. An idempotent effect or stable identity that the receiver can reconcile lets the successor preserve the desired observation on retry. A workflow that exposes intermediate states must preserve the promised observations at those states, including after a crash.

A deployment can make each controller host replaceable while keeping a logical authority for each shared invariant. Specify what callers can observe during failover, which exposed decisions survive within the covered fault model, and under which recovery and connectivity assumptions outstanding work progresses.

# Persistence and authority promotion
%%%
tag := "promotion-deployment"
%%%

:::group "deployment-refinement"
Deployment and recovery refinements
:::

The completion authority records request generations, terminal decisions, and any receipt and pending-work observations promised by the workflow. A relational transaction, a durable conditional update to a key-value record, or a replicated journal can provide that authority if its operations admit the same histories under the covered fault policy. When the adapter stores a grant and its recoverable dispatch separately, it must preserve the promised observations across failures between updates. A scheduler can derive pending work from the durable state. Changing implementations in a running installation also requires an initial-state interpretation that preserves outstanding work and previously exposed decisions. See {bpref "backend-substitution"}[backend substitution].

:::group "authority-promotion"
Authority promotion
:::

:::theorem "protected-authority-promotion-history" (parent := "authority-promotion") (lean := "Hydra.AuthorityPromotion.State.served_prefix_of_steps, Hydra.AuthorityPromotion.State.old_epoch_fenced, Hydra.AuthorityPromotion.terminal_read_survives, Hydra.AuthorityPromotion.completion_receipt_survives, Hydra.AuthorityPromotion.evaluation_report_survives, Hydra.AuthorityPromotion.evaluation_seal_survives, Hydra.AuthorityPromotion.received_does_not_mean_applied")
In the journal model, a successor may serve authoritative reads only from an applied snapshot extending the protected observations. A former epoch cannot append or serve new authoritative reads once replaced. Repeated promotion preserves covered decisions, grant receipts, reports, and seals. A standby can receive the deciding command while its applied snapshot still reads pending.
:::

See {bpref "protected-decision-recovery"}[decision recovery] for what a protected terminal read establishes about the original invocations and later retries.

A deployment can also interpret a compacted or per-key backend as a covered authoritative snapshot. The {bpref "scoped-completion-substitution"}[scoped completion law] uses exact entries and first receipt observations at the same cut. The deployment still establishes which clients can obtain those observations, physical exclusion of the old authority, and legal histories for writes and cross-key operations.

:::theorem "authority-handoff-history" (parent := "authority-promotion") (uses := "protected-authority-promotion-history") (lean := "Hydra.AuthorityHandoff.State.refines, Hydra.AuthorityHandoff.State.Step.epoch_change_requires_publish, Hydra.AuthorityHandoff.State.cached_route_fenced, Hydra.AuthorityHandoff.State.authorized_reply_survives, Hydra.AuthorityHandoff.State.withdrawal_leaves_cached_route")
Withdrawal stops issuing the old route. A client can retain a route issued earlier, or receive it late, and use it to authorize a reply while admission drains. Closing the epoch protects a final cut and permanently excludes old commits and reply authorization. A reply authorized before closure can arrive later, and every later authoritative snapshot extends its protected prefix. The epoch changes only when publication opens the successor. Forgetting admission gives a legal journal history.
:::

:::theorem "promotion-coordinator-guard" (parent := "authority-promotion") (uses := "protected-authority-promotion-history") (lean := "Hydra.Completion.Promotion.run, Hydra.Completion.Promotion.verify_receipt, Hydra.Completion.Promotion.VerifiedPromotion.denotesCanPromote")
The controller reserves the route while it obtains a fence on the old writer, verifies that the candidate applied the final watermark on the same lineage, and confirms activation. A stable endpoint can designate a new epoch. The proof interprets checked evidence as the model's promotion precondition when watermark comparison implies journal prefix, and the fence covers the observations already exposed. The deployment must establish these premises and exclude stale operations on already-routed connections.
:::

:::definition "promotion-route-authority" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.Store")
Independent clients use one conditional authority per routing scope. Reservation compares the exact predecessor and watermark and withholds the route. Publication changes that view and records the first exact receipt in the same commit. Resolving a writer from an active view still requires admission at that writer. Loss of the route authority supplies no new routing observation.
:::

:::theorem "fenced-route-refinement" (parent := "authority-promotion") (uses := "authority-handoff-history, promotion-coordinator-guard") (lean := "Hydra.Completion.Promotion.Fence.denotesClose, Hydra.Completion.Promotion.VerifiedPromotion.denotesPublish, Hydra.Completion.Promotion.lineage_name_without_prefix")
A verified applied cut for the closing epoch defines the fenced state. An exact checked installation from that state defines publication, preserving the fence's protected prefix and installing the journal observed on the candidate. Equal lineage names and an increasing offset can compare divergent histories if the names fail to bind the journal prefix. The deployment must verify the checkpoint against the applied journal, linearize closure with commits and reply authorization at the resource, and keep candidate admission closed until route publication.
:::

## Protect a shared writer or a partitioned service

:::theorem "shared-writer-promotion-cut" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Promotion.SharedWriter.check, Hydra.Completion.Promotion.SharedWriter.Prepared.permits_all, Hydra.Completion.Promotion.SharedWriter.check_rejects_omission, Hydra.Completion.Promotion.SharedWriter.scope_fence_does_not_cover_shared_writer")
One physical writer switch affects every authority scope on that writer. Check pre-activation evidence against the frozen inventory of affected scopes. Each scope must occur once with its exact request, fence, and applied candidate observation. If these cuts denote closed scopes and applied journal prefixes, every scope has the journal precondition for promotion. An omitted scope can retain a valid old route and have a protected prefix absent from the candidate, even when another scope is ready.
:::

:::theorem "shared-writer-deployment-refinement" (parent := "deployment-refinement") (uses := "shared-writer-promotion-cut") (tags := "open-obligation")
*Open obligation.* A deployment with a shared writer must retain the inventory and bind it to one physical promotion and candidate. It freezes membership through activation, excludes all old commits and newly authorized replies in that inventory, and verifies coverage against the same successor. Independent scopes can publish their routes separately once the shared writer switches. A cross-scope observation needs protection at its own authority scope.
:::

:::theorem "partition-promotion-cut" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Promotion.PartitionFence.Acknowledgements.close_freezes, Hydra.Completion.Promotion.PartitionFence.Acknowledgements.cut_covers_authorized, Hydra.Completion.Promotion.PartitionFence.Sources.fence, Hydra.Completion.Promotion.PartitionFence.missing_exclusion, Hydra.Completion.Promotion.PartitionFence.verified_promotion_covers_authorized")
An acknowledgement authority retained away from the writer protects the position of each authoritative reply before delivery. Closing it freezes an exact cut that covers every earlier authorized reply, including an observation still in flight. The coordinator also requires independent, durable exclusion of the exact old incarnation. Successful activation covers the frozen cut on the applied successor. A missing exclusion leaves promotion unconfirmed.
:::

:::theorem "partition-promotion-provider-refinement" (parent := "deployment-refinement") (uses := "partition-promotion-cut, database-failover-refinement") (tags := "open-obligation")
*Open obligation.* The deployment must implement the durable acknowledgement gate for every authoritative read and write, validate its reported positions against replayable data retained off the old writer, and bind the execution fence to the exact incarnation across restarts. The successor has to prove applied coverage independently of both witnesses. The current direct PostgreSQL adapter requires an applied cooperative close marker from the old writer. A separate partition adapter needs the independent witnesses at its activation boundary.

The {ref "partition-fence-fixture"}[static pair fixture] exercises the partition boundary with a separate acknowledgement register and exclusive process supervisor. A deployment still has to establish the same observations under its own failure model.
:::

:::theorem "database-failover-refinement" (parent := "deployment-refinement") (uses := "persistence-contract, backend-refinement, recover-committed-completion, fenced-route-refinement") (tags := "open-obligation")
*Open obligation.* Fix the failures covered by the persistence contract. Interpret successful reserve, resolve, and authoritative read operations across a change of authority as a legal history of the generation-keyed interface, respecting real-time order. Exclude new authoritative writes by the replaced authority. Preserve each decision already exposed by an authoritative read, including a decision whose resolution reply was lost. A read of success followed by a read of pending for the same generation after failover violates the history. Retrying an interrupted resolution of a reserved generation can commit the still-pending decision, confirm an existing matching decision, or report a conflict.
:::

## PostgreSQL as one implementation

The existing Hydra module accepts a PostgreSQL URL, and its local provisioning applies only to the default local URL. A hosted service can supply that engine once the access and required extensions are configured. The evaluator and queue runner still have their respective ownership requirements. [Hydra database configuration](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L60-L75) [Local database provisioning](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/postgresql.nix)

For example, RDS PostgreSQL Multi-AZ DB instances maintain a synchronous standby in another Availability Zone and change DNS on promotion. The client has to reconnect and use the current writer for authoritative reads. PostgreSQL's synchronous WAL flush and standby replay provide different visibility guarantees. Read-after-commit at a standby needs the requisite replay and a fresh snapshot. [RDS Multi-AZ instances](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZSingleStandby.html) [RDS failover and DNS](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZ.Failover.html) [PostgreSQL commit settings](https://www.postgresql.org/docs/18/runtime-config-wal.html#GUC-SYNCHRONOUS-COMMIT) [PostgreSQL hot standby](https://www.postgresql.org/docs/18/hot-standby.html)

### Direct PostgreSQL handoff

:::definition "postgres-transaction-gate" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Postgres.Gate.transaction, Hydra.Completion.Postgres.Gate.close, Hydra.Completion.Postgres.openRoutedStore")
The routed completion adapter holds a share lock on a writer incarnation for the lifetime of each authoritative transaction. Closing the gate takes the conflicting lock. The close waits for already admitted transactions and commits an exact operation marker before sampling the retained WAL cutoff. Old connections must acquire admission for every transaction and fail once the gate closes. The adapter returns SQL observations only after their transaction commits.
:::

:::definition "postgres-routed-transaction" (parent := "authority-promotion") (uses := "postgres-transaction-gate") (lean := "Hydra.Completion.Postgres.routedTransaction, Hydra.Completion.Postgres.Gate.admissionStatement")
The reusable transaction port resolves a writer for each call and checks that incarnation in the transaction that performs the SQL. Reads take the same admission lock as writes. SQL travels over standard input, including large registry payloads. The scoped service binding supplies the client and connection environment. A pending route or a cached route for a closed incarnation supplies no application result.
:::

:::definition "postgres-route-authority" (parent := "authority-promotion") (uses := "promotion-route-authority") (lean := "Hydra.Completion.PromotionRoute.Postgres.openNamed, Hydra.Completion.PromotionRoute.Postgres.observeNamed")
Separate gateway or coordinator clients can call a shared route authority. This implementation locks the scope for reservation and publication, checks the full operation identity, and returns the first publication receipt after commit. Each route transaction checks the configured system identifier and database and rejects read replicas. The supplied transaction provider must itself preserve acknowledged route history and admit at most one authority writer across its covered failures. Keep that service available independently of the data writer being promoted.
:::

:::theorem "postgres-route-provider-refinement" (parent := "deployment-refinement") (uses := "postgres-route-authority, promotion-route-history, fenced-route-refinement") (tags := "open-obligation")
*Open obligation.* Relate each scope's committed PostgreSQL transactions to the route history, including overlapping clients, missing responses, and any covered loss of the route service's writer. Recover the same pending reservation or first installed receipt after a lost reply. Preserve route withdrawal and predecessor comparison across that service's own failovers. Interpreting the ensuing publication as a valid data-writer change still requires the data writer's independent fence and applied-prefix evidence.
:::

:::definition "postgres-direct-promotion" (parent := "authority-promotion") (uses := "postgres-transaction-gate, promotion-coordinator-guard, promotion-route-authority") (lean := "Hydra.Completion.Postgres.Promotion.backend, Hydra.Completion.Postgres.Promotion.directFork?, Hydra.Completion.Postgres.Promotion.release, Hydra.Completion.Postgres.Gate.cutoffQuery, Hydra.Completion.Postgres.Gate.stageCandidate")
For a primary and its direct physical standby, promotion checks the cluster system identifier, the configured source timeline, and the precise applied close marker. The standby must replay the cutoff record itself before changing roles, so it can recover that cutoff after promotion if the old SQL endpoint becomes unavailable. After promotion the adapter checks the new timeline's direct-parent history, bounds coverage by the parent fork point, and stages the cutoff with the new epoch. The candidate can become a PostgreSQL writer while application admission remains closed. A fresh coordinator can retry after promotion, staging, or route publication. Opening admission requires the retained route receipt.
:::

Run `nix run .#hydra-postgres-promote -- provision ROUTE_DB PLAN_JSON` to initialize the gate and bind the initial route. Then run `nix run .#hydra-postgres-promote -- promote ROUTE_DB PLAN_JSON` and retry with the same plan if the response is lost. The plan supplies `old` and `candidate` libpq connection strings, the numeric `systemId` and `sourceTimeline`, and a `request` with `scope`, `operation`, `expected` and `candidate` writer/epoch records, and a `watermark` whose lineage is `postgres:<systemId>` and offset is the protected WAL position in bytes. Keep credentials in libpq configuration. Use a direct standby pinned to the named source timeline and give the promotion administrator access to the gate, the control and WAL observation functions, the new timeline history, and promotion.

This adapter covers one authority scope on a dedicated PostgreSQL pair. All authoritative reads and writes for that scope must use the gate. The application routes through the active view of its chosen authority. The adapter may open application admission after publishing the route, so an acquired route can be temporarily unavailable. The gate closes a row for one scope, and the physical promotion changes the writer for the cluster, including its other databases. A shared pair needs the {bpref "shared-writer-deployment-refinement"}[shared-writer refinement]. Within one database, a common gate held by all participating transactions could freeze admission and membership together. A row in one database cannot directly lock transactions in a different database.

Recovery from an applied cutoff assumes that the old durable gate stays closed through restart, the candidate retains the applied history, and the route ledger remains available. Automatic reparenting, arbitrary restoration, and competing promoters require additional deployment controls. If neither the old endpoint nor the candidate can establish the exact close and cutoff, the route stays pending. Promotion without an already-established cooperative close requires independent evidence of old-writer exclusion and a protected cutoff retained away from the old writer.

The plain completion store uses the dedicated route adapter. The {bpref "postgres-routed-launch-authority"}[routed launch adapter] combines registration, recovery, capacity, and completion behind one gate when configured in both processes. See the {ref "routed-realization-deployment"}[routed gateway and worker configuration]. Evaluator journals and managed failover have their own deployment obligations. [PostgreSQL timeline history](https://www.postgresql.org/docs/17/continuous-archiving.html#BACKUP-TIMELINES) [PostgreSQL row locks](https://www.postgresql.org/docs/17/explicit-locking.html#LOCKING-ROWS)

# Replicated controllers
%%%
tag := "replicated-controllers-deployment"
%%%

A deployment with two controllers can use a shared backend for conditional assignment and completion. A request generation identifies the request being resolved. An assignment limits which work may propose a decision for that generation, and an operation identity identifies a retry when the workflow promises the original receipt. Controllers can obtain authority through a fenced active/passive arrangement or claim work independently in disjoint scopes.

For cluster examples, see the {ref "kubernetes-helm-deployment"}[Helm chart]. For a controller that can exit between requests, see {ref "short-controller-deployment"}[recoverable dispatch].

## Failure domains in the current deployments

The local bundle colocates orchestration and durable state. Gateways using the shared PostgreSQL registry can recover exact trigger identities and jobset invocations while its authority remains reachable. Their recovery sweep can rebuild its local scan position from registered work. For {bpref "gateway-read-after-retry"}[retry and detail reads] after a writer change, protect the original registration and serve both lookups from applied histories covering it. A latest read can show a newer invocation for that jobset. Frontend readiness alone cannot establish this lower bound.

A routed gateway and detached worker can consult the same {bpref "postgres-route-authority"}[independent PostgreSQL route authority] from separate hosts. Preserving the route service across host loss remains a deployment obligation. A cooperative data-writer handoff needs the old close and its protected cutoff on the successor. The separate partition fixture exercises an independent fence and an independently retained cutoff under its stated premises.

The evaluation endpoint in the packaged app owns a local SQLite journal. Trigger and execution records on shared PostgreSQL can retain a selected producer identity, while observing that producer's accepted prefix still depends on journal availability. The headless admission queue uses local SQLite for its cursor and grant proposals. Its planner RPC computes advice from a supplied snapshot and can run on any eligible replica. The managed worker can recover grants and capacity holds through routed PostgreSQL, while the physical execution and quiescence evidence depend on its launch boundary. Retained gateway publication uses a local evidence ledger and retention root in the current composition.

An HA deployment needs ingress that can reach surviving orchestration replicas and an available conditional authority in each shared scope. Evaluator journals and worker occurrence records also need recovery where running work is promised to survive. gRPC makes those roles callable from other hosts. Replica placement, protected history, and fencing determine which host failures the composed deployment can cover.

### Test discovery after losing a host

Check both routing to a surviving gateway and discovery of its replacement. A proxy can keep forwarding to a known backend while its controller is down. When a replacement pod gets a new address, ingress must learn that address and stop using obsolete endpoints. Keep the endpoint watcher and its route to the proxies available across the same host losses as the database and application.

For the combined gateway and writer outage, the {ref "kubernetes-failure-checks"}[Kubernetes fixture] uses two Envoy Gateway controllers in addition to two traffic proxies. The fixture deliberately elects the controller on the writer’s host. After host loss, require the original peer on `kube4` to take over and renew the same Lease. Only those two nodes are eligible in this test. Provision additional eligible capacity if the deployment must restore controller redundancy after losing a node.

Replace the last warm frontend with a pod at a new IP address. Retry the original trigger through the unchanged ingress. A successful retry before replacement could miss a stale route. Check the same request and assignment across failures so a new successful run cannot stand in for recovery of an accepted one.

## Remote scheduling from short-lived controllers
%%%
tag := "short-controller-deployment"
%%%

A serverless invocation or an on-premises scheduled process can accept requests, reconcile pending work, or handle results. Evaluation and realization can run remotely in independent worker pools or draw from shared resources. Evaluation runs against its accepted input observation. An accepted report can justify realization before that evaluator finishes. Workers supply the process lifetimes and store capabilities required by their work. These examples assume a trusted transport for role, invocation, and assignment identities. See {bpref "early-job-admission"}[early admission] and {ref "candidate-nix-backends"}[candidate worker and store capabilities].

After a controller exits, a successor needs durable evidence for the observations the workflow promised. This can include outstanding jobset requests, attributable report positions and coverage, a committed resume cursor, current assignments and their work descriptors, retry receipts, and terminal decisions already exposed. A wake-up can prompt reconciliation against that evidence. Compare an assignment and record its accepted successor at the authority for its generation. Where evaluation and realization compete for a shared limit, check and install their reservations under the same capacity authority. Independent scopes can advance independently. An obsolete assignment can leave a worker running, so a bound on actual execution must count that work until it ends. See {bpref "scoped-reservation"}[scoped reservation] and {bpref "current-dispatch-keys"}[current dispatch inventory].

The current Lean sweep reads one inventory of already granted generations, rechecks each current dispatch, and bounds concurrent attempts within that invocation. The {bpref "selection-registration-interface"}[registration inventory] can recover accepted realization intents before their first grant. The {bpref "unit-reserved-completion-store"}[unit-slot ledger] can check and record one hold per successful grant across concurrent callers. Two sweeps can still start the same held assignment. A physical concurrency guarantee depends on the worker's authority to launch or adopt one execution for that hold, or on obtaining another charge for a distinct start. Integration with the scheduling policy and eventual service across controller loss remain deployment obligations. See {bpref "bounded-dispatch-reconciliation"}[the bounded reconciliation implementation].

A decision based on an attempt report must check the report's authority at the decision transition. A transition that incurs a dispatch or delivery obligation must leave enough durable evidence to recover that obligation after a covered failure. If a controller records an assignment without enough information to dispatch it and crashes before a separate enqueue, its replacement can leave the request stuck. An outbox committed with the assignment can preserve the obligation. Polling a committed assignment with the requisite work parameters and settlement evidence can recover the same obligation.

:::theorem "recoverable-dispatch-refinement" (parent := "deployment-refinement") (uses := "recoverable-dispatch, replay-unacknowledged-delivery, authority-and-capacity") (tags := "open-obligation")
*Open obligation.* Relate a successful claim to one authoritative transition that incurs a recoverable dispatch obligation. Reconstruct outstanding dispatches from the durable projection after a covered failure, including a crash before the first send. Retrying one obligation preserves its authorized scope and its logical capacity reservation where promised. If an effect can succeed before its acknowledgment is recorded, establish that replay preserves the promised effect observation. Show eventual dispatch under explicit assumptions about authority availability, worker readiness, and fair retry.
:::

### Fence stale publication attempts

Hydra's builder can already send NAR bytes directly to an S3 endpoint. The controller still coordinates publication. On recovery, establish which derivation and output closures are available in each destination, retain their roots for the promised interval, and reconcile log and manifest publication. Staging immutable objects permits repeated transfers while the mutable publication is guarded separately. [Builder upload](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1308-L1370) [Uploader recovery](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs)

A paused controller can send an old publication after a successor has published. Make the observation authoritative at a conditional pointer update over immutable staged artifacts, or have the destination enforce its own fencing token for the resource. Register the higher token before the new assignment takes effect at that destination. Validate the token and apply the mutable update in the same destination operation. A precheck in the controller leaves a window for a delayed request, and a write to the ledger alone leaves an external destination unaware of the successor. [Burrows, The Chubby lock service, section 2.4](https://www.usenix.org/legacy/event/osdi06/tech/full_papers/burrows/burrows_html/index.html)

:::definition "destination-publication-authority" (parent := "deployment-refinement") (lean := "Hydra.Fencing.State, Hydra.Fencing.State.install, Hydra.Fencing.State.publish")
The state of one mutable destination records its authorized epoch and the value visible to readers. An authority install advances the epoch monotonically. A guarded publication updates the observed value only when its epoch equals the installed epoch. The model treats authority installation as a trusted destination operation.
Release order is a separate promise. A delayed publication under the current epoch can still replace a newer release. A policy that promises monotone releases needs the destination to compare the releases when it updates the pointer.
:::

:::theorem "stale-publication-preserves-state" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Fencing.State.stale_after_install")
Once a destination installs an epoch, a publication with an older epoch leaves its entire state unchanged after any finite sequence of authority installs and guarded publications.
:::

:::theorem "precheck-does-not-fence" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Fencing.precheck_does_not_fence")
An earlier check can authorize an old assignment. After a successor installs its epoch and publishes a different value, the old assignment's delayed unconditional write can change the observed value. Applying that write through the destination's guard preserves the current state.
:::

:::theorem "mutable-publication-refinement" (parent := "deployment-refinement") (uses := "destination-publication-authority, precheck-does-not-fence, publication-acknowledgment-refinement") (tags := "open-obligation")
*Open obligation.* Relate a mutable name update to the authoritative observation at its commit point. The update must preserve the destination's epoch and release-order policy. If a required artifact becomes unusable between validation and the name update, the acknowledgment must still justify the specific publication observation it promises.
:::

### Check the combined recovery argument

:::theorem "replicated-controller-refinement" (parent := "deployment-refinement") (uses := "guarded-outcome-refinement, recoverable-dispatch-refinement, completion-session-refinement, mutable-publication-refinement") (tags := "open-obligation")
*Open obligation.* Interpret the observations made through replicas as legal request histories and destination observations at their declared scopes. After a replacement assignment takes effect, a delayed report from the old assignment leaves terminal decisions unchanged. Once a successor's fence is installed at an external destination, delayed publication under the old fence leaves the current published value unchanged. Check any additional shared invariant across those scopes. Progress requires an available authority and destination, reconnection, and fair retry or polling. A deployment that survives replacement of the persistence authority additionally needs the {bpref "database-failover-refinement"}[authority promotion refinement].
:::

:::proof "replicated-controller-refinement" (uses := "stale-publication-preserves-state, guarded-completion-preserves-decisions")
Relate effective destination transitions and guarded decisions to their respective models. Show that the deployed transactions and external destination checks preserve the needed relations through retries and replacement. Apply the proved preservation laws only after establishing these correspondences.
:::

The completion VM fixture kills a controller after its terminal decision commits and before it replies, then recovers through a fresh process using PostgreSQL or SQLite. It also runs the {bpref "postgres-guarded-completion"}[guarded PostgreSQL adapter] on two controller guests. Two claims contend for the same row and produce one grant. Two further cases run the old worker's resolution and a replacement assignment in each lock order. Resolution first fixes the terminal decision. Replacement first makes the old report stale.

The native gRPC restart scenario interrupts a committed grant's reply and recovers the original receipt and current dispatch from a fresh server process using the same PostgreSQL writer. This exercises the {bpref "postgres-recoverable-grants"}[recoverable grant adapter] with real protobuf requests. The {bpref "completion-session-refinement"}[session refinement] and database promotion proof remain open.

The PostgreSQL fixtures use the {bpref "sqlite-promotion-route"}[SQLite route authority]. One fences a restricted application role and verifies refusal after old-writer restart. The {bpref "postgres-direct-promotion"}[direct-handoff fixture] exercises the transaction gate, a former writer's in-flight commit, a standby that has received but not applied the cutoff, the closed candidate before route release, and cached-route rejection after restart. A coordinator that cannot reach the old writer leaves the route pending while PostgreSQL remains available on the old host. Cross-deployment correspondence and conditional effects at mutable destinations remain open.

# Hosted and on-premises examples

An initial replicated deployment can use interchangeable gateways behind health-checked ingress, an existing highly available authority, and independent evaluator and realization services. Periodic reconciliation against that authority can recover outstanding work directly. The following service choices implement individual parts of this deployment.

* *Ingress and service replication.* AWS Application Load Balancer can route HTTP and gRPC with distinct target groups. An ECS service can maintain replicas across availability zones. A Kubernetes deployment can use Gateway API with Envoy Gateway for HTTP and gRPC, and bare-metal ingress needs a redundant address or load balancer. Preserve worker authority and route outstanding commands to their owner. A listener sharing the ledger can still have a stale observation. [AWS ALB target groups](https://docs.aws.amazon.com/elasticloadbalancing/latest/application/load-balancer-target-groups.html) [ECS services](https://docs.aws.amazon.com/AmazonECS/latest/developerguide/ecs_service-options.html) [Envoy Gateway gRPC](https://gateway.envoyproxy.io/docs/tasks/traffic/grpc-routing/)
* *History and failover.* RDS PostgreSQL Multi-AZ, Patroni, and CloudNativePG can manage writer promotion outside Hydra. Connect to the provider's writer endpoint and recover exact receipts after connection loss. Select replication and fencing that preserve the required history, including effects already exposed to readers. An asynchronous standby may omit acknowledged history. Provider failover still needs the lost-reply and stale-writer {bpref "database-failover-refinement"}[correspondence tests]. DynamoDB conditional transactions are a candidate for a distinct authority adapter. [RDS Multi-AZ failover](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/multi-az-db-clusters-concepts-failover.html) [Patroni replication modes](https://patroni.readthedocs.io/en/latest/replication_modes.html) [CloudNativePG failover](https://cloudnative-pg.io/docs/current/failover/) [DynamoDB transactions](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/transaction-apis.html)
* *Wake-ups.* Standard SQS, NATS JetStream, and RabbitMQ quorum queues can prompt reconciliation. A message identifies what to re-read. Durable state or an outbox committed with the decision supplies the recoverable inventory. Duplicate delivery, an expired visibility lease, and lost acknowledgment each permit another reconciliation. Capacity release still requires settlement of the exact execution. A Lambda consumer can run a short idempotent reconciliation through the same roles. [SQS event delivery](https://docs.aws.amazon.com/lambda/latest/dg/with-sqs.html) [JetStream consumers](https://docs.nats.io/nats-concepts/jetstream/consumers) [RabbitMQ quorum queues](https://www.rabbitmq.com/docs/quorum-queues)
* *Workflow supervision.* Step Functions Standard can wait for an external job or an identified callback. Self-hosted Temporal can persist timers, workflow history, and activity retries. Either can supervise selected operations such as initiating an evaluation or retrying publication. Their adapters retain and resend the original Hydra operation identity. A workflow timeout can end the workflow's wait while a Nix process remains active. [Step Functions integration patterns](https://docs.aws.amazon.com/step-functions/latest/dg/connect-to-resource.html) [Self-hosted Temporal](https://docs.temporal.io/self-hosted-guide) [Temporal activity idempotency](https://docs.temporal.io/activity-definition#idempotency)
* *Compute and artifacts.* EC2 or an on-premises worker pool can supply the Nix daemon, store, and process boundary. AWS Batch and Kubernetes Jobs can supply worker lifecycle management when an adapter establishes the required launch and retirement evidence. S3 or an on-premises Nix binary cache can hold derivation and output closures, subject to the destination's acceptance and retention contract. The {ref "verification"}[stock Nix distribution fixture] exercises signed HTTP staging on separate hosts. [AWS Batch compute environments](https://docs.aws.amazon.com/batch/latest/userguide/create-compute-environment.html) [Kubernetes Jobs](https://kubernetes.io/docs/concepts/workloads/controllers/job/)

For Rust integration code, Tonic implements gRPC clients and servers, `kube` provides a Kubernetes client and controller runtime, and `async-nats` exposes JetStream. Temporal's Rust SDK supplies workflow and activity workers. These libraries connect to services that own their distributed state. Hydra's Lean roles continue to interpret reports, validate placements, and reconcile exact grants and results. [Tonic](https://github.com/grpc/grpc-rust) [kube](https://kube.rs/) [async-nats](https://docs.rs/async-nats/latest/async_nats/jetstream/) [Temporal Rust SDK](https://docs.temporal.io/develop/rust)
