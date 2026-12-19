import HydraAuthority.Fencing.Publication
import HydraAuthorityLaws.Fencing
import HydraEvaluationLaws.Execution.AuthorityPromotion
import HydraSystemLaws.Store.MutablePublication
import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Window
import HydraSystemLaws.Queue.NamedRealizationConsumer.Dispatch
import HydraSystemLaws.Queue.NamedRealizationConsumer.Dispatch.Progress
import HydraQueuePostgres.NamedRealizationConsumer.Execution
import HydraCompletionPostgres.Store
import HydraCompletionPostgres.Promotion
import HydraSystemLaws.Execution.DatabaseFailover
import HydraSystemLaws.Execution.DatabaseFailover.Restart
import HydraAuthorityLaws.Execution.JobPublication.Fencing
import HydraSystemLaws.Execution.Promotion.PartitionFence
import HydraSystemLaws.Execution.Promotion.SharedWriter
import HydraSystemLaws.Execution.Promotion.SharedWriter.Supervisor
import HydraSystemLaws.Execution.Promotion.SharedWriter.Replay
import HydraCompletionPostgres.PromotionRoute
import HydraCompletionLaws.PromotionRoute
import HydraCompletionLaws.TerminalHandoff
import HydraCompletionSql.RouteObservation
import HydraDocs.Deployment.Web
import HydraDocs.Deployment.Queue
import HydraDocs.Deployment.Workers
import HydraDocs.Deployment.Evaluators
import HydraDocs.Deployment.Placement
import HydraDocs.Deployment.Autoscaling
import VersoBlueprint
import VersoManual
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraQueuePostgresLaws.NamedRealizationConsumer.Execution
import HydraCompletionPostgresLaws.Promotion
import HydraCompletionPostgresLaws.PromotionRoute
import HydraCompletionPostgresLaws.Store
import HydraCompletionSqlLaws.RouteObservation

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Deployment and failover" =>
%%%
tag := "deployment"
%%%

Entry points include the {ref "lean-web-deployment"}[web app] and {ref "headless-admission-deployment"}[headless and browser queues].

:::table +header
* * Task
  * Configuration
  * Check
* * Share capacity
  * {ref "named-queue-deployment"}[Browser registration] and {ref "queue-loops-deployment"}[scheduler loops]
  * {ref "local-scheduled-checks"}[Local scheduled jobset]
* * Separate hosts
  * {ref "remote-evaluator-deployment"}[Evaluators] and {ref "named-authority-deployment"}[direct workers]
  * {ref "scheduled-cross-host-checks"}[Remote evaluation]
* * Placement
  * {ref "placement-inputs-deployment"}[Scheduling inputs]
  * {ref "worker-locality-checks"}[Input locality]
* * Kubernetes
  * {ref "kubernetes-helm-deployment"}[Helm releases]
  * {ref "kubernetes-failure-checks"}[Gateway failover] and {ref "warm-worker-checks"}[scaling]
* * Recovery
  * {ref "queue-recovery-deployment"}[Attempts], {ref "warm-worker-inspection"}[worker gates], {ref "promotion-deployment"}[writer handoff]
  * {ref "prelaunch-checks"}[Lost starts] and {ref "partition-fence-fixture"}[writer isolation]
:::

Identify {ref "shared-authority-deployment"}[shared decisions] before adding {ref "replicated-controllers-deployment"}[replicas]. See {ref "service-lifecycle"}[Rust and Perl restart rules] separately.

{include 0 HydraDocs.Deployment.Web}

{include 0 HydraDocs.Deployment.Queue}

{include 0 HydraDocs.Deployment.Workers}

{include 0 HydraDocs.Deployment.Evaluators}

{include 0 HydraDocs.Deployment.Placement}

# Kubernetes and Helm
%%%
tag := "helm-overview-deployment"
%%%

Install backend then web for browser jobsets. The {ref "warm-worker-deployment"}[direct worker pool] uses a separate release with external queue, authority and scaler.

## Example setups with the Hydra Helm chart
%%%
tag := "kubernetes-helm-deployment"
%%%

`deploy/helm/hydra` disables all roles by default. Enable each required role once per namespace. Render the test manifests from the checkout root without a cluster.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
examples=$(nix build --no-link --print-out-paths .#hydra-helm-examples)
ls "$examples"
```

`web.yaml` and `web-concurrent.yaml` are alternatives. Render individual profiles with Helm.

```
chart=deploy/helm/hydra
helm template hydra-backend "$chart" -n hydra -f "$chart/examples/backend.yaml"
helm template hydra-shared "$chart" -n hydra -f "$chart/examples/evaluator-postgres.yaml"
helm template hydra-managed "$chart" -n hydra -f "$chart/examples/evaluator-managed.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml" --set web.concurrent=true
helm template hydra-workers "$chart" -n hydra -f "$chart/examples/workers.yaml"
```

The release instructions below use `examples/` relative to `deploy/helm/hydra`. Replace placeholder images, nodes, addresses, profiles and authority pins. Preload images for `imagePullPolicy: Never`. Installation commands are in `deploy/helm/hydra/README.md`.

## Configure the backend and web releases

:::table +header
* * Order
  * Prerequisite or rollout check
* * 1. Infrastructure
  * Provision namespace `hydra`, Gateway API, Envoy Gateway and listener, CloudNativePG writer Service and one database per jobset lane. Supply `web.databaseSecret` keys `username` and `password`. Give workers private libpq configuration.
* * 2. Hosts
  * Root evaluator binaries, configuration and inputs in the host store. Its mount hides the image store. Prepare journal directory and `tmp`. Provide the host daemon socket.
* * 3. Builders
  * Stage each derivation closure. Match profile and output. Use systemd, durable launches and one slot in the lane’s PostgreSQL pool. Initialize a fresh execution directory once with `--init-managed-nix`. Preserve it on restart.
* * 4. `hydra-backend`
  * Customize `examples/backend.yaml`. Match `evaluator.state` and pin one evaluator Pod to its host. Each {bpref "kubernetes-managed-builder-endpoints"}[builder] gets a Service and IPv4 EndpointSlice. Probe workers directly even when endpoints declare readiness.
* * 5. `hydra-web`
  * In `examples/web.yaml` match assigned ClusterIPs, ports, authorities, arguments and profiles. For a {ref "split-system-map"}[separate evaluator], set the lane’s complete `evaluatorRoute` and keep retries on the same journal. Each jobset has a hostname, Service and HTTPRoute. Each frontend pairs Perl with the Lean gateway.
* * 6. Admission
  * After schema creation allocate disjoint invocation ranges to registries sharing a journal. Never reset on restart. Listener `invocationRanges` cannot set these PostgreSQL sequences. Require a programmed Gateway, `Accepted` and `ResolvedRefs` on routes, then point hostnames at the Gateway before opening submissions.
:::

Only the primary starts by default. The failover test scales replicas and changes Service selectors explicitly. For `web.concurrent=true` verify both frontend rollouts on separate hosts. Use synthetic data with the test’s logging proxies. Neither mode autoscales or adds builder capacity.

Keep one writer per SQLite evaluator journal. The backend example requests one evaluator replica with `Recreate` to avoid overlap during managed rollouts. Allow for downtime and fence stale writers independently. To scale evaluation, provision separate authorities and journals. Tests preserve the original journal disk. PostgreSQL trigger recovery alone cannot restore reports after {bpref "replicated-jobset-service"}[host loss].

For a fresh release, `examples/evaluator-postgres.yaml` runs two evaluator Pods on separate hosts behind one Service. Supply a Secret with `evaluator.json` and `pg_service.conf` for the same {ref "journal-provisioning"}[provisioned journal]. The chart uses `--serve-postgres` and Pod-local temporary storage. Prepare the same host store closures and daemon access on every eligible node. This profile covers direct evaluation. The offline render check cannot establish cluster failover or recovery of a lost producer.

For managed evaluation on two systemd hosts, use `examples/evaluator-managed.yaml` for the shared Service and EndpointSlice. Both listeners use one protected PostgreSQL journal. Each host keeps its own capture directory for its transient process supervision. Verify each listener against the journal before enabling its address. The operator updates readiness in this profile. Replacing a lost producer requires a separate recovery or successor decision.

## Configure a worker release

`examples/workers.yaml` creates one ConfigMap, Recreate Deployment and Service per direct worker using the host daemon. A starts at one Pod and B at zero. Keep admission paused during {ref "warm-worker-deployment"}[setup]. Run queue, {ref "named-authority-deployment"}[authority listeners] and {bpref "kubernetes-warm-worker-scaling"}[scaler] against one protected SQLite ledger.

Set `namedAuthority.warmPool` on each worker and `warmPool` on each authority listener. The chart requires explicit `workers[].config.namedAuthority.trustDirectSuccess`. The walkthrough overrides the example with `false`. Enable only if success covers all charged descendants and delegated builds. Select a {ref "headless-admission-deployment"}[CI entry point] separately.

### Run two Helm gateways with one fixed managed host

The [fixed-host profile](https://github.com/ConnorBaker/hydra/blob/c9629be5cc90dcd63428a6fb7b5d8ced2215758b/examples/managed-warm-helm/README.md) in the repository’s `examples/managed-warm-helm` directory uses `backend.yaml` for the external builder Service and `gateways.yaml` for two gateway Pods behind one Service. Provision managed Iets separately. One Linux host runs the systemd worker. The operator sets its desired state to `running` or `stopped`. This profile does not scale worker Pods.

Fence other writers and give `hydra-managed-warm-setup-postgres` three distinct fresh databases on one CloudNativePG writer for trigger registration, evaluator grants and managed work. The transactions commit separately. After uncertain or partial setup, keep all three histories offline for inspection. On success, protect the returned pins and use [render.jq](https://github.com/ConnorBaker/hydra/blob/c9629be5cc90dcd63428a6fb7b5d8ced2215758b/examples/managed-warm-helm/render.jq) with the original setup and site settings to produce the gateway, reconciler, scheduler, host controller and worker configurations.

Preserve the execution directory, actuator journal and lock across controller replacement. On withdrawal, the {bpref "managed-warm-host-turn"}[host controller] suspends new grants and continues visiting charged work. Only an idle turn may withdraw the route and stop the worker.

At `c9629be5c`, `check.sh` passed on PostgreSQL 17 and 18 with the interpreted installer. It checks refusal of database aliases and reuse after partial setup, and rejection of crossed pins by the renderer. The packaged installer and the [lifecycle extension](https://github.com/ConnorBaker/hydra/blob/c9629be5cc90dcd63428a6fb7b5d8ced2215758b/nixos-tests/kubernetes-managed-warm-lifecycle.py) to the {ref "check-helm-managed-gateways"}[six-guest gateway test] await verification.

For portable placement, replace `managedWarmGateway.hostnames` in `gateways.yaml` with `managedWarmGateway.replicas` set to at least two. Set `managedWarmGateway.imagePullPolicy` for your registry. The chart requires a distinct host for each replica. Set `managedWarmGateway.spreadZones` to prefer separate zones. Each gateway reads the same protected histories behind one Service. A Pod waits if every eligible host already has a replica. The chart checks exercise the rendered placement and rollout policy. A cluster failover run is separate.

## Verify the deployed behavior

K3s checks use separate values. `nixos-tests/kubernetes-hydra.nix` covers {ref "kubernetes-failure-checks"}[browser failover]. `nixos-tests/kubernetes-warm-pool.nix` covers {ref "warm-worker-checks"}[scaling], {ref "warm-jobset-checks"}[jobsets], {ref "warm-pressure-checks"}[pressure] and {ref "warm-transfer-checks"}[transfers]. See {ref "replicated-controllers-deployment"}[failure assumptions].

{include 0 HydraDocs.Deployment.Autoscaling}

# What needs shared authority
%%%
tag := "shared-authority-deployment"
%%%

Coordinate operations that jointly determine a promised observation. Partition by request, jobset or destination only where effects commute and preserve allowed replies and shared invariants.

:::table +header
* * Scope
  * Coordination rule
* * Request generation
  * Preserve {bpref "recover-committed-completion"}[committed decisions] through covered failures. After reply loss query the generation or retry identical operation and payload. Conflict preserves the decision. Two controllers seeing pending cannot acknowledge conflicting {bpref "sequential-completion-history"}[decisions].
* * Capacity
  * Separate pools can each grant their last slot. If both grants consume one {bpref "authority-and-capacity"}[shared slot], they violate its limit even for independent requests.
* * Evaluation and execution
  * Replay reports per invocation against its input snapshot. Independent attempts may realize the same derivation. Reuse must satisfy freshness, trust, cost and attempt attribution.
* * Destination
  * Immutable replicas may differ. Establish usability at the requested destination. Coordinate changes to the shared release pointer.
* * {bpref "notification-contract"}[Notification]
  * Missed wakes may delay work. Keep obligations recoverable. After lost acknowledgement, retry needs an idempotent effect or stable identity the receiver can reconcile.
:::

Specify visible intermediate states and decisions that survive crashes. State recovery and connectivity assumptions for progress in each scope.

# Persistence and authority promotion
%%%
tag := "promotion-deployment"
%%%

:::group "deployment-refinement"
Deployment and recovery refinements
:::

Preserve generations, decisions, promised receipts and pending work across failures, including between grant and dispatch writes. Transactions, conditional key-value updates and replicated journals qualify if they admit the same histories. Derive pending work from durable state. Live {bpref "backend-substitution"}[replacement] requires an initial state preserving outstanding work and exposed decisions.

:::group "authority-promotion"
Authority promotion
:::

:::theorem "protected-authority-promotion-history" (parent := "authority-promotion") (lean := "Hydra.AuthorityPromotion.State.served_prefix_of_steps, Hydra.AuthorityPromotion.State.old_epoch_fenced, Hydra.AuthorityPromotion.terminal_read_survives, Hydra.AuthorityPromotion.completion_receipt_survives, Hydra.AuthorityPromotion.evaluation_report_survives, Hydra.AuthorityPromotion.evaluation_seal_survives, Hydra.AuthorityPromotion.received_does_not_mean_applied")
A successor’s authoritative reads require an applied snapshot extending protected observations. Replacement excludes old-epoch appends and new authoritative reads. Repeated promotion preserves covered decisions, receipts, reports and seals. Receipt of a command alone can leave a standby reading pending.
:::

{bpref "protected-decision-recovery"}[Decision recovery] relates terminal reads to invocations and retries. A compacted or per-key backend can use {bpref "scoped-completion-substitution"}[exact entries and first receipts] at one cut. Establish client access, old-writer exclusion and legal write and cross-key histories separately.

:::theorem "authority-handoff-history" (parent := "authority-promotion") (uses := "protected-authority-promotion-history") (lean := "Hydra.AuthorityHandoff.State.refines, Hydra.AuthorityHandoff.State.Step.epoch_change_requires_publish, Hydra.AuthorityHandoff.State.cached_route_fenced, Hydra.AuthorityHandoff.State.authorized_reply_survives, Hydra.AuthorityHandoff.State.steps_of_prefix, Hydra.AuthorityHandoff.State.withdrawal_leaves_cached_route")
Withdrawal stops new route issuance. Cached or delayed routes can still authorize replies while admission drains. Closure protects the final cut and permanently excludes old commits and new reply authorization. Preauthorized replies can arrive later. Every later authoritative snapshot extends their protected prefix. Only successor publication changes epoch. Erasing admission yields a legal journal history. If each entry projects to zero or more legal steps, the interval between any two ordered prefixes of the snapshot does too.
:::

:::theorem "promotion-coordinator-guard" (parent := "authority-promotion") (uses := "protected-authority-promotion-history") (lean := "Hydra.Completion.Promotion.run, Hydra.Completion.Promotion.verify_receipt, Hydra.Completion.Promotion.VerifiedPromotion.denotesCanPromote")
Reserve the route, fence the old writer, verify application of the final watermark on the same lineage and confirm activation. An endpoint can persist across epochs. Checked evidence suffices if watermark comparison implies journal prefix and the fence covers exposed observations. Establish both premises and fence existing connections.
:::

:::definition "promotion-route-authority" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.Store")
One conditional authority per scope compares predecessor and watermark, then withholds the reserved route. Publication changes the view and records the first exact receipt atomically. An active route still requires writer admission. Unavailable authority yields no new routing observation.
:::

:::theorem "fenced-route-refinement" (parent := "authority-promotion") (uses := "authority-handoff-history, promotion-coordinator-guard") (lean := "Hydra.Completion.Promotion.Fence.denotesClose, Hydra.Completion.Promotion.VerifiedPromotion.denotesPublish, Hydra.Completion.Promotion.lineage_name_without_prefix")
The closing epoch’s verified applied cut defines the fence. Checked installation preserves its protected prefix and installs the observed candidate journal. Equal lineage names and increasing offsets can hide divergence. Verify the applied prefix, serialize closure with commits and reply authorization, and withhold candidate admission until publication.
:::

## Protect a shared writer or a partitioned service

:::theorem "shared-writer-promotion-cut" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Promotion.SharedWriter.check, Hydra.Completion.Promotion.SharedWriter.Prepared.permits_all, Hydra.Completion.Promotion.SharedWriter.check_rejects_omission, Hydra.Completion.Promotion.SharedWriter.scope_fence_does_not_cover_shared_writer")
Freeze the writer’s scope inventory. Require exactly one matching request, fence and applied candidate observation per scope. If each cut denotes a closed scope and applied prefix, each satisfies the promotion precondition. An omitted scope can retain a valid route with a protected prefix missing on the candidate.
:::

:::theorem "shared-writer-activation" (parent := "authority-promotion") (uses := "shared-writer-promotion-cut") (lean := "Hydra.Completion.Promotion.SharedWriter.Plan.frozen, Hydra.Completion.Promotion.SharedWriter.changed_plan, Hydra.Completion.Promotion.SharedWriter.activate_checked, Hydra.Completion.Promotion.SharedWriter.authorized, Hydra.Completion.Promotion.SharedWriter.activation_covers, Hydra.Completion.Promotion.SharedWriter.protected_read")
Retain a transfer identity, distinct source and target, and the complete route requests. Every prefix of mediated updates preserves this plan up to reordering. A changed plan cannot invoke promotion, even when its evidence omits the same scope. A successful check invokes the retained switch once per call. Each route has a matching standby observation for that pair and can promote its own covered journal.

For each route, assume its fence denotes closure at the expected epoch and protected cut. Interpret applied positions as prefixes on the verified lineage. From closure onward, the old epoch cannot commit or authorize new replies. With writer confirmation for that preparation, the route can publish independently and serve the applied snapshot. Every later authorized snapshot extends the protected read, even if delivery was delayed.
:::

:::proof "shared-writer-activation"
Induct over proposed changes. Compare the observed plan with the retained one and match each request to its unique preparation. Use the closed cut and applied prefix for that preparation. Follow the route from read authorization through closure, then use its verified activation to construct publication. Exclusion and prefix preservation hold on every continuation from closure.
:::

:::theorem "shared-writer-command-claim" (parent := "authority-promotion") (uses := "destination-publication-authority") (lean := "Hydra.Completion.Promotion.SharedWriter.Claim.takeover, Hydra.Completion.Promotion.SharedWriter.Claim.consumed")
Use one supervisor cell for the exact protected preparation. Each successful takeover gives its new generation permission to consume the claim and permanently fences every earlier generation. Once consumed, the cell admits neither another takeover nor a second consumption. A sender must commit consumption for its own generation before sending one command.
:::

:::proof "shared-writer-command-claim"
Takeover installs a greater generation. Consumption publishes a permanent flag under the current positive generation. Both transitions preserve or advance the generation. Induct over later steps to exclude every transition after consumption.
:::

:::theorem "shared-writer-confirmation" (parent := "authority-promotion") (uses := "shared-writer-activation") (lean := "Hydra.Completion.Promotion.SharedWriter.confirm_iff")
When the supervisor loses the result of promotion, recover each pending route from its retained standby preparation. Confirmation returns a verified promotion exactly when the reservation matches, the observed incarnation matches the nonempty pin, and the verified promotion contains that preparation and the supplied writer observation. Its applied position therefore covers the retained replay position and final fence. This check needs no second promotion.
:::

:::proof "shared-writer-confirmation"
Check request, standby role and incarnation. Revalidate the receipt assembled from the retained fence and replay evidence and the new observation. Successful verification preserves each field, and revalidating a verified receipt returns the same promotion.
:::

:::theorem "shared-writer-supervisor" (parent := "authority-promotion") (uses := "shared-writer-command-claim, shared-writer-confirmation, partition-promotion-cut, promotion-route-authority") (lean := "Hydra.Completion.Promotion.SharedWriter.RouteCut, Hydra.Completion.Promotion.SharedWriter.RouteCut.Holds, Hydra.Completion.Promotion.SharedWriter.Binding, Hydra.Completion.Promotion.SharedWriter.Ticket, Hydra.Completion.Promotion.SharedWriter.Switch, Hydra.Completion.Promotion.SharedWriter.Switch.ticket, Hydra.Completion.Promotion.SharedWriter.Consumed, Hydra.Completion.Promotion.SharedWriter.Switch.consume, Hydra.Completion.Promotion.SharedWriter.Switch.stale, Hydra.Completion.Promotion.SharedWriter.Switch.dispatch, Hydra.Completion.Promotion.SharedWriter.Switch.no_dispatch, Hydra.Completion.Promotion.SharedWriter.Consumed.frozen, Hydra.Completion.Promotion.SharedWriter.Consumed.covers, Hydra.Completion.Promotion.SharedWriter.Consumed.recover, Hydra.Completion.Promotion.SharedWriter.Consumed.recovered, Hydra.Completion.Promotion.SharedWriter.Consumed.install, Hydra.Completion.Promotion.SharedWriter.Consumed.publish")
The supervisor checks the claimant’s generation, physical pins, plan and retained standby evidence. Each route must already have its exact pending reservation, closed reply gate and matching exclusion. A copied fence that differs from the route’s own cutoff fails even when replay covers both. Refusal reaches neither the commit callback nor the sender. Dispatch requires a successful commit reply and rechecks both pins and membership.

After consumption every sequence of mediated edits preserves the plan up to reordering. No later claim transition can enable another dispatch. Recovery matches the same switch and selects the original standby evidence for the confirmed route. Given its still pending, unpublished predecessor, installation advances that route with its own cutoff and recovers the exact receipt on retry.

Assume each gate cutoff denotes the fenced journal at the expected epoch and applied positions preserve prefixes on the verified lineage. Every route then satisfies its promotion precondition. From closure onward the old epoch cannot authorize replies or commit. Every later authorized snapshot extends each protected read.
:::

:::proof "shared-writer-supervisor"
Compare every retained fence with the cut from its own closed gate. Apply the activation law to these cuts. Project later membership edits and claim transitions onto their respective histories. Recover the exact preparation by request and use the pending route and protected read laws for that confirmation.
:::

In `PromotionRoute.lean` the inventory comparison accepts a projected pair. The supervisor refuses it when only the first SQLite store has a reservation and again when the second store has a reservation but its simulated gate protects position 140 instead of 120. With both cuts correct, publishing the first leaves the second pending. Reopening both stores recovers separate receipts and positions. The fixture supplies process pins, exclusion and replay. `PromotionPartitionFence.lean` also substitutes a pin after consumption and loses a commit reply in separate runs. Neither invokes the sender.

:::theorem "shared-writer-replay" (parent := "authority-promotion") (uses := "shared-writer-supervisor") (lean := "Hydra.Completion.Promotion.SharedWriter.Batch, Hydra.Completion.Promotion.SharedWriter.through, Hydra.Completion.Promotion.SharedWriter.project, Hydra.Completion.Promotion.SharedWriter.project_eq, Hydra.Completion.Promotion.SharedWriter.project_prefix, Hydra.Completion.Promotion.SharedWriter.Stream, Hydra.Completion.Promotion.SharedWriter.Replay, Hydra.Completion.Promotion.SharedWriter.Replay.Closed, Hydra.Completion.Promotion.SharedWriter.Replay.covers, Hydra.Completion.Promotion.SharedWriter.Replay.publish, Hydra.Completion.Promotion.SharedWriter.short_fork, Hydra.Completion.Promotion.SharedWriter.reordered")
For a consumed switch, interpret one complete stream of committed transactions per pinned incarnation. Each transaction gives its ordered journal effects by scope and the position at which the whole transaction becomes visible. Commit positions strictly increase. The source and candidate agree on all transactions through a common position covering every frozen gate on the same lineage. Their later histories may differ.

Each route is fenced at its expected epoch. Its protected log equals its projection of the source at its own gate cutoff. Interpret the retained standby observations and any later writer confirmation on the same candidate stream within its applied extent.

Every retained route then meets the journal precondition for promotion at its standby observation. After exact confirmation, a route can publish its candidate projection. If a protected read extends to that same closed state by legal handoff steps, the candidate’s applied journal and all later authorized snapshots preserve the read. The closed epoch stays excluded.
:::

:::proof "shared-writer-replay"
Filtering the common prefix again at a gate cutoff selects exactly the complete transactions through that cutoff, including when it falls between commit positions. On an ordered stream, raising a cutoff can only append transactions. Projecting each transaction’s effects in order preserves this prefix. Apply the supervisor laws first to all prepared routes and then to a confirmation with the same candidate pin.

A sibling can agree through byte 16, reproduce the first route and flush through byte 64 while missing the second route’s protected commit at byte 32. Even on one stream, listing 64 before 32 would prepend an effect to a journal as the cutoff rises.
:::

:::theorem "shared-writer-deployment-refinement" (parent := "deployment-refinement") (uses := "shared-writer-supervisor, shared-writer-replay") (tags := "open-obligation")
*Open obligation.* Bind the retained inventory to one physical promotion and candidate. Freeze membership through activation, exclude old commits and new reply authorizations throughout, and verify coverage against that successor. Independent routes can publish separately after the switch. Protect cross-scope observations at their own scope.

Supply authenticated per-route observations to the {bpref "shared-writer-supervisor"}[supervisor guard]. Commit the comparison and consumption together under the membership lock. The supervisor must bind names to the exact physical incarnations, mediate all membership edits through activation, serialize retries and deduplicate the physical effect across crashes. Retain the preparation and command cell across restarts without rollback. Every sender must consume its own generation through the same supervisor. A lost sender can leave the cell consumed before sending. Standby status alone cannot establish that no delayed sender or command remains. Authenticate the pinned process and its applied history through confirmation. Two promoted siblings can share a cluster identifier and direct parent timeline. If the supervisor loses the command outcome and cannot verify the writer, keep the route pending. Verify that each route uses confirmation from that same switch. With an extensible gate, the manager can admit a new scope on a live writer after closing the first scope. The gate manager must also participate in the membership freeze.

The {ref "partition-fence-fixture"}[two-database fixture] has one aggregate completion reservation. Before consuming the command claim it reads the retained database names and candidate incarnation under the supervisor lock, then compares them with the standby. The Lean driver projects the aggregate request, fence and applied position onto each database name. The {bpref "shared-writer-activation"}[inventory check] accepts the complete projection and rejects dropping one database from both the observed plan and its evidence. These projected requests do not reserve individual routes.

To apply `activation_covers`, each projected journal must be fenced at the expected epoch, its protected log must equal its journal at the retained cut, and its prefix must survive through the reported applied position. The fixture assumes exclusive control over membership and process identity between the projection and dispatch. The supervisor rechecks the preparation, incarnation and applied snapshot on consumption.

Append `--consumed-before-send` to the `PostgresPartition.py` invocation in `lean-tests/default.nix` to stop the sender just after consumption commits. Two fresh coordinators retry activation. Each must receive an unknown answer and observe the same pending request. The supervisor must retain the consumed generation without a confirmation. The candidate must remain a standby with no `pg_promote` statement in its log. The ordinary run instead interrupts after the command and checks for exactly one such statement on the pinned candidate through receipt recovery. The controls distinguish these executions for the test. A replacement coordinator cannot infer from the standby role that an earlier sender cannot resume.

The {bpref "shared-writer-replay"}[ordered replay law] still needs authenticated, complete transaction streams and a faithful interpretation of their scope effects. The {ref "check-loss-commands"}[Patroni jobset run] checked both replicas against a saved publication and verified that the promoted writer’s direct fork and flush covered the cut. These observations alone cannot establish agreement on all intervening transactions or fence a partitioned writer.
:::

:::theorem "partition-promotion-cut" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Promotion.PartitionFence.Acknowledgements.close_freezes, Hydra.Completion.Promotion.PartitionFence.Acknowledgements.cut_covers_authorized, Hydra.Completion.Promotion.PartitionFence.Sources.fence, Hydra.Completion.Promotion.PartitionFence.missing_exclusion, Hydra.Completion.Promotion.PartitionFence.verified_promotion_covers_authorized")
Before delivery an independent acknowledgement authority protects each authoritative reply position. Closure freezes a cut covering prior authorizations, including in-flight replies. Activation requires applied successor coverage and independent durable exclusion of the exact old incarnation. Missing exclusion leaves promotion unconfirmed.
:::

:::theorem "partition-writer-exclusion" (parent := "authority-promotion") (uses := "partition-promotion-cut") (lean := "Hydra.Completion.Promotion.PartitionFence.Supervisor.confirm, Hydra.Completion.Promotion.PartitionFence.Supervisor.permanent")
Assume a supervisor serializes every launch through process start with acquisition of a durable restart hold. A stop must cover the pinned writer and all its backends. Once the fence check accepts the stop and hold for the exact operation, every continuation under this supervisor retains both facts. No cached transaction can commit and no launcher can restart that incarnation.
:::

:::proof "partition-writer-exclusion"
Extract the writer, hold and stop from the accepted fence. Induct over later transitions. A launch or another hold requires an empty reservation. A commit requires a live backend. Only a repeated stop remains possible and it preserves the confirmation.
:::

:::theorem "partition-promotion-provider-refinement" (parent := "deployment-refinement") (uses := "partition-promotion-cut, partition-writer-exclusion, database-failover-refinement") (tags := "open-obligation")
*Open obligation.* Gate every authoritative read and write durably. Validate positions against replayable off-writer data and bind exclusion to the exact incarnation across restarts. Require independent applied coverage from the successor. Direct PostgreSQL needs a cooperative close marker. Partition activation needs the independent witnesses.

The {ref "partition-fence-fixture"}[static pair] uses a separate acknowledgement register and exclusive process supervisor. Pause the old PostgreSQL postmaster while its backends run. A fresh launcher refuses restart under the hold, yet a cached transaction still inserts a row after the stop times out. The route remains pending. Resuming the postmaster lets shutdown finish. Retry observes the stopped server, the cached commit fails and the supervisor keeps that writer stopped.

This test assumes exclusive control of the process, directory and launch path. It does not exercise read-only rejoin. A partitioned host needs an independent authority that can confirm termination and prevent every restart of the old incarnation even across host recovery. Lease expiry or an unreachable endpoint cannot supply that evidence.
:::

:::theorem "terminal-read-handoff" (parent := "authority-promotion") (uses := "authority-handoff-history, guarded-resolution-retry") (lean := "Hydra.Completion.GrantRecovery.terminal_origin, Hydra.Completion.GrantRecovery.record_origin, Hydra.Completion.GrantRecovery.terminal_handoff, Hydra.Completion.GrantRecovery.unprotected_terminal_read")
Protect a terminal read in one recoverable completion journal, even if the resolver lost its reply. The observed prefix contains the fresh winning grant followed by the resolution that committed under that grant. The journal supplies the operation, claimant, assignment and descriptor. The terminal status alone omits them.

Close admission and consider any later snapshot eligible for authorization in the same handoff history. Its epoch has advanced and the closed epoch cannot admit a cached client. The terminal decision and winning operation survive. Grant replay leaves the state unchanged and dispatch remains empty for this generation. Both decoded resolution orders return `alreadyCommitted` for an exact retry, `conflict` for a changed outcome with the original authority and `stale` for a changed claimant or assignment.

Eligibility alone leaves a gap. A writer can apply success and close at the earlier grant without protecting the terminal read. The successor can then serve pending and accept the same resolution as a first commit. Providers must establish the call order, admission checks, protection before reply and correspondence of the decoded rows to these journal cuts.
:::

:::theorem "cooperative-completion-handoff" (parent := "deployment-refinement") (uses := "persistence-contract, sql-completion-refinement, fenced-route-refinement, authority-handoff-history") (lean := "Hydra.Persistence.Failover.publish, Hydra.Persistence.Failover.history, Hydra.Persistence.Failover.retry_after_exposure, Hydra.Persistence.Failover.retry_pending")
For a controlled transfer of one PostgreSQL completion authority, reserve, resolve and authoritative read have a common real-time history across the switch. The closed epoch cannot serve. The selected successor snapshot extends the protected one, and replay reconstructs both the earlier rows and the final rows. A terminal read exposes the decision even if its resolver never received an answer. Every answered read of that generation started strictly after exposure sees the same outcome. A matching retry confirms the commit and a changed outcome conflicts. If the generation remains pending, the retry commits.

Assume one scope and verified lineage. Bind each route and epoch to its actual writer. Protect each authorized snapshot before delivery, including dependencies on unanswered writes. Require an effective close, an applied cut on the selected replacement and the {bpref "sql-completion-refinement"}[decoded SQL conditions] on both sides. The provider must account for each transaction beyond the protected prefix with a distinct invocation, including old in-flight effects retained by the successor. The journal orders observations logically. A read need not create a WAL record.
:::

:::proof "cooperative-completion-handoff"
The {bpref "postgres-transaction-gate"}[cooperative gate] drains admitted transactions. The close commits before the provider samples and records its cutoff. Verify that the replacement has applied the exact marker and covers the protected history. Publication in the model denotes the point when the released candidate can serve. A privately staged endpoint remains closed. Receipt of WAL without replay is insufficient. A partition preventing cooperative close needs {bpref "partition-promotion-provider-refinement"}[independent exclusion and replay evidence].

Protection and fencing force the earlier snapshot to be a prefix. Account for the remaining entries from the corresponding replay state. Place each included operation’s serialization point inside its call. The first group’s starts precede or coincide with a boundary no later than the second group’s serialization points. Concatenating these orders respects disjoint calls while permitting delayed answers. Apply terminal stability through the remaining operations and compare the retry with the resulting generation. The {ref "check-promotion"}[handoff checks] distinguish an exposed decision from a pending sibling.
:::

:::theorem "completion-writer-restart" (parent := "deployment-refinement") (uses := "cooperative-completion-handoff, fenced-route-refinement") (lean := "Hydra.Persistence.Failover.Writer, Hydra.Persistence.Failover.Transaction, Hydra.Persistence.Failover.audit, Hydra.Persistence.Failover.Image, Hydra.Persistence.Failover.Image.check, Hydra.Persistence.Failover.Image.checked, Hydra.Persistence.Failover.Transfer, Hydra.Persistence.Failover.Transfer.check, Hydra.Persistence.Failover.Transfer.writers, Hydra.Persistence.Failover.Transfer.same_position, Hydra.Persistence.Failover.Serial, Hydra.Persistence.Failover.Serial.check, Hydra.Persistence.Failover.Serial.cuts, Hydra.Persistence.Failover.Transfer.history, Hydra.Persistence.Failover.Transfer.read_after_restart")
Consider a cooperative transfer of one completion scope with distinct physical writer incarnations. Start with empty rows. Include the full applied history through close, including unanswered commits. Copy that table exactly before the replacement serves. After more transactions, reopen the replacement at an independently retained position.

The audit checks each transaction against its writer pin, touched generation before and after the call, result and delivered answer if any. It compares every generation in the closed, activated and reopened tables with the corresponding replay. Equal activation and restart positions require equal decoded tables. A read can leave the position unchanged.

For a serial provider, record caller starts and deliveries independently of transaction order. Account for every admitted call, even when its answer is lost. Compare the exact invocations in order. Each transaction point lies between its start and any delivered reply and strictly before the next start. The last old point is no later than the boundary and each replacement call starts later. A delayed old reply may arrive after activation.

More generally, supply complete invocation cuts on both sides with disjoint starts. Include each effect once. The old starts and serialization points precede or equal the handoff boundary. The replacement points follow or equal it. With the old epoch draining at the full applied history, the checks yield one legal real-time history. The protected successor checkpoint survives every later admission in this handoff model. The old epoch remains fenced. An audited read at restart repeats any exposed terminal decision, including one exposed only by a read.
:::

:::proof "completion-writer-restart"
The serial check retains every call. Strict separation orders its points and the boundary separates both sets of starts. These checks supply the two invocation cuts and timing premises for the history theorem.

Compare all called keys and all present rows. Other generations stay unknown by induction. Reconstruct the decoded transactions from each checked step. Protect the draining writer’s full log, close admission, publish the exact copy at the verified successor epoch and protect its extended history. Apply the {bpref "cooperative-completion-handoff"}[history and retry laws].

In `CompletionRestart.lean`, the resolver loses its answer. One read exposes success and another old answer arrives after a successor read. The successor confirms an identical retry and rejects a conflicting outcome. A new generation can still commit after reopening. A sibling using the same endpoint, scope, epoch and rows fails the physical pin check. A stale pending read fails even with the right pin. Changing the table at an unchanged position fails too.

`Transfer.check` alone accepts reordered reads with identical answers. `Serial.check` compares the supplied calls and event positions. Neither establishes that the record is complete or that the positions reflect actual events. Providers supply the actual transaction points, untouched-row stability, authenticated physical observations and persistent pins. They enforce exclusion at each effect and protection before delivery. Retain the invocation history separately from WAL positions. Replacing the evidence and its reference together can hide a rollback. This full-copy case excludes forced activation from a partial prefix.
:::

:::theorem "postgres-applied-read" (parent := "deployment-refinement") (uses := "completion-writer-restart, postgres-transaction-gate") (lean := "Hydra.Completion.Postgres.readStatement, Hydra.Completion.Postgres.readGuardedUsing, Hydra.Completion.Postgres.Gate.activeQuery, Hydra.Completion.Postgres.Promotion.ReadCut, Hydra.Completion.Postgres.Promotion.Plan.captureRead, Hydra.Completion.Postgres.Promotion.ReadCut.Admitted, Hydra.Completion.Postgres.Promotion.ReadCut.Replayed, Hydra.Completion.Postgres.Promotion.ReadCut.release, Hydra.Completion.Postgres.Promotion.ReadCut.released, Hydra.Completion.Postgres.Promotion.ReadCut.protected_read, Hydra.Persistence.Failover.read_at_applied")
A writer can show success while its standby still shows pending. To wait for one pinned standby, capture a trusted scalar query through the dedicated writer gate. The next statement samples the WAL insertion position before the transaction drops its admission lock. A successful release returns the captured value and a standby replay position covering that bound. The probe checks the database, system identifier, open route and epoch, recovery mode, checkpoint, target and receiving timeline.

For a local pair, supply the {bpref "postgres-local-writer-pin"}[writer installation pin] and an independently retained, distinct absolute standby directory at capture. Every release attempt compares that directory with `data_directory` in the same SQL row as the replay position. The caller cannot supply a different directory on retry. Omitting the directory leaves the existing endpoint assumption in place and avoids a new permission requirement on the standby.

Assume the writer snapshot is a prefix of the history at the sampled bound and that positions on this verified lineage order applied prefixes. Every terminal generation in that snapshot has the same decision at the applied position. A pending generation can advance to a decision but cannot disappear.
:::

:::proof "postgres-applied-read"
Recover the scalar and bound from one writer batch and the covering position from one standby observation. Extend the snapshot through the bound to that applied prefix. Induct over the additional calls. Reservation preserves known generations and resolution preserves terminal decisions.

In `PostgresGate.lean`, the fixture discards a successful resolution reply. With standby replay paused, the standby has received WAL through the read bound but still shows pending. The probe withholds the answer until replay catches up. The fixture then delivers success, transfers the writer and checks the original decision after restart. A separate earlier pending answer arrives late.

The fixture also redirects the same connection alias to a second physical standby while the intended one is paused. The sibling has replayed the decision and satisfies the cluster, database, gate, timeline and position checks. A control read with just the writer pin accepts it. The paired read refuses it. Restoring the original endpoint still withholds the result until that standby applies the bound. Both probes retain their original queries and values.

A separate guarded store uses `readGuardedUsing` for the same key. Its assigned decision is cancellation while the basic table records success. The fixture distinguishes a missing generation and a pending reservation from an unavailable read during replay lag. It recovers the guarded cancellation after replay and verifies the row after promotion and restart.

The guarded callback checks the active route, epoch and watermark for the configured scope before capture and after replay. A changed watermark or a route withdrawn between checks prevents delivery. These two observations leave a race after the final check. Deployment requires a pinned writer and direct standby on the expected timeline for each epoch. The gateway's publisher and policy checks, native worker grants and evidence, and queue observations still need separate integration.

This opt-in check protects one read against lag on the specified copy. Ordinary PostgreSQL reads do not wait for it. Providers must bind the query and decoded value to the actual snapshot, keep the endpoints on the same protected history, retain the applied copy and exclude competing writers. The local check requires permission to inspect the standby directory and an authenticated deployment where paths are unique and cannot be rebound, restored or reused. Identical paths across hosts or containers cannot distinguish copies. Hosted endpoints may hide this setting or share a path. The check does not establish automatic failover or exclusion during a partition.
:::

:::theorem "postgres-local-writer-pin" (parent := "deployment-refinement") (uses := "postgres-applied-read, postgres-transaction-gate") (lean := "Hydra.Completion.Postgres.Gate.WriterPin, Hydra.Completion.Postgres.Gate.WriterPin.assertion, Hydra.Completion.Postgres.Gate.pinnedTransaction, Hydra.Completion.Postgres.pinnedCommand, Hydra.Completion.Postgres.pinned_command_success, Hydra.Completion.Postgres.openPinnedRoutedStore, Hydra.Completion.Postgres.pinned_queries")
The opt-in basic completion store resolves the current route and obtains its independently configured installation pin on each reserve, read and resolution. A successful command uses the selected connection with both the route gate and installation assertion before application SQL in one transaction. An applied read can also use this pin. The client must execute the batch on one session and propagate SQL failures.

The pin compares the database, system identifier, canonical data directory and writable writer status. A controlled local deployment must authenticate the endpoint, protect its unique configured directory from reuse or restore, and grant the adapter permission to read the identity fields. The pin neither elects a writer nor establishes an applied history.

In `PostgresGate.lean`, switching a previously opened store to another database on the same installation preserves the active gate but causes all three operations to fail. Supplying the standby’s directory pin on the original writer also fails and leaves its completion rows unchanged. After controlled promotion and former-writer restart, the saved old route still refuses reserve, read and resolve.
:::

:::theorem "database-failover-refinement" (parent := "deployment-refinement") (uses := "persistence-contract, backend-refinement, recover-committed-completion, terminal-read-handoff, fenced-route-refinement, postgres-dispatch-after-close, postgres-replay-after-close, cooperative-completion-handoff, completion-writer-restart, postgres-applied-read, postgres-local-writer-pin") (tags := "open-obligation")
*Open obligation.* For covered failures, preserve a legal real-time history of reserve, resolve and authoritative read by generation. Exclude replaced writers. Preserve decisions exposed by reads even after lost resolution replies. Success followed by pending for one generation violates the history. Retrying interrupted resolution may commit a pending decision, confirm a match or report conflict.

The {bpref "cooperative-completion-handoff"}[controlled transfer] assumes the provider binds each decoded snapshot to the selected physical writer. Establish that binding, coverage and durable exclusion across restarts for every deployment claiming these failures.
:::

## PostgreSQL as one implementation

The Hydra module provisions only the default local PostgreSQL URL. Hosted PostgreSQL needs access and extensions. Evaluator and queue ownership requirements remain. [Hydra database configuration](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L60-L75) [Local database provisioning](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/postgresql.nix)

RDS Multi-AZ instances use a synchronous standby across zones. After promotion reconnect through updated DNS to the writer. Standby visibility requires replay and a fresh snapshot beyond WAL flush. [RDS Multi-AZ instances](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZSingleStandby.html) [RDS failover and DNS](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZ.Failover.html) [PostgreSQL commit settings](https://www.postgresql.org/docs/18/runtime-config-wal.html#GUC-SYNCHRONOUS-COMMIT) [PostgreSQL hot standby](https://www.postgresql.org/docs/18/hot-standby.html)

### Direct PostgreSQL handoff

:::definition "postgres-transaction-gate" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Postgres.Gate.transaction, Hydra.Completion.Postgres.Gate.close, Hydra.Completion.Postgres.openRoutedStore")
Every authoritative transaction holds a share lock on the writer incarnation until completion. Closure takes a conflicting lock, drains admitted transactions and commits an exact operation marker before sampling the retained WAL cutoff. Even old connections require fresh transaction admission. SQL observations return only after commit.
:::

:::definition "postgres-routed-transaction" (parent := "authority-promotion") (uses := "postgres-transaction-gate") (lean := "Hydra.Completion.Postgres.routedTransaction, Hydra.Completion.Postgres.Gate.admissionStatement")
Resolve a writer per call. Check its incarnation and lock admission inside the SQL transaction for reads and writes alike. A pending route or closed incarnation yields no result. The scoped service supplies client and environment. SQL, including large registry payloads, uses stdin.
:::

:::definition "postgres-route-authority" (parent := "authority-promotion") (uses := "promotion-route-authority") (lean := "Hydra.Completion.PromotionRoute.Postgres.openNamed, Hydra.Completion.PromotionRoute.Postgres.observeNamed")
Gateway and coordinator clients share a route authority. Each transaction verifies system identifier and database and rejects read replicas. Reservation and publication lock the scope and check full operation identity. Publication returns the first receipt after commit. The provider must preserve acknowledgements and one writer across covered failures independently of the data writer.
:::

:::theorem "decoded-route-handoff" (parent := "authority-promotion") (uses := "decoded-route-comparisons, route-service-recovery, promotion-coordinator-guard") (lean := "Hydra.Completion.PromotionRoute.Decoded.operation_after_handoff, Hydra.Completion.PromotionRoute.Decoded.retry_after_handoff, Hydra.Completion.PromotionRoute.Decoded.intervening_install")
Read the exact pending request from the decoded rows immediately before a verified installation. Protect the log through that installation and close the old route service epoch. At any later snapshot eligible for authorization in this history, the old epoch cannot admit clients. Replaying the decoded writes from the same provisioned state recovers the original scope and operation row with the exact request and first receipt. This gives an exact retry that returns the first receipt without changing any row. If the provider returns that decoded answer, the coordinator returns the same receipt.

An earlier pending observation alone cannot identify which evidence the receipt records. A different installation of the same request can intervene. The final installation then returns the intervening receipt even though the two verified promotions carry different receipts.
:::

:::theorem "sql-route-retry-observation" (parent := "authority-promotion") (uses := "decoded-route-handoff") (lean := "Hydra.Completion.PromotionRoute.receiptView_verified, Hydra.Completion.PromotionRoute.SqlObservation.DecodesReceipt, Hydra.Completion.PromotionRoute.SqlObservation.begin_completed, Hydra.Completion.PromotionRoute.SqlObservation.completed_transaction, Hydra.Completion.PromotionRoute.SqlObservation.begin_wrong_request")
SQLite and PostgreSQL pass a completed reservation answer to the same decoder. Assume the transaction returns the completed tag and the retained receipt from that operation row, with exact hexadecimal, UTF-8 and JSON decoding. For the receipt’s request the decoder returns the full checked receipt at the transaction’s output IO state. A different request gives an error. Even a valid receipt for the same request can come from a different history.

The provider must place the retry read inside its call interval in the protected history. Order completed calls before calls invoked after their replies. For overlapping calls or a lost installation reply, establish the installation’s commit before the retry read separately. Bind the returned bytes to that snapshot’s scope and operation.
:::

:::theorem "postgres-route-provider-refinement" (parent := "deployment-refinement") (uses := "postgres-route-authority, sql-route-retry-observation, fenced-route-refinement, decoded-route-comparisons") (lean := "Hydra.Completion.PromotionRoute.Decoded.run_ledger, Hydra.Completion.PromotionRoute.Decoded.postgres_handoff, Hydra.Completion.PromotionRoute.Decoded.retry_extension, Hydra.Completion.PromotionRoute.Postgres.completed_retry")
For one retained PostgreSQL route database, order decoded transactions by their commit or snapshot points within their call intervals. Each scope’s replies and recovered rows follow the sequential ledger. Across a covered route writer handoff the closed epoch loses admission. Every protected binding survives with its receipts and at least its former epoch and watermark. An exact retry of a protected reservation either sees the same withdrawal, predecessor and watermark or recovers the first publication receipt. A delayed reply still describes its original snapshot.

Assume complete transaction input and output, exact codecs and comparisons, the declared schema, faithful read-committed locks and statement effects, and no unrelated writes or trigger side effects. Require the provider to fence old route writers and apply the protected cut before serving from a replacement. That cut must cover every authorized snapshot and its dependencies, including writes whose own replies were lost. A system identifier and database name alone cannot distinguish two writable copies. Data writer fencing and replay require separate evidence.
:::

:::proof "postgres-route-provider-refinement"
Provisioning serializes on an advisory lock before the scope exists. Full byte comparisons distinguish colliding hashes. Reservation and publication lock the same scope row through commit and then consult the operation table under a fresh snapshot. Check the affected rows before returning. A skipped companion update could otherwise commit a receipt without publishing its route. The {ref "verification"}[fixture] suppresses each write and substitutes a changed field. A statement exception rolls back the transaction. A client failure after commit can hide the answer while preserving the write.

Use the lookup snapshot for a missing scope, since another call can provision it before the refusal returns. Use the joined snapshot for observation and the commit for locked changes. Order each call once, with strict time separation for disjoint calls. The route authority’s protected prefix extends through closure and replay. Induction on the remaining calls gives a legal extension for every bound scope. Apply reservation survival to its pending join and decode the named transaction’s completed tag with the retained receipt.
:::

:::definition "postgres-dedicated-gate" (parent := "authority-promotion") (uses := "postgres-transaction-gate") (lean := "Hydra.Completion.Postgres.Gate.provisionDedicated, Hydra.Completion.Postgres.Gate.dedicateStatement, Hydra.Completion.Postgres.Gate.dedicated, Hydra.Completion.Postgres.Promotion.provision")
Fresh direct provisioning binds one gate table to one scope. Repeating the command for an existing route can return its prior registration without inspecting the physical gate. A unique index on a constant excludes a second row, including inserts by earlier managers. The first direct close can install the index on an older table under a conflicting table lock if the only row admits the exact incumbent. A second scope or an unsealed prior close prevents this upgrade. The gate API keeps the scope row across writer changes. This requires a trusted schema owner, durable tables and a pinned database history.
:::

:::definition "postgres-direct-promotion" (parent := "authority-promotion") (uses := "postgres-dedicated-gate, promotion-coordinator-guard, promotion-route-authority, promotion-release-after-install") (lean := "Hydra.Completion.Postgres.Promotion.backend, Hydra.Completion.Postgres.Promotion.directFork?, Hydra.Completion.Postgres.Promotion.release, Hydra.Completion.Postgres.Gate.cutoffQuery, Hydra.Completion.Postgres.Gate.stageCandidate")
Verify system identifier, source timeline, the dedicated index and the applied close marker. Before promotion the direct physical standby must replay the cutoff record itself for recovery without the old endpoint. Check direct-parent history after promotion, bound coverage at the fork point and stage the cutoff with the new epoch. Keep application admission closed until the route receipt. A fresh coordinator can retry after promotion, staging or publication. The command prints the historical receipt even if a later withdrawal causes it to skip release. The writer rechecks the staged incarnation and fence when enabling admission.
:::

:::theorem "postgres-replayed-writer-cut" (parent := "authority-promotion") (uses := "postgres-direct-promotion") (lean := "Hydra.Completion.Postgres.Promotion.ReadWriter, Hydra.Completion.Postgres.Promotion.replay_writer_cut, Hydra.Completion.Postgres.Promotion.direct_parent_unique")
When the PostgreSQL backend’s replay call for the configured request returns a writer observation, it names the configured request. One candidate read reports the configured system identifier, recovery off and an activated gate. The reported position uses the request lineage and the smaller of the parsed flush position and the direct parent’s fork position. For that history and child timeline the parser rejects every other parent.

For example, a descendant flushed through byte 64 after forking at byte 32 can credit only 32 source bytes. The provider must still bind the read to the intended server, verify that the history file is authentic and complete for that child, establish that the gate excludes the old incarnation and show that source positions denote the protected journal prefix.
:::

:::table +header
* * Step
  * Requirement
* * Provision
  * `nix run .#hydra-postgres-promote -- provision ROUTE_DB PLAN_JSON` initializes gate and initial route.
* * Plan
  * Use libpq `old` and `candidate` connections, numeric `systemId` and `sourceTimeline`. Keep credentials in libpq configuration.
* * Request
  * Set `request` fields `scope`, `operation`, `expected` and `candidate` writer/epoch records, and `watermark` with lineage `postgres:<systemId>` and protected WAL byte offset.
* * Privilege
  * Allow gate access, control and WAL observations, timeline history and promotion. Pin the direct standby to the source timeline.
* * Promote
  * `nix run .#hydra-postgres-promote -- promote ROUTE_DB PLAN_JSON`. Retry the identical plan after reply loss.
:::

* One scope per dedicated pair. Allow the manager to create the {bpref "postgres-dedicated-gate"}[dedicated index]. Keep the schema and scope binding intact. An older unsealed close or multiple scopes can leave routing pending and require operator recovery. Gate every authoritative transaction. Publication can precede admission. A newly resolved route can temporarily fail.
* Physical promotion affects all databases. The index restricts membership in just one database. Other databases and clients outside the gate need separate exclusion. Sharing a pair needs the {bpref "shared-writer-deployment-refinement"}[shared-writer refinement].
* Preserve old gate closure across restart, candidate history and route service availability. Control reparenting, restores and competing promoters. Without evidence of exact closure and cutoff, leave the route pending. Noncooperative promotion needs independent exclusion and an off-writer protected cutoff.

Plain completion has a dedicated route adapter. Configure {ref "routed-realization-deployment"}[both gateway and worker] for {bpref "postgres-routed-launch-authority"}[one gate] covering registration, recovery, capacity and completion. Evaluator journals and managed failover remain separate. [PostgreSQL timeline history](https://www.postgresql.org/docs/18/continuous-archiving.html#BACKUP-TIMELINES) [PostgreSQL row locks](https://www.postgresql.org/docs/18/explicit-locking.html#LOCKING-ROWS)

# Replicated controllers
%%%
tag := "replicated-controllers-deployment"
%%%

Use fenced active/passive control or independent claims in disjoint scopes. Share conditional assignment and completion where required. A generation identifies a request, its assignment limits who can resolve it and the operation identifies a retry for the original receipt. See {ref "kubernetes-helm-deployment"}[Helm] and {ref "short-controller-deployment"}[recoverable dispatch].

## Failure domains in the current deployments

:::table +header
* * Failure domain
  * Recovery requirement
* * Local bundle
  * Orchestration and durable state share a host.
* * PostgreSQL registry
  * Reachable authority recovers trigger identity and invocation. Rebuild scan position from registrations. After writer change serve {bpref "gateway-read-after-retry"}[retry and detail] from applied histories covering the registration. Latest can advance. Readiness alone cannot establish coverage.
* * {bpref "postgres-route-authority"}[Route service]
  * Gateway and detached worker can share it across hosts. Protect it independently. Cooperative handoff needs old closure and applied cutoff. The partition fixture uses independent exclusion and cutoff retention.
* * Evaluator
  * Shared records identify the producer. The accepted prefix still depends on its local SQLite journal.
* * Queue
  * SQLite holds cursor and grant proposals. Eligible planner replicas can advise on supplied snapshots.
* * Worker and publication
  * Routed PostgreSQL recovers grants and charges. The launch boundary owns execution and quiescence evidence. Gateway publication uses a local evidence ledger and retention root.
:::

Cover each promised host loss with working ingress, conditional authorities, protected histories and fencing. Recover journals and worker occurrences where running work must survive.

### Test discovery after losing a host

1. Verify traffic through a surviving gateway. Cached endpoints can mask controller loss.
2. Verify endpoint discovery. The {ref "kubernetes-failure-checks"}[combined outage fixture] uses two Envoy controllers and two proxies. Lose the elected controller with the writer. Require its peer on `kube4` to renew the same Lease. Only two nodes qualify. Restoring redundancy requires more eligible capacity.
3. Replace the last warm frontend at a new IP. Verify proxies learn it and drop stale routes. Retry through unchanged ingress. Require the original request and assignment.

## Remote scheduling from short-lived controllers
%%%
tag := "short-controller-deployment"
%%%

Scheduled or serverless processes can accept requests, reconcile and process results. Authenticate roles, invocations and assignments. {ref "candidate-nix-backends"}[Remote workers] supply execution and store access. {bpref "early-job-admission"}[Accepted reports] tied to the evaluation input can admit work before completion.

:::table +header
* * Operation
  * Required state
* * Resume
  * Keep requests, report provenance, coverage, cursors, assignments, work descriptors, receipts and exposed decisions as promised. Wakes prompt rereads.
* * Replace
  * Compare and replace at the generation authority. Check report authority when deciding. Independent scopes may advance separately.
* * Reserve
  * One {bpref "scoped-reservation"}[capacity authority] covers competing evaluation and realization. Count obsolete executions until settlement.
* * Dispatch
  * Rebuild the {bpref "current-dispatch-keys"}[dispatch inventory] from assignments with work and settlement evidence or an atomic outbox. A crash between assignment and separate enqueue can strand work.
:::

{bpref "selection-registration-interface"}[Registered intents] survive before first grant. Each {bpref "bounded-dispatch-reconciliation"}[Lean sweep] reads one granted inventory, rechecks each dispatch and limits its own concurrency. Two sweeps can start the same assignment despite one {bpref "unit-reserved-completion-store"}[hold per grant]. Ensure one launch or adoption per hold or charge each distinct start. Policy integration and eventual service across controller loss remain open.

:::theorem "named-grant-before-send" (parent := "deployment-refinement") (uses := "atomic-reservation-and-grant, sqlite-held-first-page, current-dispatch-recovery") (lean := "Hydra.Controller.NamedRealizationConsumer.Dispatch.handle, Hydra.Controller.NamedRealizationConsumer.Dispatch.placement, Hydra.Controller.NamedRealizationConsumer.Dispatch.journal, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued, Hydra.Controller.NamedRealizationConsumer.Dispatch.reserved, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.recover, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.first")
A fresh successful reservation for a named realization adds the key and assignment to the held set. Project the policy claim to its original descriptor. The exact dispatch is already pending at commit, before any send. An immediate retry leaves the joint state unchanged. Through later grant, reserve and resolve operations the original receipt remains recoverable without restoring old authority.

With no saved cursor, take a stable SQLite scan of all in-range grant records whose assignments remain held. If the assignment is still charged and in range, the exact record first appears on page `k / size` for its zero-based position `k`. This includes obsolete holds that require retirement.
:::

:::theorem "named-dispatch-retry" (parent := "deployment-refinement") (uses := "named-grant-before-send, sqlite-held-service, named-worker-selected-client, named-held-retirement") (lean := "Hydra.Controller.NamedRealizationConsumer.Dispatch.Ready, Hydra.Controller.NamedRealizationConsumer.Dispatch.Ready.task, Hydra.Controller.NamedRealizationConsumer.Dispatch.Ready.Dispatched, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.dispatch, Hydra.Controller.NamedRealizationConsumer.Dispatch.Ready.Available, Hydra.Controller.NamedRealizationConsumer.Dispatch.Ready.Accepted, Hydra.Controller.NamedRealizationConsumer.Dispatch.Ready.accepted, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.eventually, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.hidden")
Follow a named SQLite task from its receipt lookup through the charged winner, current dispatch, Bind and a pending Observe. Require successful verification through the check before Start. The configured claimant selects the route. Start uses the checked activation and the original key, operation, claimant, assignment and descriptor. A transport error fails the task at the returned state, even if permission was consumed.

For an unstarted assignment, count winning reads on one pinned history with faithful rows. Preserve current dispatch until service. If it stays current, require a complete revisit window with available service whenever the row appears. This includes scheduling the task, the preceding checks, an answered Start reporting a start or adoption, an active observation without output and an unchanged dispatch read. Some such task returns successfully at that read.

Separately, applying the exact resolution at a pending cut fixes its decision even if the reply disappears. Later samples have no pending dispatch. Repeating the same resolution returns `alreadyCommitted`. The terminal read retains the decision and repeating the grant recovers its historical assignment.
:::

:::proof "named-dispatch-retry"
The {bpref "sqlite-held-service"}[window bound] supplies the exact row. Reduce the actual task on the selected transport through the last pin check. For the hidden resolution, follow the winning record and terminal authority through every later step.

In `NamedRealizationScope.lean`, reopen after grant without resubmitting. Corrupting one charge stops the sweep before Bind. Restore the charge, lose Start after the SQLite launch claim, then lose Complete after resolution. Retrying the claim and the decision finds both effects. The scripted worker reports an active output after the claim. The next sweep after resolution goes directly to retirement. Neither lost reply frees capacity.

A hidden successful Start may never yield another pending observation. Apply {bpref "worker-start-replay"}[worker replay] and {bpref "named-held-completion"}[active recovery] separately in that case. The script exercises the ledger and controller without launching a build.
:::

:::theorem "named-scan-window" (parent := "deployment-refinement") (uses := "sqlite-held-service") (lean := "Hydra.Completion.ResourceReservedSQLite.Scan.ValidMarker, Hydra.Completion.ResourceReservedSQLite.Scan.Slice, Hydra.Completion.ResourceReservedSQLite.Scan.Queries, Hydra.Completion.ResourceReservedSQLite.Scan.Window, Hydra.Completion.ResourceReservedSQLite.Scan.Window.wins, Hydra.Completion.ResourceReservedSQLite.Scan.Window.visit, Hydra.Completion.ResourceReservedSQLite.moving_upper")
Start with a saved realization marker on a pinned SQLite ledger. Bound the possible anchor keys by a finite set. Count the keys strictly after the saved anchor and add the count strictly before the target. Use that sum as the page offset budget. Supply the following observations through the first target page or that budget.

* Read the suffix through the saved maximum. Only an empty suffix triggers separate reads of the highest held request and the fresh page. The snapshots may differ. Keep the target held in each, even when its request exceeds the old maximum.
* Match each page query to an ordered roster. Use canonical decimal rows and preserve SQLite’s tuple order, numeric for request, then lexical for generation and operation. Require the target key to distinguish its original comparison.
* Decode valid in-range markers, including the last saved one. Require the marker codec to round-trip. Carry the exact returned marker to the next revision.

These observations imply the {bpref "sqlite-held-service"}[bounded scan premise]. With faithful receipts on one protected history and enough signed revision space for the budget plus one update, the exact grant reappears within budget. For `m` possible keys, at most `2m` pages precede that visit.
:::

:::proof "named-scan-window"
Reduce the installed round to its individual successful queries. Filtering by the inclusive cut preserves the roster order. At wrap, the observed maximum covers the target, so it survives the fresh filter. Decode the saved bytes to recover both the exclusive anchor and the inclusive cut. Apply the revisit bound and count the target update too.

For a batch of one, consider requests `[2, n+3, n+4]` in range with anchor and cut both at `n+3`. Raising the cut before the suffix query returns the newest arrival. Keeping the cut empties the suffix and the fresh page at the higher maximum returns request 2.

Snapshot fidelity and successful cursor comparisons remain deployment premises. Equal marker bytes alone cannot establish a committed revision. A single SQLite cursor uses a signed integer. Recurring advances indefinitely would require safe rollover or another way to preserve the logical history beyond that range.
:::

:::theorem "recurring-named-start" (parent := "deployment-refinement") (uses := "named-dispatch-retry, maximal-held-service, sqlite-held-service, named-scan-window, named-held-completion") (lean := "Hydra.Controller.NamedRealizationConsumer.Dispatch.Offered, Hydra.Controller.NamedRealizationConsumer.Dispatch.recurring, Hydra.Controller.NamedRealizationConsumer.Dispatch.Ready.Attempt, Hydra.Controller.NamedRealizationConsumer.Dispatch.Ready.attempt, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.repeated, Hydra.Controller.NamedRealizationConsumer.Dispatch.reset_starves")
Suppose the original realization dispatch stays pending on one protected history. Each winning page reports faithful grant receipts. Follow a maximal execution with no reached deadlock. Each global step advances this realization cursor by zero or one revision. Require infinitely many advances on an infinite execution and arbitrarily late {bpref "named-scan-window"}[ordered windows] with successful pinned reads, retained markers and a finite bound on possible keys in each window.

The exact row recurs on winning pages. Require recurrent scheduling of that row whenever it recurs. Eventually every such scheduled task must pass the checks through Bind, a pending Observe without output and the last activation check. Attribute each visit to the task actually executed for that page, with the same configured identity and reads agreeing with its history sample.

The controller attempts Start on the original handle arbitrarily late, even if every Start returns a transport error. The client sees the same reply and state as the selected transport. An error at that boundary fails the task there. A worker that already became active needs {bpref "named-held-completion"}[active recovery] instead.
:::

:::proof "recurring-named-start"
After any global step bound, ask the {bpref "maximal-held-service"}[watch] for a visit at least that many revisions beyond the initial cursor. A later bounded window and the surviving receipt supply an exact hit. Unit advances prevent an earlier global step from reaching that revision. Apply scheduling fairness and eventual readiness, then {bpref "named-dispatch-retry"}[reconstruct the grant] at each resulting visit.

With a batch of one, restarting at the bottom of each ordered snapshot `[1, 2, n+3]` always serves row 1. Retaining its cursor serves row 2 next. Even with a retained cursor, readiness that recurs only on other rows can miss every visit.
:::

:::theorem "postgres-pending-bind" (parent := "deployment-refinement") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.pending_bind")
Consider one PostgreSQL execution visit. Project the retained named call, open its pinned input, recover its grant and observe slot zero pending. Require successful checks of the exact grant before and after successful preparation, in that order.

The receipt grants slot zero. Bind uses the configured activation, original key and operation, scalar claimant and assignment zero, and the inner descriptor decoded from the original charge binding. If the scoped transport returns an error, this visit fails at the state returned by Bind. The worker may already have accepted it.
:::

:::proof "postgres-pending-bind"
Recover the receipt and project the handle, then follow the visit through preparation. The failed Bind ends this advance before Observe or Start. The enclosing round may still update its cursor.

In `NamedReconcile.lean`, discard the committed grant reply, restart PostgreSQL and reconcile before the first worker send. A single-row scan stops after reserving the worker slot. The next scan loses a successful Bind reply. Another scan reaches a fresh listener, binds the same handle, observes pending work and receives a refusal for Start sent with a different activation. Both holds and the original charge remain, with no launch recorded. At `046a7367c`, both phases passed on PostgreSQL 17.12 with the scheduler interpreted from that revision and a packaged worker. This finite check assumes protected histories and a local test route. It leaves scan fairness, authenticated delivery and physical execution open.
:::

:::theorem "postgres-recovered-start" (parent := "deployment-refinement") (uses := "postgres-pending-bind") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.pending_started, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.recovered_settlement")
Use the same pending grant, preparation and checks as for the {bpref "postgres-pending-bind"}[first Bind]. On the exact scoped handle, suppose Bind succeeds and Observe reports pending without a result. Require one further successful grant check, a Start reply of `started`, an active observation without output and successful diagnostic logging, all in sequence. The visit observes the original receipt, issues Start and returns without settling.

If another execution visit for this job returns a closed result, it settles the same handle with an accepted receipt and positive drain evidence. Its final named read reports success without a charge.
:::

:::proof "postgres-recovered-start"
Compose the four scoped replies and the Start check using the worker client's checked advance. A pending visit stops after that advance. For a later successful settlement, both recoveries project the same call. Read back the worker decision, receipt, retired claim and released slot before using the named success and release checks.

In the `01db64242` version of `NamedReconcile.lean`, after the foreign activation refusal the held scan reaches another installed worker listener with the original activation. A controlled `build --no-link` command waits while the test matches the live claim to the filesystem admission and checks both holds. Settlement fails before the join. After the worker commits its reply, a rejecting receipt policy still leaves the named grant pending and charged. Subsequent scans verify the accepted receipt, the same joined occurrence, both releases and one build entry through replay.

The `01db64242` fixture passed on PostgreSQL 17.12 with the packaged scheduler from `1e8aa68f8` and a packaged worker. The worker uses loopback gRPC with simulated Nix and service management. Continuous charging, physical isolation, real Nix results and eventual service require independent evidence.
:::

:::theorem "postgres-interrupted-start" (parent := "deployment-refinement") (uses := "postgres-recovered-start") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Bound, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Watching, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.ObservedActive, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Bound.lost_start, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Bound.watching, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Bound.interrupted")
The original PostgreSQL execution visit recovers its pending slot, passes preparation and both checks, binds and observes pending work. Require a successful final check followed by an unobserved Start at the scoped transport. The visit fails at the state returned by that transport. The error alone cannot tell whether the worker started.

For the same job, consider any number of independent visits that also recover a pending slot, prepare, check and bind. Suppose their first Observe replies show active work without output and the wait diagnostics succeed. Each visit recovers the original handle. Its worker control exchange ends with that observation, without issuing Start or Complete. It returns without settling. These visits can overlap the unresolved Start. A separate visit returning a closed result must accept the receipt for the same handle and confirm its drain and uncharged named success.

The theorem uses each call’s own state transitions. Relating those calls to one protected history and authenticating the worker remain deployment obligations. The trace does not constrain arbitrary effects inside preparation or prove that active work finishes.
:::

:::proof "postgres-interrupted-start"
Follow the original Start through the last grant check and propagate the missing reply through the command client. For each active visit, project its recovered grant from the same call. The first active observation selects the branch that waits. Apply the independent settlement check to any closed result.

In `NamedReconcile.lean`, pause the successful gRPC Start reply at the client while the instrumented build is blocked. A second held scan binds the same handle, observes active work and advances the PostgreSQL cursor by one revision with the same marker. Discard the first reply. Its scan reports failure and leaves the winning revision intact. A further scan also waits. Check the named charge and worker slot, one launch occurrence and eventual joined settlement after opening the build gate. This fixture uses simulated Nix and service management.
:::

:::theorem "recoverable-dispatch-refinement" (parent := "deployment-refinement") (uses := "recoverable-dispatch, replay-unacknowledged-delivery, authority-and-capacity, named-held-retirement, named-dispatch-retry, recurring-named-start, postgres-recovered-start, postgres-interrupted-start, named-start-grant-interval") (tags := "open-obligation")
*Open obligation.* Interpret each successful claim as one authoritative transition incurring a dispatch obligation. Recover it from durable state even before first send. Preserve authorized scope, promised reservation and effect through retries, including success before acknowledgement. Establish eventual dispatch under explicit authority availability, worker readiness and fair retry assumptions.

For the {bpref "named-dispatch-retry"}[named route], show the SQL transaction commits the grant, slot and full charge vector together. Extend the {bpref "postgres-interrupted-start"}[independent active visits] to service across repeated interruptions, including loss before delivery and recovery with a result already present. Justify the {bpref "recurring-named-start"}[ordered scan and service assumptions] across replacement. Pair each command with its authenticated receiver and guard the activation through the effect. A route can change after the last client check. Establish the {bpref "named-start-grant-interval"}[charge interval], one durable permission history and physical adoption or quiescence after reply loss.
:::

### Fence stale publication attempts

The builder can send NARs directly to S3. Recover at each destination by checking derivation and output closures, retaining roots for the promised duration and reconciling logs and manifests. Immutable staging permits repeated transfers. [Builder upload](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1308-L1370) [Uploader recovery](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs)

Guard mutable publication with a conditional pointer update or a destination fence. Install the successor token before its assignment takes effect there. Validate and write atomically. Ledger updates alone cannot inform a destination, and a delayed request can outlive a controller precheck. [Burrows, The Chubby lock service, section 2.4](https://www.usenix.org/legacy/event/osdi06/tech/full_papers/burrows/burrows_html/index.html)

:::definition "destination-publication-authority" (parent := "deployment-refinement") (lean := "Hydra.Fencing.State, Hydra.Fencing.State.install, Hydra.Fencing.State.publish")
One destination stores an authorized epoch and visible value. Trusted installation advances the epoch monotonically. A publication updates the value only at the installed epoch.

A delayed same-epoch publication can overwrite a newer release. Monotone release order requires a release comparison at pointer update.
:::

:::theorem "stale-publication-preserves-state" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Fencing.State.stale_after_install")
After epoch installation and any finite sequence of installs and guarded publications, publishing under an older epoch leaves the entire destination state unchanged.
:::

:::theorem "precheck-does-not-fence" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Fencing.precheck_does_not_fence")
An old assignment can pass a precheck, pause through successor installation and publication, then overwrite the new value unconditionally. The destination guard preserves the successor state.
:::

:::theorem "delayed-publication-order" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Fencing.State.steps_iff_epoch_le, Hydra.Fencing.State.publish_preserves_iff, Hydra.Fencing.State.delayed_preserves_iff")
Assign each visible value a natural number for its release order. At the write, the epoch guard preserves that order exactly when the request epoch differs from the current one or the proposed release is at least as new as the visible release.

Any state with an equal or greater epoch is reachable by installing that epoch and publishing there. A request that matched the epoch at its precheck therefore preserves release order after *every* finite delay allowed by this model exactly when its proposed release ranks at least as high as every possible value. At one epoch a writer can publish release two before a delayed request for release one arrives. Equal ranks alone do not establish value identity.
:::

:::theorem "guarded-release-order" (parent := "deployment-refinement") (uses := "destination-publication-authority, delayed-publication-order") (lean := "Hydra.Fencing.Update.accept_iff, Hydra.Fencing.Update.committed, Hydra.Fencing.Update.delayed")
At the destination, match the name, its history, the installed epoch and the entire expected incumbent, including absence on the first write. A replacement must strictly increase the release rank. After any finite delay, an update to an occupied name either preserves the state or replaces the exact incumbent with a higher release at the installed epoch. Success invalidates the comparison. Read the head after a lost reply. A later head can obscure which earlier writes succeeded.
:::

:::theorem "retained-pointer-commit" (parent := "deployment-refinement") (uses := "guarded-release-order, unmatched-retention-release, publication-capture-calls") (lean := "Hydra.Store.MutablePublication.Commit, Hydra.Store.MutablePublication.published, Hydra.Store.MutablePublication.Commit.usable_at_rename")
The local registry can serve a mutable name. A successful publication checks the exact retention reference and ordered roots under the release lock. It reads the serving record, checks the update, captures the closure again and stages the record before renaming it into place. If that capture describes the destination at rename, its selected roots have usable addressed closure then.

This interpretation assumes trusted installation, authorized writers and release ranks, a protected history without rollback, a stable store selector and exclusive access through one registry lock. Keep the directory and staging paths free of aliases. Assume atomic rename and establish crash durability separately. Removing a root before capture can prevent publication. Removing it after the last store query can leave the rename successful despite missing bytes. The lock excludes coordinated release. The store must preserve resolution, contents, references and trust through rename.

In `StoreRetention.lean`, a delayed higher release misses its incumbent, an older writer loses authority and identical metadata cannot substitute for another binding. A replacement reader sees the historical pointer after release. Another update using that released handle fails. Serving later requires its own availability guarantee.
:::

:::theorem "mutable-head-history" (parent := "deployment-refinement") (uses := "retained-pointer-commit, guarded-release-order") (lean := "Hydra.Fencing.State.install_eq, Hydra.Store.MutablePublication.Observed, Hydra.Store.MutablePublication.observed, Hydra.Store.MutablePublication.Installed, Hydra.Store.MutablePublication.installed, Hydra.Store.MutablePublication.Commit.compared, Hydra.Store.MutablePublication.Renamed, Hydra.Store.MutablePublication.Ordered, Hydra.Store.MutablePublication.Installed.fences, Hydra.Store.MutablePublication.ordered_reads")
Consider two successful reads of one local name in the same registry and history. Assume canonical records identify their states unambiguously. Suppose the bytes observed under the first lock reach those observed under the second by a finite sequence of installation and publication renames.

The second epoch is at least the first. Every later publication along such a history must meet or exceed an installed epoch and strictly outrank its incumbent if one existed. An occupied head stays occupied. Its entire release, including the retention reference and ordered roots, is unchanged or its rank strictly increases. These comparisons give no assurance that a reader can still fetch the artifact.
:::

:::proof "mutable-head-history"
Invert the locked reads to get their canonical bytes. An installation stages the greater of the installed and requested epochs with the incumbent unchanged. A publication reads exactly the epoch and incumbent in its comparison and can replace an occupied name only at a higher rank. Compose these alternatives along the file history.

To establish reachability, serialize every committed rename at the protected name, including effects followed by a failed unlock or lost reply. Each read must see the preceding record and each rename must install the staged bytes. Endpoint reachability alone cannot detect an intervening rollback. In `StoreRetention.lean`, restoring the original empty record on a separate control name lets a rejected writer at epoch three install release one after epoch five had installed release two.

On the protected name, a fresh registry reader still sees epoch five and release four after release of the pin and stock Nix collection of the published root. Installing epoch six preserves that release. Republishing with its retired handle fails.
:::

:::theorem "mutable-publication-refinement" (parent := "deployment-refinement") (uses := "retained-pointer-commit, mutable-head-history, nix-store-interval") (lean := "Hydra.Store.MutablePublication.Change, Hydra.Store.MutablePublication.Change.runWith, Hydra.Store.MutablePublication.install_run, Hydra.Store.MutablePublication.publish_run, Hydra.Store.MutablePublication.Change.Occurs, Hydra.Store.MutablePublication.Change.replied, Hydra.Store.MutablePublication.Held, Hydra.Store.MutablePublication.Held.commit_effect, Hydra.Store.MutablePublication.Change.Effect, Hydra.Store.MutablePublication.Change.Occurs.refines, Hydra.Store.MutablePublication.Commit.at_rename")
Consider one provisioned local name. Authenticate installers, publishers and release ranks. Require a single protected registry lock, stable paths and selector, unambiguous records and no rollback. Account for every installation and publication through successful rename, including an unlock failure or lost reply. Serialize those occurrences at rename. Each locked read must see the preceding head and each atomic rename must install the bytes staged by that call.

Each such rename contributes an {bpref "mutable-head-history"}[ordered update]. Installation takes the maximum epoch and preserves the entire incumbent. Publication checks the name and history, installed epoch, entire incumbent and strict rank increase for an occupied name. It replaces the release with the requested rank, retention reference and ordered roots. A positive return acknowledges that historical update even if an artifact became unusable before rename.

For usability, require the final query to describe the actual registrations and all direct references at one destination observation. Require acceptance of the verified objects at that same observation. Require active protection covering the roots from that observation to rename, preserving the exact registration and direct references of every protected object. At rename the selected roots are usable exactly when every object reachable in the captured graph is still accepted. This is also the exact condition for transfer of that graph.
:::

:::proof "mutable-publication-refinement"
Factor the finalizer out of both adapter calls. A successful return includes the prefix through rename. Invert that prefix independently of unlock. Publication checks the exact active binding and registered roots under the same lock as comparison, capture and replacement. Apply the {bpref "nix-store-interval"}[protection law] to the final query and the rename view. The reachable sets agree, so usability requires acceptance of the entire recorded closure. Acceptance suffices by transfer.

In `StoreRetention.lean`, a mock provider snapshots the last metadata reply, drops a direct dependency and observes the old head before returning the snapshot. The pointer advances. The root still names that dependency, but fresh capture fails until the missing registration returns.

No deployed jobset service uses this pointer. {bpref "native-publication-acknowledgment"}[Native publication] records a retained reference for a request and generation. Its {bpref "publication-acknowledgment-refinement"}[publication evidence] has a separate interpretation. Service integration would need to establish the authority, history and store premises above. Replacing the lock directory can defeat exclusion even with exact handles. Crash durability and availability throughout later serving require separate guarantees.
:::

### Check the combined recovery argument

:::theorem "replicated-controller-refinement" (parent := "deployment-refinement") (uses := "guarded-outcome-refinement, recoverable-dispatch-refinement, completion-session-refinement, mutable-publication-refinement") (tags := "open-obligation")
*Open obligation.* Relate replicas to legal request histories and destination observations at their declared scopes. After replacement, old reports preserve decisions. After destination fencing, old publications preserve the visible value. Check shared invariants across scopes. Progress assumes available authorities and destinations, reconnection and fair retry or polling. Persistence replacement also requires {bpref "database-failover-refinement"}[authority promotion refinement].
:::

:::proof "replicated-controller-refinement" (uses := "stale-publication-preserves-state, guarded-completion-preserves-decisions")
*Proof plan.* Relate deployed destination checks and decision transactions to their guarded models. Prove retries and replacement preserve both relations before applying the preservation laws.
:::

:::table +header
* * Fixture
  * Evidence
* * Completion VM
  * Recover SQLite or PostgreSQL decisions after commit before reply. Two {bpref "postgres-guarded-completion"}[PostgreSQL controllers] contend for one grant. Resolution first fixes the decision. Replacement first makes the report stale.
* * gRPC restart
  * A fresh server on the same PostgreSQL writer recovers {bpref "postgres-recoverable-grants"}[receipt and dispatch] after lost grant reply. {bpref "completion-session-refinement"}[Session correspondence] and database promotion remain open.
* * {bpref "sqlite-promotion-route"}[SQLite routing]
  * Check restricted-role fencing across old-writer restart. {bpref "postgres-direct-promotion"}[Direct handoff] exercises an in-flight commit, received but unapplied cutoff, closed candidate before publication and cached-route refusal after restart. Lost coordinator access can leave the route pending while the old writer stays up.
:::

Cross-deployment correspondence and conditional destination effects remain open.

# Hosted and on-premises examples

Candidate deployment with health-checked ingress, interchangeable gateways, independent worker services and periodic reconciliation against one available authority.

* *Ingress.* ALB can route HTTP and gRPC through separate target groups. ECS can place replicas across zones. Kubernetes supports Envoy Gateway. Bare metal needs redundant ingress. Preserve worker ownership despite stale listener views. [AWS ALB target groups](https://docs.aws.amazon.com/elasticloadbalancing/latest/application/load-balancer-target-groups.html) [ECS services](https://docs.aws.amazon.com/AmazonECS/latest/developerguide/ecs_service-options.html) [Envoy Gateway gRPC](https://gateway.envoyproxy.io/docs/tasks/traffic/grpc-routing/)
* *History.* Reconnect to the writer and recover exact receipts under RDS Multi-AZ, Patroni or CloudNativePG. An asynchronous standby can omit acknowledged history. Test {bpref "database-failover-refinement"}[lost replies and stale writers] against exposed reads. DynamoDB transactions are a separate candidate. [RDS Multi-AZ failover](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/multi-az-db-clusters-concepts-failover.html) [Patroni replication modes](https://patroni.readthedocs.io/en/latest/replication_modes.html) [CloudNativePG failover](https://cloudnative-pg.io/docs/current/failover/) [DynamoDB transactions](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/transaction-apis.html)
* *Wake-ups.* JetStream and RabbitMQ quorum queues can trigger durable inventory or outbox reads. Handle duplicates, lease expiry and lost replies with idempotent reconciliation. Release capacity only after exact settlement. [JetStream consumers](https://docs.nats.io/nats-concepts/jetstream/consumers) [RabbitMQ quorum queues](https://www.rabbitmq.com/docs/quorum-queues)
* *Supervision.* Temporal retains timers, history and activity retries. Preserve evaluation and publication operation identities. Workflow timeout can leave Nix running. [Self-hosted Temporal](https://docs.temporal.io/self-hosted-guide) [Temporal activity idempotency](https://docs.temporal.io/activity-definition#idempotency)
* *Execution.* EC2 or local hosts supply Nix. Batch and Kubernetes Jobs need launch and retirement evidence. S3 and local caches need acceptance and retention checks. See {ref "verification"}[signed HTTP staging across hosts]. [AWS Batch compute environments](https://docs.aws.amazon.com/batch/latest/userguide/create-compute-environment.html) [Kubernetes Jobs](https://kubernetes.io/docs/concepts/workloads/controllers/job/)

Rust integration options include Tonic for gRPC, `kube` for Kubernetes, `async-nats` for JetStream and Temporal workers. Lean interprets reports, validates placement and reconciles grants and results. [Tonic](https://github.com/grpc/grpc-rust) [kube](https://kube.rs/) [async-nats](https://docs.rs/async-nats/latest/async_nats/jetstream/) [Temporal Rust SDK](https://docs.temporal.io/develop/rust)

## Which AWS services could help reconciliation?
%%%
tag := "aws-reconciliation-options"
%%%

Keep the {bpref "headless-jobset-reconciliation"}[Lean pollers] in `examples/managed-cloud`. A trigger can commit just before a sender fails. A later scan must recover it even if no message arrives. The example selects none of these optional services.

:::table +header
* * Candidate
  * Guarantee and limit
  * Possible role
* * Amazon SQS
  * [Standard delivery](https://docs.aws.amazon.com/AWSSimpleQueueService/latest/SQSDeveloperGuide/standard-queues.html) is at least once and can reorder messages. [FIFO send deduplication](https://docs.aws.amazon.com/AWSSimpleQueueService/latest/SQSDeveloperGuide/FIFO-queues-exactly-once-processing.html) lasts five minutes. [Visibility and retention](https://docs.aws.amazon.com/AWSSimpleQueueService/latest/SQSDeveloperGuide/quotas-messages.html) have respective maxima of 12 hours and 14 days.
  * Signal a scope to rescan. Recheck the current generation before acting. Visibility expiry permits redelivery while a build still holds its slot. Preserve the {bpref "recoverable-dispatch-refinement"}[dispatch obligation] independently.
* * Lambda with SQS
  * The [event source mapping](https://docs.aws.amazon.com/lambda/latest/dg/with-sqs.html) invokes a batch synchronously. By default, failure can repeat the whole batch. [Partial responses](https://docs.aws.amazon.com/lambda/latest/dg/services-sqs-errorhandling.html) narrow retries. The [function timeout](https://docs.aws.amazon.com/lambda/latest/dg/configuration-timeout.html) tops out at 30 minutes for ordinary functions and 90 minutes for SQS mappings on Managed Instances.
  * Use a bounded, idempotent handler to request a rescan. Batch success lets Lambda delete messages. A {bpref "build-decision-acknowledgement"}[subscriber receipt] still requires the exact occurrence and inbox binding.
* * Step Functions
  * [Standard workflows](https://docs.aws.amazon.com/step-functions/latest/dg/choosing-workflow-type.html) run up to one year with up to 90 days of history after completion. The exactly-once workflow model allows explicit task retries. Express runs up to five minutes, at least once asynchronously or at most once synchronously.
  * Use Standard to supervise a callback or retry. [Standard start retries](https://docs.aws.amazon.com/step-functions/latest/apireference/API_StartExecution.html) recover a running execution with the same name and input. Express starts lack this guarantee. Preserve Hydra’s original operation across retries. For an aborted `.sync` task, [job cancellation](https://docs.aws.amazon.com/step-functions/latest/dg/connect-to-resource.html) is best effort. Require {bpref "worker-execution-refinement"}[quiescence] before releasing a launched build’s capacity.
:::

## Check local recovery of the managed-cloud profile
%%%
tag := "managed-cloud-profile"
%%%

Run the packaged gateway and evaluator against local PostgreSQL 18, HAProxy and nginx from the checkout root.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link --print-out-paths .#checks.x86_64-linux.managed-cloud-profile
```

At `5966a2dd`, the client discarded a trigger reply after nginx logged HTTP 202. The supervisor refused promotion while the writer was live and again while the standby had received but not applied the commit. The listener returned 503 during the gateway outage. After handoff, the replacement gateway replayed run 1 through the same listener with the original database row intact. Changing `force` on the same trigger returned 409. The observed 0.763 seconds from first gateway shutdown to replay measures one local run.

At `813f4c61`, the check killed the sole poller with `SIGKILL` after the first scripted report, while both slots were charged. The gateway replayed the same trigger receipt and the evaluator sealed the report with no poller running. Both grants remained unchanged. Without a wake-up, the replacement poller released only the evaluation slot. The unavailable worker’s original build grant stayed pending and unconsumed.

Two pollers overlapped for a fresh request and the survivor handled a third. Each invocation produced one scripted evaluation report and released its evaluation slot. The same build slot stayed charged throughout. Hosted ingress and {bpref "database-failover-refinement"}[managed writer failover], live message delivery and worker settlement remain unverified.
