import HydraAuthorityLaws.Execution.BackendSubstitution
import HydraSystemLaws.Store.PublicationRefinement.Joint
import HydraCompletionPostgres.Store
import HydraCompletionPostgres.Promotion
import HydraSystemLaws.Execution.DatabaseFailover
import HydraSystemLaws.Execution.Promotion.SharedWriter
import HydraSystemLaws.Execution.Promotion.PartitionFence
import HydraSystemLaws.Queue.NamedRealizationConsumer.Dispatch
import HydraSystemLaws.Execution.ReplicatedController
import HydraCompletionPostgres.PromotionRoute
import HydraCompletionLaws.PromotionRoute
import HydraDocs.Deployment.Web
import HydraDocs.Deployment.Queue
import HydraDocs.Deployment.Workers
import HydraDocs.Deployment.Evaluators
import HydraDocs.Deployment.Placement
import HydraDocs.Deployment.Autoscaling
import VersoBlueprint
import VersoManual
import HydraCompletionPostgresLaws.Promotion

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

# Lean NixOS modules
%%%
tag := "lean-nixos-modules"
%%%

`nixos-modules/default.nix` exports declarative NixOS modules for each Lean control-plane service alongside the existing `reconciler` module (retained for backward compatibility) and the legacy Rust/Perl modules. Each role module provisions a dedicated system user and group, validates mutually exclusive non-store absolute `configFile` or `configFileCredential` paths (loaded via `LoadCredential`), applies `lib.mkDefault` systemd hardening, supports `startAtBoot`, and escapes `ExecStart` with `utils.escapeSystemdExecArgs`. PostgreSQL-capable roles also accept an optional non-store `pgServiceFileCredential` loaded as `pg_service.conf`.

:::table +header
* * Flake module
  * Option namespace
  * Default package
  * Command mode
* * `nixosModules.lean-gateway`
  * `services.hydra-lean-gateway`
  * `hydra-lean-runtime.components.hydra-web-gateway`
  * `serve` (`CONFIG PORT`, default `8089`, loopback) or `reconcile` (`--reconcile CONFIG`)
* * `nixosModules.lean-evaluator`
  * `services.hydra-lean-evaluator`
  * `hydra-evaluator-worker`
  * `sqlite` (`CONFIG HOST:PORT`) or `postgres` (`--serve-postgres CONFIG HOST:PORT`)
* * `nixosModules.lean-worker`
  * `services.hydra-lean-worker`
  * `hydra-managed-warm-worker-postgres`
  * `CONFIG` with `HYDRA_WORKER_INSTANCE` defaulting to `$INVOCATION_ID`
* * `nixosModules.lean-scheduler`
  * `services.hydra-lean-scheduler`
  * `hydra-scheduler-postgres`
  * `group`, `shared-group`, `warm`, or `host-group` (`reconcile-managed-host-group --once` timer)
* * `nixosModules.lean-evaluation-reconciler`
  * `services.hydra-lean-evaluation-reconciler`
  * `hydra-evaluation-reconciler-postgres`
  * `--poll-roster CONFIG`
* * `nixosModules.lean-warm-scaler`
  * `services.hydra-lean-warm-scaler`
  * `hydra-managed-warm-scaler-postgres`
  * `CONFIG` (restarts on uncertain result for fresh observation)
* * `nixosModules.lean-trigger-registry`
  * `services.hydra-lean-trigger-registry`
  * `hydra-trigger-registry`
  * `CONFIG HOST:PORT` (brackets IPv6 automatically)
* * `nixosModules.lean-build-ingress`
  * `services.hydra-lean-build-ingress`
  * `hydra-build-ingress`
  * `CONFIG 127.0.0.1:PORT` (SQLite-only loopback ingress)
* * `nixosModules.lean-fleet`
  * `services.hydra-lean-fleet`
  * Imports all eight role modules
  * Composes selected roles with shared `startAtBoot` and `pgServiceFileCredential` defaults
:::

Operators may override each role’s `package` option—for example, selecting `hydra-managed-warm-worker-postgres-local`, `hydra-trigger-registry-postgres`, or `hydra-trigger-registry-sqlite`. Grouped fleet templates in `examples/nixos-fleet/grouped/default.nix` accept one or more placements (`>= 1`).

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
  * Customize `examples/backend.yaml`. Match `evaluator.state` and pin one evaluator Pod to its host. Each {bpref "managed-local-nix-execution"}[builder] gets a Service and IPv4 EndpointSlice. Probe workers directly even when endpoints declare readiness.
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

`examples/workers.yaml` creates one ConfigMap, Recreate Deployment and Service per direct worker using the host daemon. A starts at one Pod and B at zero. Keep admission paused during {ref "warm-worker-deployment"}[setup]. Run queue, {ref "named-authority-deployment"}[authority listeners] and {bpref "warm-pool-controller"}[scaler] against one protected SQLite ledger.

Set `namedAuthority.warmPool` on each worker and `warmPool` on each authority listener. The chart requires explicit `workers[].config.namedAuthority.trustDirectSuccess`. The walkthrough overrides the example with `false`. Enable only if success covers all charged descendants and delegated builds. Select a {ref "headless-admission-deployment"}[CI entry point] separately.

### Run two Helm gateways with one fixed managed host

The fixed-host profile (`examples/managed-warm-helm/README.md`) uses `backend.yaml` for the external builder Service and `gateways.yaml` for two gateway Pods behind one Service. Provision managed Iets separately. One Linux host runs the systemd worker. The operator sets its desired state to `running` or `stopped`. This profile does not scale worker Pods.

Fence other writers and give `hydra-managed-warm-setup-postgres` three distinct fresh databases on one CloudNativePG writer for trigger registration, evaluator grants and managed work. The transactions commit separately. After uncertain or partial setup, keep all three histories offline for inspection. On success, protect the returned pins and use `examples/managed-warm-helm/render.jq` with the original setup and site settings to produce the gateway, reconciler, scheduler, host controller and worker configurations.

Preserve the execution directory, actuator journal and lock across controller replacement. On withdrawal, the {bpref "warm-pool-controller"}[host controller] suspends new grants and continues visiting charged work. Only an idle turn may withdraw the route and stop the worker.

`check.sh` passed on PostgreSQL with the interpreted installer. It checks refusal of database aliases and reuse after partial setup, and rejection of crossed pins by the renderer. The packaged installer and the lifecycle extension (`nixos-tests/kubernetes-managed-warm-lifecycle.py`) to the {ref "check-helm-managed-gateways"}[six-guest gateway test] await verification.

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

:::theorem "protected-authority-promotion-history" (parent := "authority-promotion") (lean := "Hydra.AuthorityPromotion.State.served_prefix_of_steps, Hydra.AuthorityPromotion.State.old_epoch_fenced, Hydra.AuthorityPromotion.terminal_read_survives")
A successor’s authoritative reads require an applied snapshot extending protected observations. Replacement excludes old-epoch appends and new authoritative reads. Repeated promotion preserves covered decisions, receipts, reports and seals. Receipt of a command alone can leave a standby reading pending.
:::

{bpref "persistent-terminal-visibility"}[Decision recovery] relates terminal reads to invocations and retries. A compacted or per-key backend can use {bpref "scoped-completion-substitution"}[exact entries and first receipts] at one cut. Establish client access, old-writer exclusion and legal write and cross-key histories separately.

:::theorem "authority-handoff-history" (parent := "authority-promotion") (uses := "protected-authority-promotion-history") (lean := "Hydra.AuthorityHandoff.State.refines, Hydra.AuthorityHandoff.State.cached_route_fenced, Hydra.AuthorityHandoff.State.authorized_reply_survives")
Withdrawal stops new route issuance. Cached or delayed routes can still authorize replies while admission drains. Closure protects the final cut and permanently excludes old commits and new reply authorization. Preauthorized replies can arrive later. Every later authoritative snapshot extends their protected prefix. Only successor publication changes epoch. Erasing admission yields a legal journal history. If each entry projects to zero or more legal steps, the interval between any two ordered prefixes of the snapshot does too.
:::

To coordinate promotion, reserve the route, fence the old writer, verify application of the final watermark on the same lineage and confirm activation. An endpoint can persist across epochs if watermark comparison implies journal prefix and the fence covers exposed observations.

:::definition "promotion-route-authority" (parent := "authority-promotion") (uses := "sqlite-promotion-route-refinement") (lean := "Hydra.Completion.PromotionRoute.Store")
One conditional authority per scope compares predecessor and watermark, then withholds the reserved route. Publication changes the view and records the first exact receipt atomically. An active route still requires writer admission. Unavailable authority yields no new routing observation.
:::

:::theorem "fenced-route-refinement" (parent := "authority-promotion") (uses := "authority-handoff-history, protected-authority-promotion-history") (lean := "Hydra.Completion.Promotion.Fence.denotesClose, Hydra.Completion.Promotion.VerifiedPromotion.denotesPublish, Hydra.Completion.Promotion.lineage_name_without_prefix")
The closing epoch’s verified applied cut defines the fence. Checked installation preserves its protected prefix and installs the observed candidate journal. Equal lineage names and increasing offsets can hide divergence. Verify the applied prefix, serialize closure with commits and reply authorization, and withhold candidate admission until publication.
:::

## Protect a shared writer or a partitioned service

Freeze the shared writer’s scope inventory and require exactly one matching request, fence and applied candidate observation per scope; an omitted scope can retain a valid route with a protected prefix missing on the candidate.

:::theorem "shared-writer-activation" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Promotion.SharedWriter.Plan.frozen, Hydra.Completion.Promotion.SharedWriter.activate_checked, Hydra.Completion.Promotion.SharedWriter.protected_read")
Retain a transfer identity, distinct source and target, and the complete route requests. Every prefix of mediated updates preserves this plan up to reordering. A changed plan cannot invoke promotion, even when its evidence omits the same scope. A successful check invokes the retained switch once per call. Each route has a matching standby observation for that pair and can promote its own covered journal.

For each route, assume its fence denotes closure at the expected epoch and protected cut. Interpret applied positions as prefixes on the verified lineage. From closure onward, the old epoch cannot commit or authorize new replies. With writer confirmation for that preparation, the route can publish independently and serve the applied snapshot. Every later authorized snapshot extends the protected read, even if delivery was delayed.
:::

:::proof "shared-writer-activation"
Induct over proposed changes. Compare the observed plan with the retained one and match each request to its unique preparation. Use the closed cut and applied prefix for that preparation. Follow the route from read authorization through closure, then use its verified activation to construct publication. Exclusion and prefix preservation hold on every continuation from closure.
:::

A supervisor cell fences earlier generations at takeover and permanently closes on consumption before sending a command; lost confirmation recovers pending routes from standby preparation without a second promotion. Each route requires its own closed gate cutoff, verified pins and ordered transaction replay on the verified lineage (checking `PromotionRoute.lean` and `PromotionPartitionFence.lean` fixtures against omitted scopes, altered cuts and substituted pins).

:::theorem "shared-writer-deployment-refinement" (parent := "deployment-refinement") (uses := "shared-writer-activation, destination-publication-authority, promotion-route-authority") (lean := "Hydra.Completion.Promotion.SharedWriter.Consumed.install, Hydra.Completion.Promotion.SharedWriter.Replay.publish, Hydra.Completion.Promotion.SharedWriter.extensible_scope_admitted")
Under the stated lock, incarnation-binding, and preparation-retention premises, consumed supervisor cells install the verified switch once (`Consumed.install`), publish independent routes from ordered replay covering each route's protected cut (`Replay.publish`), and freeze the retained inventory through activation while admitting extensible scopes on live writers participating in the membership freeze (`extensible_scope_admitted`).

The {ref "partition-fence-fixture"}[two-database fixture] exercises this aggregate reservation by projecting the request, fence, and applied position onto each database name and rejecting dropped scopes. Appending `--consumed-before-send` to `PostgresPartition.py` checks that a lost sender leaves the cell consumed without confirmation or `pg_promote`, keeping replacement coordinators pending.
:::

For partitioned writers, an independent acknowledgement authority freezes a cut covering prior authorizations and in-flight replies before promotion; a durable restart hold and process stop covering the pinned writer and all its backends permanently exclude cached commits and restarts under the supervisor.

:::theorem "partition-promotion-provider-refinement" (parent := "deployment-refinement") (uses := "fenced-route-refinement, database-failover-refinement") (lean := "Hydra.Completion.Promotion.PartitionFence.check_sound, Hydra.Completion.Promotion.PartitionFence.Supervisor.confirm_excludes_commits, Hydra.Completion.Promotion.PartitionFence.provider_promotion_refines")
When every authoritative read and write is durably gated, positions are validated against replayable off-writer data, and exclusion is bound to the exact incarnation across restarts, partition fence checks are sound (`check_sound`), supervisor confirmation excludes old commits (`Supervisor.confirm_excludes_commits`), and provider promotion refines the fenced route handoff while permanently fencing closed acknowledgement cuts against delayed replies (`provider_promotion_refines`).

The {ref "partition-fence-fixture"}[static pair] exercises this contract with a separate acknowledgement register and exclusive process supervisor: a paused postmaster keeps a pending route until shutdown finishes, the cached commit fails, and the supervisor keeps that writer stopped.
:::

Protecting a terminal read in the recoverable completion journal preserves the decision, winning operation, claimant, assignment and descriptor across promotion even after lost resolution replies; eligibility alone can lose an unprotected terminal read.

:::theorem "cooperative-completion-handoff" (parent := "deployment-refinement") (uses := "persistence-contract, sql-completion-refinement, fenced-route-refinement, authority-handoff-history") (lean := "Hydra.Persistence.Failover.publish, Hydra.Persistence.Failover.history, Hydra.Persistence.Failover.retry_after_exposure")
For a controlled transfer of one PostgreSQL completion authority, reserve, resolve and authoritative read have a common real-time history across the switch. The closed epoch cannot serve. The selected successor snapshot extends the protected one, and replay reconstructs both the earlier rows and the final rows. A terminal read exposes the decision even if its resolver never received an answer. Every answered read of that generation started strictly after exposure sees the same outcome. A matching retry confirms the commit and a changed outcome conflicts. If the generation remains pending, the retry commits.

Assume one scope and verified lineage. Bind each route and epoch to its actual writer. Protect each authorized snapshot before delivery, including dependencies on unanswered writes. Require an effective close, an applied cut on the selected replacement and the {bpref "sql-completion-refinement"}[decoded SQL conditions] on both sides. The provider must account for each transaction beyond the protected prefix with a distinct invocation, including old in-flight effects retained by the successor. The journal orders observations logically. A read need not create a WAL record.
:::

:::proof "cooperative-completion-handoff"
The cooperative transaction gate drains admitted transactions. The close commits before the provider samples and records its cutoff. Verify that the replacement has applied the exact marker and covers the protected history. Publication in the model denotes the point when the released candidate can serve. A privately staged endpoint remains closed. Receipt of WAL without replay is insufficient. A partition preventing cooperative close needs {bpref "partition-promotion-provider-refinement"}[independent exclusion and replay evidence].

Protection and fencing force the earlier snapshot to be a prefix. Account for the remaining entries from the corresponding replay state. Place each included operation’s serialization point inside its call. The first group’s starts precede or coincide with a boundary no later than the second group’s serialization points. Concatenating these orders respects disjoint calls while permitting delayed answers. Apply terminal stability through the remaining operations and compare the retry with the resulting generation. The {ref "check-promotion"}[handoff checks] distinguish an exposed decision from a pending sibling.
:::

Full-copy transfer and writer restart (`CompletionRestart.lean`) extend real-time ordering across reopening when every transaction carries its writer pin and invocation cut, while opt-in applied reads and local installation pins (`PostgresGate.lean`) guard against standby replay lag and misrouted database endpoints.

:::theorem "database-failover-refinement" (parent := "deployment-refinement") (uses := "persistence-contract, backend-refinement, recover-committed-completion, authority-handoff-history, fenced-route-refinement, sql-completion-refinement, cooperative-completion-handoff") (lean := "Hydra.Persistence.Failover.Transfer.writers, Hydra.Persistence.Failover.Transfer.history, Hydra.Persistence.Failover.Transfer.resolution_retry_cases")
Under the stated writer-pin, coverage, and durable-exclusion premises, checked failover transfers preserve distinct writer identity (`Transfer.writers`), serialize cuts across reopening (`Serial.cuts`), maintain a legal real-time history of reserve, resolve, and authoritative read by generation (`Transfer.history`), and classify interrupted resolution retries as commit-if-pending, match, or conflict without reverting exposed decisions to pending (`Transfer.resolution_retry_cases`).
:::

## PostgreSQL as one implementation

The Hydra module provisions only the default local PostgreSQL URL. Hosted PostgreSQL needs access and extensions. Evaluator and queue ownership requirements remain. See `nixos-modules/web-app.nix` and `nixos-modules/postgresql.nix` in [NixOS/hydra](https://github.com/NixOS/hydra).

RDS Multi-AZ instances use a synchronous standby across zones. After promotion reconnect through updated DNS to the writer. Standby visibility requires replay and a fresh snapshot beyond WAL flush. [RDS Multi-AZ instances](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZSingleStandby.html) [RDS failover and DNS](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZ.Failover.html) [PostgreSQL commit settings](https://www.postgresql.org/docs/18/runtime-config-wal.html#GUC-SYNCHRONOUS-COMMIT) [PostgreSQL hot standby](https://www.postgresql.org/docs/18/hot-standby.html)

### Direct PostgreSQL handoff

Authoritative transactions hold a share lock on the writer incarnation until completion; closing takes a conflicting lock, drains admitted transactions and commits an operation marker before sampling the WAL cutoff.

:::definition "postgres-routed-transaction" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Postgres.routedTransaction, Hydra.Completion.Postgres.Gate.admissionStatement")
Resolve a writer per call. Check its incarnation and lock admission inside the SQL transaction for reads and writes alike. A pending route or closed incarnation yields no result. Transactions execute through an injected pooled in-process `libpq` (`HydraSqlPostgresFfi`) `Transaction` and `ServiceTarget`, including large registry payloads.
:::

:::definition "postgres-route-authority" (parent := "authority-promotion") (uses := "promotion-route-authority") (lean := "Hydra.Completion.PromotionRoute.Postgres.openNamed, Hydra.Completion.PromotionRoute.Postgres.observeNamed")
Gateway and coordinator clients share a route authority. Each transaction verifies system identifier and database and rejects read replicas. Reservation and publication lock the scope and check full operation identity. Publication returns the first receipt after commit. The provider must preserve acknowledgements and one writer across covered failures independently of the data writer.
:::

:::theorem "postgres-route-provider-refinement" (parent := "deployment-refinement") (uses := "postgres-route-authority, fenced-route-refinement, sqlite-promotion-route-refinement") (lean := "Hydra.Completion.PromotionRoute.Decoded.run_ledger, Hydra.Completion.PromotionRoute.Decoded.postgres_handoff, Hydra.Completion.PromotionRoute.Postgres.completed_retry")
For one retained PostgreSQL route database, order decoded transactions by their commit or snapshot points within their call intervals. Each scope’s replies and recovered rows follow the sequential ledger. Across a covered route writer handoff the closed epoch loses admission. Every protected binding survives with its receipts and at least its former epoch and watermark. An exact retry of a protected reservation either sees the same withdrawal, predecessor and watermark or recovers the first publication receipt. A delayed reply still describes its original snapshot.

Assume complete transaction input and output, exact codecs and comparisons, the declared schema, faithful read-committed locks and statement effects, and no unrelated writes or trigger side effects. Require the provider to fence old route writers and apply the protected cut before serving from a replacement. That cut must cover every authorized snapshot and its dependencies, including writes whose own replies were lost. A system identifier and database name alone cannot distinguish two writable copies. Data writer fencing and replay require separate evidence.
:::

:::proof "postgres-route-provider-refinement"
Provisioning serializes on an advisory lock before the scope exists. Full byte comparisons distinguish colliding hashes. Reservation and publication lock the same scope row through commit and then consult the operation table under a fresh snapshot. Check the affected rows before returning. A skipped companion update could otherwise commit a receipt without publishing its route. The {ref "verification"}[fixture] suppresses each write and substitutes a changed field. A statement exception rolls back the transaction. A client failure after commit can hide the answer while preserving the write.

Use the lookup snapshot for a missing scope, since another call can provision it before the refusal returns. Use the joined snapshot for observation and the commit for locked changes. Order each call once, with strict time separation for disjoint calls. The route authority’s protected prefix extends through closure and replay. Induction on the remaining calls gives a legal extension for every bound scope. Apply reservation survival to its pending join and decode the named transaction’s completed tag with the retained receipt.
:::

:::definition "postgres-dedicated-gate" (parent := "authority-promotion") (uses := "postgres-routed-transaction") (lean := "Hydra.Completion.Postgres.Gate.provisionDedicated, Hydra.Completion.Postgres.Gate.dedicated, Hydra.Completion.Postgres.Promotion.provision")
Fresh direct provisioning binds one gate table to one scope. Repeating the command for an existing route can return its prior registration without inspecting the physical gate. A unique index on a constant excludes a second row, including inserts by earlier managers. The first direct close can install the index on an older table under a conflicting table lock if the only row admits the exact incumbent. A second scope or an unsealed prior close prevents this upgrade. The gate API keeps the scope row across writer changes. This requires a trusted schema owner, durable tables and a pinned database history.

Direct promotion (`Hydra.Completion.Postgres.Promotion`) additionally verifies system identifier, source timeline, dedicated index and applied close marker, checking direct-parent history after promotion and bounding coverage at the fork point while keeping admission closed until route publication.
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

Plain completion has a dedicated route adapter. Configure {ref "routed-realization-deployment"}[both gateway and worker] for {bpref "managed-worker-recovery"}[one gate] covering registration, recovery, capacity and completion. Evaluator journals and managed failover remain separate. [PostgreSQL timeline history](https://www.postgresql.org/docs/18/continuous-archiving.html#BACKUP-TIMELINES) [PostgreSQL row locks](https://www.postgresql.org/docs/18/explicit-locking.html#LOCKING-ROWS)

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
  * Reachable authority recovers trigger identity and invocation. Rebuild scan position from registrations. After writer change serve {bpref "typed-gateway-registration"}[retry and detail] from applied histories covering the registration. Latest can advance. Readiness alone cannot establish coverage.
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

{bpref "selection-registration-interface"}[Registered intents] survive before first grant. Each {bpref "recoverable-generation-runner"}[Lean sweep] reads one granted inventory, rechecks each dispatch and limits its own concurrency. Two sweeps can start the same assignment despite one {bpref "unit-reserved-completion-store"}[hold per grant]. Ensure one launch or adoption per hold or charge each distinct start. Policy integration and eventual service across controller loss remain open.

* *SQLite grant and scan recovery.* A fresh reservation records the pending dispatch at commit before any send; an ordered scan over held records (`NamedRealizationScope.lean`) retries after lost Bind, Start or Complete replies, while bounded keyset scan windows revisit every pending grant within `2m` pages (`m` keys) provided cursor revisions advance and markers round-trip.
* *PostgreSQL execution recovery.* On PostgreSQL (`NamedReconcile.lean`), execution visits verify the grant before and after preparation, bind slot zero, observe pending or active work, issue Start, and settle closed results under an accepted receipt and drain evidence; active observations after an unobserved Start wait without re-issuing Start.

:::theorem "recoverable-dispatch-refinement" (parent := "deployment-refinement") (uses := "recoverable-dispatch, replay-unacknowledged-delivery, authority-and-capacity, registered-worker-start") (lean := "Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.recover, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.first, Hydra.Controller.NamedRealizationConsumer.Dispatch.joint_transaction_and_eventual_dispatch")
Each successful claim records one authoritative transition incurring a dispatch obligation recoverable from durable state before first send (`Issued.recover`), preserving its initial winning assignment (`Issued.first`) and dispatch scope through retries including success before acknowledgment (`Issued.dispatch`). Under the stated authority availability, worker readiness, and fair retry premises, the joint SQL transaction commits grant, slot, and charge vector together and achieves eventual dispatch (`joint_transaction_and_eventual_dispatch`).
:::

### Fence stale publication attempts

The builder can send NARs directly to S3. Recover at each destination by checking derivation and output closures, retaining roots for the promised duration and reconciling logs and manifests. Immutable staging permits repeated transfers. See `subprojects/hydra-builder/src/state.rs` and `subprojects/hydra-queue-runner/src/state/uploader.rs` in [NixOS/hydra](https://github.com/NixOS/hydra).

Guard mutable publication with a conditional pointer update or a destination fence. Install the successor token before its assignment takes effect there. Validate and write atomically. Ledger updates alone cannot inform a destination, and a delayed request can outlive a controller precheck. [Burrows, The Chubby lock service, section 2.4](https://www.usenix.org/legacy/event/osdi06/tech/full_papers/burrows/burrows_html/index.html)

:::definition "destination-publication-authority" (parent := "deployment-refinement") (lean := "Hydra.Semantics.FencedCell.Cell, Hydra.Semantics.FencedCell.Cell.install, Hydra.Semantics.FencedCell.Cell.publish")
One destination stores an authorized epoch and visible value. Trusted installation advances the epoch monotonically. A publication updates the value only at the installed epoch.

A delayed same-epoch publication can overwrite a newer release. Monotone release order requires a release comparison at pointer update: publishing under an older epoch preserves destination state, an old assignment passing a precheck cannot overwrite after successor installation, and guarding name, history, installed epoch, incumbent and strict rank increase ensures delayed writes never regress the visible release.
:::

:::theorem "mutable-publication-refinement" (parent := "deployment-refinement") (uses := "destination-publication-authority, nix-store-interval") (lean := "Hydra.Store.MutablePublication.Change.Occurs.refines, Hydra.Store.MutablePublication.Commit.at_rename")
Consider one provisioned local name. Authenticate installers, publishers and release ranks. Require a single protected registry lock, stable paths and selector, unambiguous records and no rollback. Account for every installation and publication through successful rename, including an unlock failure or lost reply. Serialize those occurrences at rename. Each locked read must see the preceding head and each atomic rename must install the bytes staged by that call.

Each such rename contributes an ordered monotonic update (`StoreRetention.lean`). Installation takes the maximum epoch and preserves the entire incumbent. Publication checks the name and history, installed epoch, entire incumbent and strict rank increase for an occupied name. It replaces the release with the requested rank, retention reference and ordered roots. A positive return acknowledges that historical update even if an artifact became unusable before rename.

For usability, require the final query to describe the actual registrations and all direct references at one destination observation. Require acceptance of the verified objects at that same observation. Require active protection covering the roots from that observation to rename, preserving the exact registration and direct references of every protected object. At rename the selected roots are usable exactly when every object reachable in the captured graph is still accepted. This is also the exact condition for transfer of that graph.
:::

:::proof "mutable-publication-refinement"
Factor the finalizer out of both adapter calls. A successful return includes the prefix through rename. Invert that prefix independently of unlock. Publication checks the exact active binding and registered roots under the same lock as comparison, capture and replacement. Apply the {bpref "nix-store-interval"}[protection law] to the final query and the rename view. The reachable sets agree, so usability requires acceptance of the entire recorded closure. Acceptance suffices by transfer.

In `StoreRetention.lean`, a mock provider snapshots the last metadata reply, drops a direct dependency and observes the old head before returning the snapshot. The pointer advances. The root still names that dependency, but fresh capture fails until the missing registration returns.

No deployed jobset service uses this pointer. {bpref "native-http-historical-publication"}[Native publication] records a retained reference for a request and generation. Its {bpref "publication-acknowledgment-refinement"}[publication evidence] has a separate interpretation. Service integration would need to establish the authority, history and store premises above. Replacing the lock directory can defeat exclusion even with exact handles. Crash durability and availability throughout later serving require separate guarantees.
:::

### Check the combined recovery argument

:::theorem "replicated-controller-refinement" (parent := "deployment-refinement") (uses := "guarded-outcome-refinement, recoverable-dispatch-refinement, completion-session-refinement, mutable-publication-refinement") (lean := "Hydra.Store.MutablePublication.Installed.fences, Hydra.Controller.Replicated.safety_refinement, Hydra.Controller.Replicated.progress_under_failover")
Under the stated scope, authority, destination-fencing, and failover premises, replicated controllers refine legal request histories and destination observations (`safety_refinement`): installed epochs fence stale publications and delayed updates never regress visible releases (`Installed.fences`, `Update.delayed`), and under available authorities, destinations, reconnection, and fair retry or polling, outstanding work progresses across failover (`progress_under_failover`).
:::

:::proof "replicated-controller-refinement" (uses := "destination-publication-authority, guarded-completion-preserves-decisions")
`Hydra.Store.MutablePublication.Installed.fences` enforces monotonic destination fencing against stale and delayed writes. `Hydra.Controller.Replicated.safety_refinement` combines these destination guards with guarded completion preservation across replicas and replacements, and `progress_under_failover` derives progress under the stated availability and fair-retry assumptions.
:::

:::table +header
* * Fixture
  * Evidence
* * Completion VM
  * Recover SQLite or PostgreSQL decisions after commit before reply. Two {bpref "sql-completion-adapters"}[PostgreSQL controllers] contend for one grant. Resolution first fixes the decision. Replacement first makes the report stale.
* * gRPC restart
  * A fresh server on the same PostgreSQL writer recovers {bpref "sql-completion-adapters"}[receipt and dispatch] after lost grant reply.
* * {bpref "sqlite-promotion-route-refinement"}[SQLite routing]
  * Check restricted-role fencing across old-writer restart. {bpref "postgres-dedicated-gate"}[Direct handoff] exercises an in-flight commit, received but unapplied cutoff, closed candidate before publication and cached-route refusal after restart. Lost coordinator access can leave the route pending while the old writer stays up.
:::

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

Keep the {bpref "remote-jobset-registration-recovery"}[Lean pollers] in `examples/managed-cloud`. A trigger can commit just before a sender fails. A later scan must recover it even if no message arrives. The example selects none of these optional services.

:::table +header
* * Candidate
  * Guarantee and limit
  * Possible role
* * Amazon SQS
  * [Standard delivery](https://docs.aws.amazon.com/AWSSimpleQueueService/latest/SQSDeveloperGuide/standard-queues.html) is at least once and can reorder messages. [FIFO send deduplication](https://docs.aws.amazon.com/AWSSimpleQueueService/latest/SQSDeveloperGuide/FIFO-queues-exactly-once-processing.html) lasts five minutes. [Visibility and retention](https://docs.aws.amazon.com/AWSSimpleQueueService/latest/SQSDeveloperGuide/quotas-messages.html) have respective maxima of 12 hours and 14 days.
  * Signal a scope to rescan. Recheck the current generation before acting. Visibility expiry permits redelivery while a build still holds its slot. Preserve the {bpref "recoverable-dispatch-refinement"}[dispatch obligation] independently.
* * Lambda with SQS
  * The [event source mapping](https://docs.aws.amazon.com/lambda/latest/dg/with-sqs.html) invokes a batch synchronously. By default, failure can repeat the whole batch. [Partial responses](https://docs.aws.amazon.com/lambda/latest/dg/services-sqs-errorhandling.html) narrow retries. The [function timeout](https://docs.aws.amazon.com/lambda/latest/dg/configuration-timeout.html) tops out at 30 minutes for ordinary functions and 90 minutes for SQS mappings on Managed Instances.
  * Use a bounded, idempotent handler to request a rescan. Batch success lets Lambda delete messages. A {bpref "notification-backend-refinement"}[subscriber receipt] still requires the exact occurrence and inbox binding.
* * Step Functions
  * [Standard workflows](https://docs.aws.amazon.com/step-functions/latest/dg/choosing-workflow-type.html) run up to one year with up to 90 days of history after completion. The exactly-once workflow model allows explicit task retries. Express runs up to five minutes, at least once asynchronously or at most once synchronously.
  * Use Standard to supervise a callback or retry. [Standard start retries](https://docs.aws.amazon.com/step-functions/latest/apireference/API_StartExecution.html) recover a running execution with the same name and input. Express starts lack this guarantee. Preserve Hydra’s original operation across retries. For an aborted `.sync` task, [job cancellation](https://docs.aws.amazon.com/step-functions/latest/dg/connect-to-resource.html) is best effort. Require {bpref "worker-execution-refinement"}[quiescence] before releasing a launched build’s capacity.
:::

## Check local recovery of the managed-cloud profile
%%%
tag := "managed-cloud-profile"
%%%

Run the packaged gateway and evaluator against local PostgreSQL, HAProxy and nginx from the checkout root.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link --print-out-paths .#checks.x86_64-linux.managed-cloud-profile
```

In this fixture, the client discarded a trigger reply after nginx logged HTTP 202. The supervisor refused promotion while the writer was live and again while the standby had received but not applied the commit. The listener returned 503 during the gateway outage. After handoff, the replacement gateway replayed run 1 through the same listener with the original database row intact. Changing `force` on the same trigger returned 409. The observed 0.763 seconds from first gateway shutdown to replay measures one local run.

In another check, killing the sole poller with `SIGKILL` after the first scripted report left both slots charged. The gateway replayed the same trigger receipt and the evaluator sealed the report with no poller running. Both grants remained unchanged. Without a wake-up, the replacement poller released only the evaluation slot. The unavailable worker’s original build grant stayed pending and unconsumed.

Two pollers overlapped for a fresh request and the survivor handled a third. Each invocation produced one scripted evaluation report and released its evaluation slot. The same build slot stayed charged throughout. Hosted ingress and {bpref "database-failover-refinement"}[managed writer failover], live message delivery and worker settlement remain unverified.

## Operational diagnostics and offline observation

*Patroni replay guard.* In automatic failover setups, `hydra-registry-replay` samples `pg_is_in_recovery()`, `pg_is_wal_replay_paused()`, `pg_last_wal_replay_lsn()`, `pg_last_wal_receive_lsn()`, and their conjunction in a single SQL query before promotion. On refusal, stderr logs all four fields (`in_recovery`, `wal_replay_paused`, `replay_lsn`, `receive_lsn`). When diagnosing a partial WAL tail refusal after an abrupt writer crash, inspect whether replay is paused or still trailing `receive_lsn`; never weaken provider fencing or disable `synchronous_mode_strict` to bypass the guard.

*Deterministic parallel Iets reports.* Run `hydra-iets` with `--deterministic-reports` and `--stats-file PATH` when comparing evaluation report prefixes or measuring parallel evaluation throughput. Deterministic mode preserves reproducible report ordering across parallel worker tasks without altering derivation semantics.

*Concurrent historical reads and offline evaluator fallback.* Live historical gateway GETs tolerate in-flight ticketed transfers and concurrent assignment `0 -> 1` takeovers without returning HTTP 500. When the evaluator journal process is offline after an evaluation has durably settled (or after an immutable `successor_selection` ticket has recorded a completed terminal seal and delivery receipt), the gateway's `settledEvaluation` fallback reports `evaluation.status` directly from the authoritative evaluator ledger. A completed child realization alone never implies evaluation settlement: while the evaluator ledger remains `pending` without a terminal seal, `evaluation.status` stays `pending`. On backend errors or correlation mismatches, HTTP dispatch logs safe command metadata without exposing SQL text, tokens, or secrets.
