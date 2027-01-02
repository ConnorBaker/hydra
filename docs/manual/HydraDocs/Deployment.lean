import HydraQueue.Installation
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

## Provision a grouped installation
%%%
tag := "grouped-installation-deployment"
%%%

Use `hydra-fleet-initialize` with an original deployment plan and private state directory. `initialize` is for a fresh installation. `prepare` stops at the verified first lane. `resume` can advance a verified prefix but cannot repeat a dispatched writer. `recover` reads a verified prefix or the completed installation. `resume` can persist an authenticated missing reply, then stops before the next step. `restart` reads the sealed installation on its original actor; `replace` checks a separately authenticated fence for a different actor. These actions check installation identity, never execution authority or progress. Before activation require an independent progress floor, current observation, and exclusion of older writers. Use the same revision of `lib.groupedPostgres`, the controller and worker images and `nixosModules.grouped-fleet`. See `deploy/grouped/README.md` for split-login installs, release boundaries and recovery.

The {bpref "grouped-installation-decisions"}[issuance decisions] and {bpref "grouped-installation-recovery"}[recovery decisions] assume serialized administration, a trusted local record that survives interruption, independent checks of live history, and trustworthy observations of actor identity and quiescence. A matching hostname, Kubernetes release or PostgreSQL database name does not supply these premises. The filesystem, application adapters and external fencing remain correspondence obligations.

# Kubernetes and Helm
%%%
tag := "helm-overview-deployment"
%%%

Install backend then web for browser jobsets. The {ref "warm-worker-deployment"}[direct worker pool] uses a separate release with external queue, authority and scaler.

For {ref "grouped-installation-deployment"}[grouped installations], `deploy/helm/hydra-grouped` installs named service releases from the checked Nix workload configuration. Use separate releases for network resources and autoscalers. Never let Helm rerun setup, replace a producing evaluator or change a worker replica count. The operator retains the original worker Deployment identities separately from the scaler.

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
  * Customize `examples/backend.yaml`. Match `evaluator.state` and pin one evaluator Pod to its host. Each {bpref "managed-worker-recovery"}[builder] gets a Service and IPv4 EndpointSlice. Probe workers directly even when endpoints declare readiness.
* * 5. `hydra-web`
  * In `examples/web.yaml` match assigned ClusterIPs, ports, authorities, arguments and profiles. For a {ref "split-system-map"}[separate evaluator], set the lane’s complete `evaluatorRoute` and keep retries on the same journal. Each jobset has a hostname, Service and HTTPRoute. Each frontend pairs Perl with the Lean gateway.
* * 6. Admission
  * After schema creation allocate disjoint invocation ranges to registries sharing a journal. Never reset on restart. Listener `invocationRanges` cannot set these PostgreSQL sequences. Require a programmed Gateway, `Accepted` and `ResolvedRefs` on routes, then point hostnames at the Gateway before opening submissions.
:::

Only the primary starts by default. The failover test scales replicas and changes Service selectors explicitly. For `web.concurrent=true` verify both frontend rollouts on separate hosts. Use synthetic data with the test’s logging proxies. Neither mode autoscales or adds builder capacity.

Keep one writer per SQLite evaluator journal. The backend example requests one evaluator replica with `Recreate` to avoid overlap during managed rollouts. Allow for downtime and fence stale writers independently. To scale evaluation, provision separate authorities and journals. Tests preserve the original journal disk. PostgreSQL trigger recovery alone cannot restore reports after {bpref "deployed-multi-service-conformance"}[host loss].

For a fresh release, `examples/evaluator-postgres.yaml` runs two evaluator Pods on separate hosts behind one Service. Supply a Secret with `evaluator.json` and `pg_service.conf` for the same {ref "journal-provisioning"}[provisioned journal]. The chart uses `--serve-postgres` and Pod-local temporary storage. Prepare the same host store closures and daemon access on every eligible node. This profile covers direct evaluation. The offline render check cannot establish cluster failover or recovery of a lost producer.

For managed evaluation on two systemd hosts, use `examples/evaluator-managed.yaml` for the shared Service and EndpointSlice. Both listeners use one protected PostgreSQL journal. Each host keeps its own capture directory for its transient process supervision. Verify each listener against the journal before enabling its address. The operator updates readiness in this profile. Replacing a lost producer requires a separate recovery or successor decision.

## Configure a worker release

`examples/workers.yaml` creates one ConfigMap, Recreate Deployment and Service per direct worker using the host daemon. A starts at one Pod and B at zero. Keep admission paused during {ref "warm-worker-deployment"}[setup]. Run queue, {ref "named-authority-deployment"}[authority listeners] and {bpref "warm-pool-controller"}[scaler] against one protected SQLite ledger.

Set `namedAuthority.warmPool` on each worker and `warmPool` on each authority listener. The chart requires explicit `workers[].config.namedAuthority.trustDirectSuccess`. The walkthrough overrides the example with `false`. Enable only if success covers all charged descendants and delegated builds. Select a {ref "headless-admission-deployment"}[CI entry point] separately.

For grouped managed Pods, `deploy/helm/hydra/examples/managed-warm-publication.yaml` opts into signed private cache publication. Verify the saved bootstrap render against the approved placement plan and setup receipt with `deploy/helm/verify-workers.py`. Create only missing objects; the scaler owns live replicas. Pin actual Deployment UIDs separately and test cold recovery using a read-only cache identity.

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
  * Preserve {bpref "recover-committed-completion"}[committed decisions] through covered failures. After reply loss query the generation or retry identical operation and payload. Conflict preserves the decision. Two controllers seeing pending cannot acknowledge conflicting {bpref "request-resolution"}[decisions].
* * Capacity
  * Separate pools can each grant their last slot. If both grants consume one {bpref "worker-execution-authority"}[shared slot], they violate its limit even for independent requests.
* * Evaluation and execution
  * Replay reports per invocation against its input snapshot. Independent attempts may realize the same derivation. Reuse must satisfy freshness, trust, cost and attempt attribution.
* * Destination
  * Immutable replicas may differ. Establish usability at the requested destination. Coordinate changes to the shared release pointer.
* * {bpref "notification-inventory-reconciliation"}[Notification]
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

:::definition "grouped-installation-evidence" (parent := "deployment-refinement") (lean := "Hydra.GroupedInstallation.Mode, Hydra.GroupedInstallation.Step, Hydra.GroupedInstallation.Evidence, Hydra.GroupedInstallation.decide")
For a named step distinguish unused, intent only, authenticated receipt, completed roster and invalid history. An orphan reply or a seal without its receipt cannot authorize recovery. A matching live observation is independent: it cannot replace an absent roster seal. A fence concerns the prior actor; it is not a positive route challenge.
:::

:::theorem "grouped-installation-decisions" (parent := "deployment-refinement") (uses := "grouped-installation-evidence") (lean := "Hydra.GroupedInstallation.issue_iff, Hydra.GroupedInstallation.resume_after_publication, Hydra.GroupedInstallation.no_replay, Hydra.GroupedInstallation.ambiguous")
Only the original installer can issue a fresh, unstarted step of the same current installation during initialization or resumption. Retaining the pre-dispatch intent excludes a second issue. With a retained intent but no receipt, the decision can only request reconciliation or refuse; after an authorized issue, resumption reads the receipt only with current evidence.
:::

:::theorem "grouped-installation-recovery" (parent := "deployment-refinement") (uses := "grouped-installation-evidence") (lean := "Hydra.GroupedInstallation.no_substitution, Hydra.GroupedInstallation.restart_only_reads, Hydra.GroupedInstallation.replacement_fenced, Hydra.GroupedInstallation.recover_read_only")
A changed identity is refused. An accepted restart reads a completed installation on its original actor. Recovery may read, request reconciliation or refuse, but cannot issue a writer. An accepted replacement restores on a different actor and requires evidence that the original actor is quiescent.
:::

:::group "authority-promotion"
Authority promotion
:::

:::theorem "protected-authority-promotion-history" (parent := "authority-promotion") (lean := "Hydra.AuthorityPromotion.State.served_prefix_of_steps, Hydra.AuthorityPromotion.State.old_epoch_fenced, Hydra.AuthorityHandoff.State.authorized_reply_survives")
Successors serve only applied snapshots extending protected observations while excluding old-epoch appends and new authorizations; closure permanently fences old commits while preserving preauthorized replies and covered decisions, receipts, reports, and seals.
:::

:::definition "promotion-route-authority" (parent := "authority-promotion") (lean := "Hydra.Completion.PromotionRoute.Store, Hydra.Completion.Postgres.routedTransaction, Hydra.Completion.Postgres.Gate.dedicated")
Per-scope route authorities compare predecessor and watermark before withholding the route and atomically publishing the next view and receipt; routed PostgreSQL transactions share-lock the writer incarnation inside each read/write transaction against a dedicated single-row gate index.
:::

:::theorem "fenced-route-refinement" (parent := "authority-promotion") (uses := "protected-authority-promotion-history, promotion-route-authority") (lean := "Hydra.Completion.Promotion.Fence.denotesClose, Hydra.Completion.Promotion.VerifiedPromotion.denotesPublish, Hydra.Completion.Promotion.lineage_name_without_prefix")
The closing epoch’s verified applied cut defines the fence; checked installation preserves its protected prefix, whereas equal lineage names and increasing offsets alone can hide divergence.
:::

:::theorem "shared-writer-deployment-refinement" (parent := "deployment-refinement") (uses := "fenced-route-refinement, destination-publication-authority") (lean := "Hydra.Completion.Promotion.SharedWriter.activate_checked, Hydra.Completion.Promotion.SharedWriter.Consumed.install, Hydra.Completion.Promotion.SharedWriter.extensible_scope_admitted, Hydra.Completion.Promotion.SharedWriter.Replay.protected_services")
Shared-writer activation freezes the scope inventory and installs the verified switch once per consumed supervisor cell, publishing independent routes from ordered replay covering each route’s protected cut while admitting extensible scopes participating in the membership freeze.
:::

:::theorem "partition-promotion-provider-refinement" (parent := "deployment-refinement") (uses := "fenced-route-refinement, database-failover-refinement") (lean := "Hydra.Completion.Promotion.PartitionFence.check_sound, Hydra.Completion.Promotion.PartitionFence.Supervisor.confirm_excludes_commits, Hydra.Completion.Promotion.PartitionFence.provider_promotion_refines")
Partition fence checks bind off-writer acknowledgement cuts and exclusive supervisor stops to the exact writer incarnation, excluding old commits and fencing closed cuts against delayed replies.
:::

:::theorem "database-failover-refinement" (parent := "deployment-refinement") (uses := "persistence-contract, sql-completion-refinement, fenced-route-refinement") (lean := "Hydra.Persistence.Failover.Transfer.writersAt, Hydra.Persistence.Failover.Transfer.historyAt, Hydra.Persistence.Failover.Transfer.Recovered.resolutions")
A checked transfer fixes the original and replacement writers. Given the independent invocation cuts, their disjointness and order, and a complete draining source, one recovered successor explains both cohorts of reserve, resolve and read. Its protected log accounts for all their effects and classifies retries without reverting exposed decisions to pending. Its physical writer may have a longer history. Equality of final images alone does not supply the cuts.
:::

:::theorem "postgres-route-provider-refinement" (parent := "deployment-refinement") (uses := "promotion-route-authority, fenced-route-refinement, sqlite-promotion-route-refinement") (lean := "Hydra.Completion.PromotionRoute.Decoded.postgres_handoff, Hydra.Completion.PromotionRoute.Postgres.completed_retry, Hydra.Completion.Postgres.Promotion.fencedPromotionAdmissible_eq_true_iff")
Decoded PostgreSQL route transactions linearize to the sequential ledger, fencing closed epochs while preserving protected bindings, receipts, and exact retries; non-cooperative promotion is admissible iff valid fence evidence accompanies a complete unpaused WAL tail (`replayLsn = receiveLsn`).
:::

# Replicated controllers
%%%
tag := "replicated-controllers-deployment"
%%%

:::theorem "recoverable-dispatch-refinement" (parent := "deployment-refinement") (uses := "recoverable-dispatch, worker-settlement-quiescence, sqlite-held-service") (lean := "Hydra.GrantProposal.Recorded.Issued.recover, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.first, Hydra.Controller.NamedRealizationConsumer.Service.path_to_sample, Hydra.Controller.HeldService.realization")
A fresh grant installs pending dispatch at commit, without requiring a send. Exact replay preserves its receipt even after supersession. A stable, exact cold inventory locates the first page containing its still-held, in-range row. On one reachable, ordered ledger history with opened clients, a ready row current at the sample yields a dispatch attempt. A fair maximal execution with authentic scans, a winning window retaining eligibility through misses if work stays pending, and service at each reached visit’s ledger cut yields a confirmed visit. Atomic recording of the grant, slot and charges is a provider obligation; fairness alone does not establish service. These implications are separate. To compose them, start the ordered history at the issuance post-state and supply the same row, scan and clients, with adjacent cuts at the watch cursor. A pending sample cannot follow a confirmed terminal decision for that assignment. The sampled attempt can fail and need not be the confirmed visit.
:::

:::definition "destination-publication-authority" (parent := "deployment-refinement") (lean := "Hydra.Semantics.FencedCell.Cell, Hydra.Semantics.FencedCell.Cell.install, Hydra.Semantics.FencedCell.Cell.publish, Hydra.Fencing.Update.apply")
The cell stores the installed epoch and visible value. `install` never lowers the epoch. `publish` checks only the epoch: at epoch 3 it can replace rank 2 by rank 1. Release publication uses `Update.apply` with the additional name, history, incumbent and rank comparisons.
:::

:::theorem "guarded-release-order" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Semantics.FencedCell.Cell.install_eq, Hydra.Fencing.Update.accept_iff, Hydra.Fencing.Update.committed, Hydra.Fencing.Update.delayed")
An accepted update compares the exact destination, installed epoch and incumbent. It advances the rank of a present release and invalidates that incumbent comparison. After any permitted cell history, applying a delayed update either leaves the cell unchanged or strictly improves the currently visible release, if present. This is not evidence that the release is still usable.
:::

:::theorem "replicated-controller-refinement" (parent := "deployment-refinement") (uses := "guarded-outcome-refinement, recoverable-dispatch-refinement, recover-committed-completion, guarded-release-order, database-failover-refinement, backend-response") (lean := "Hydra.Controller.Replicated.safety_refinement, Hydra.Controller.Replicated.progress_under_failover")
Under the scope, authority and destination-fencing premises, replicated controllers refine legal request histories and destination observations (`safety_refinement`). Given a matching controller execution from the recovered state and a related specification start, `progress_under_failover` gives a matching infinite execution and an answer for the initially pending obligation on those same labels. It requires the response laws and recurring opportunities in the absence of an answer.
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

Keep the {bpref "native-trigger-registry"}[Lean pollers] in `examples/managed-cloud`. A trigger can commit just before a sender fails. A later scan must recover it even if no message arrives. The example selects none of these optional services.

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
  * Use Standard to supervise a callback or retry. [Standard start retries](https://docs.aws.amazon.com/step-functions/latest/apireference/API_StartExecution.html) recover a running execution with the same name and input. Express starts lack this guarantee. Preserve Hydra’s original operation across retries. For an aborted `.sync` task, [job cancellation](https://docs.aws.amazon.com/step-functions/latest/dg/connect-to-resource.html) is best effort. Require {bpref "worker-settlement-quiescence"}[quiescence] before releasing a launched build’s capacity.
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
