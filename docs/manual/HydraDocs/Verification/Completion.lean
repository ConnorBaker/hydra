import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Durable completion" =>

:::table +header
* * Fixture / Check
  * Injected fault
  * Checked invariant
  * Open assumptions
* * `completion-history` (SQLite & PostgreSQL)
  * Kill controller between commit and reply; two contending controllers on one row
  * Fresh process recovers committed decision, exact grant receipt, and pending dispatch; stale claimant/assignment rejected; generation isolation preserved
  * Single protected writer history; promotion separate
* * Scoped dispatch discovery
  * Crash after grant; replay superseded receipt; non-ASCII/NUL descriptors
  * Enumerates live pending generations once each; excludes terminal/ungranted; superseded replay preserves current dispatches
  * Dispatch progress and failover separate
:::

# PostgreSQL promotion after synchronous flush
%%%
tag := "check-promotion"
%%%

Verifies cooperative route handoff and dedicated gate closure across PostgreSQL synchronous standby promotion: in-flight commits drain before the close marker commits, candidate replay must cover the protected WAL cutoff before publication, and cached old-writer routes fail after restart.

# Independent fencing after SQL endpoint loss
%%%
tag := "partition-fence-fixture"
%%%

`PostgresPartition.py` exercises noncooperative failover with a separate acknowledgement register and exclusive process supervisor: a paused postmaster keeps the route pending until shutdown finishes, cached commits fail, and `--consumed-before-send` leaves a lost sender's supervisor cell consumed without triggering `pg_promote`.

# Integrated Kubernetes failure checks
%%%
tag := "kubernetes-failure-checks"
%%%

`nixos-tests/kubernetes-hydra.nix` tests multi-host failover across two Envoy controllers, two proxies, and PostgreSQL:

:::table +header
* * Scenario
  * Injected fault
  * Checked invariant
  * Open assumptions
* * Chart, builders & DB
  * Isolated component startup/restart
  * Services recover routing and state cleanly
  * Single-cluster test network
* * Writer loss with descendant capacity
  * Terminate active writer while descendant holds slot
  * Slot and decision survive failover; old writer fenced
  * Cooperative/exclusive DB failover
* * {ref "check-split-evaluators"}[Split evaluators] / signed input cache
  * Lose evaluator or signed input cache
  * Accepted reports remain valid; missing input blocks new uncached realization
  * Immutable store paths
* * {ref "check-concurrent-gateways"}[Concurrent gateways] / frontend+writer loss
  * Concurrent triggers; lose replying frontend and writer simultaneously
  * Peer renews Envoy Lease; retried trigger returns original request and assignment
  * Remaining eligible node capacity
:::

## Lose the evaluator or active builder
%%%
tag := "check-split-evaluators"
%%%

Losing one evaluator or active builder preserves already-committed journal prefixes and prevents duplicate assignment on replacement; pending evaluations resume from their retained checkpoint.

## Retry through concurrent gateways
%%%
tag := "check-concurrent-gateways"
%%%

Concurrent HTTP gateways submitting identical trigger identities against one PostgreSQL registry serialize to a single invocation; retries return the original handle and replay status.

# Scaling and reusing realization workers
%%%
tag := "warm-worker-checks"
%%%

`nixos-tests/kubernetes-warm-pool.nix` and companion Helm fixtures exercise epoch-fenced scaling, Pod rebind, pressure telemetry, and transfer safety.

:::table +header
* * Check
  * Injected fault
  * Checked invariant
  * Open assumptions
* * Scaler lanes & Pod readiness
  * Simulated provider lag; Pod replacement with/without active build
  * Independent lanes respect baseline and holds; charged slot survives Pod rebind; `resourceVersion` fences delayed zero-replica writes
  * Exclusive Deployment UID and accurate Ready signal
* * {ref "check-postgres-cold-jobset"}[Cold PG jobset] & {ref "check-postgres-cold-jobset-election"}[election]
  * Open PG evaluation; replace elected scaler during stock Pod build
  * Builds from open report stream; replacement respects `scalerElection` without disrupting active build
  * Protected writer lineage
* * {ref "check-postgres-cold-jobset-promotion"}[PG writer promotion]
  * Promote managed writer while stock Pod builds
  * In-flight build completes and settles under surviving epoch; old writer fenced
  * Verified WAL cutoff and route update
* * {ref "check-helm-worker-withdrawal"}[Worker withdrawal] & {ref "check-helm-managed-host"}[managed host]
  * Drain active build then withdraw; route managed host worker through Helm Service
  * Unconfirmed live worker never reopens; withdrawal waits for drained quiescence
  * Authenticated Service endpoints
* * {ref "check-helm-managed-staging-promotion"}[Staging promotion]
  * Promote staged DB while managed host holds lease
  * Lease and staged input pins survive promotion without rearming Start
  * Single lock identity per host
* * {ref "check-helm-managed-gateways"}[Gateways] / {ref "check-helm-managed-gateways-writer-loss"}[writer loss]
  * Restart gateways; lose writer under managed Helm deployment
  * Trigger replay and historical reads recover against promoted writer
  * Available route authority
* * {ref "check-helm-managed-coordinators"}[Coordinators] / {ref "check-helm-managed-coordinators-node-loss"}[node loss]
  * Lose coordinator node during active dispatch
  * Surviving coordinator recovers pending grants without duplicate launch
  * Healthy remaining cluster quorum
* * {ref "warm-pressure-checks"}[Pressure] / {ref "warm-jobset-checks"}[jobsets] / {ref "warm-transfer-checks"}[transfers] / {ref "check-pod-timing"}[Pod timing]
  * Stale baseline relay; burst jobsets; interrupted transfer; cold Pod startup
  * Consumed elapsed watermark prevents replay; burst activates standby; transfers verify closures; Pod timing bounds stay advisory
  * Monotonic telemetry clock
:::

## Build from an open PostgreSQL evaluation
%%%
tag := "check-postgres-cold-jobset"
%%%

Dispatches realization work from an open PostgreSQL report stream before terminal seal, verifying exact registration attribution and completion recovery.

## Replace an elected scaler while a stock Pod is building
%%%
tag := "check-postgres-cold-jobset-election"
%%%

Replaces the elected scaler mid-build; the successor takes over via lease election without interrupting the live Pod build or double-opening its gate.

## Promote the managed writer during a stock Pod build
%%%
tag := "check-postgres-cold-jobset-promotion"
%%%

Promotes the managed PostgreSQL writer during an active stock Pod build, confirming old-writer fencing and clean completion settlement on the successor.

## Withdraw a worker after draining its active build
%%%
tag := "check-helm-worker-withdrawal"
%%%

Drains an active managed Helm worker, confirms whole-attempt quiescence, and verifies the worker is withdrawn without prematurely releasing held charges.

## Route a managed host worker through a Helm Service
%%%
tag := "check-helm-managed-host"
%%%

Routes a managed host-based worker through a Helm Service with challenge-verified `RouteCheck` before advertising and accepting dispatches.

## Managed staging promotion
%%%
tag := "check-helm-managed-staging-promotion"
%%%

Promotes the database under managed staging while retaining pinned inputs and preventing rearmed Start after lease handoff.

## Managed Helm gateways
%%%
tag := "check-helm-managed-gateways"
%%%

Exercises concurrent gateway discovery and replay against managed Helm warm-pool services.

## Managed Helm gateways writer loss
%%%
tag := "check-helm-managed-gateways-writer-loss"
%%%

Drops the PostgreSQL writer under managed Helm gateways and verifies trigger replay and run history survival after promotion.

## Managed Helm coordinators
%%%
tag := "check-helm-managed-coordinators"
%%%

Runs redundant managed Helm coordinators sharing one PostgreSQL route and completion authority.

## Managed Helm coordinators node loss
%%%
tag := "check-helm-managed-coordinators-node-loss"
%%%

Drops the coordinator node mid-dispatch and verifies surviving coordinator takeover without duplicate worker launch.

## Warm pressure checks
%%%
tag := "warm-pressure-checks"
%%%

Verifies atomic `Baseline.Relay` publication and elapsed-watermark deduplication trigger warm standby activation only for fresh above-threshold rates.

## Warm jobset checks
%%%
tag := "warm-jobset-checks"
%%%

Runs end-to-end jobset evaluation and realization through autoscaled warm pool workers across zero-to-one and steady-state turns.

## Warm transfer checks
%%%
tag := "warm-transfer-checks"
%%%

Verifies input staging, signed closure transfer, and cleanup retry semantics across warm worker restarts and cache loss.

## Pod timing checks
%%%
tag := "check-pod-timing"
%%%

Records cold Pod startup and readiness timings under the cluster fixture; timings remain advisory observations, not safety premises.
