import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Durable completion" =>

:::table +header
* * Fixture / Check
  * Injected fault
  * Checked invariant
* * `completion-history` (SQLite & PG)
  * Kill between commit and reply; contending controllers
  * Recovers decision, grant receipt, and pending dispatch; rejects stale claimant/assignment
* * Scoped dispatch discovery
  * Crash after grant; superseded replay; non-ASCII descriptors
  * Enumerates live pending generations once; excludes terminal/ungranted
:::

# PostgreSQL promotion after synchronous flush
%%%
tag := "check-promotion"
%%%

Cooperative route handoff drains in-flight commits before closing the gate, verifies WAL replay through the protected cutoff before promotion, and rejects cached old-writer routes after restart.

# Independent fencing after SQL endpoint loss
%%%
tag := "partition-fence-fixture"
%%%

`PostgresPartition.py` verifies noncooperative failover with a separate acknowledgement register and supervisor: paused postmasters stay pending until shutdown, and `--consumed-before-send` leaves a lost sender's supervisor cell consumed without triggering `pg_promote`.

# Integrated Kubernetes failure checks
%%%
tag := "kubernetes-failure-checks"
%%%

`nixos-tests/kubernetes-hydra.nix` tests failover across two Envoy controllers, two proxies, and PostgreSQL: component restarts, writer loss with descendant capacity held, {ref "check-split-evaluators"}[split evaluators], and {ref "check-concurrent-gateways"}[concurrent gateways].

## Lose the evaluator or active builder
%%%
tag := "check-split-evaluators"
%%%

Preserves committed journal prefixes and prevents duplicate assignment on replacement; pending evaluations resume from their retained checkpoint.

## Retry through concurrent gateways
%%%
tag := "check-concurrent-gateways"
%%%

Concurrent triggers sharing one identity serialize to a single invocation; retries return the original handle and replay status.

# Scaling and reusing realization workers
%%%
tag := "warm-worker-checks"
%%%

`nixos-tests/kubernetes-warm-pool.nix` and Helm fixtures exercise epoch-fenced scaling, Pod rebind, pressure telemetry, and transfer safety across:

* {ref "check-postgres-cold-jobset"}[Cold PG jobset] & {ref "check-postgres-cold-jobset-election"}[scaler election] — builds from open PG report stream while replacing the elected scaler mid-build.
* {ref "check-postgres-cold-jobset-promotion"}[PG writer promotion] — fences old writer and settles active stock Pod build under surviving epoch.
* {ref "check-helm-worker-withdrawal"}[Worker withdrawal] & {ref "check-helm-managed-host"}[managed host] — drains active build before withdrawing and validates `RouteCheck` through a Helm Service.
* {ref "check-helm-managed-staging-promotion"}[Staging promotion] — preserves lease and staged input pins across promotion without rearming Start.
* {ref "check-helm-managed-gateways"}[Gateways] / {ref "check-helm-managed-gateways-writer-loss"}[writer loss] — recovers trigger replay and run history against promoted writer.
* {ref "check-helm-managed-coordinators"}[Coordinators] / {ref "check-helm-managed-coordinators-node-loss"}[node loss] — surviving coordinator recovers pending grants without duplicate launch.
* {ref "warm-pressure-checks"}[Pressure], {ref "warm-jobset-checks"}[jobsets], {ref "warm-transfer-checks"}[transfers], and {ref "check-pod-timing"}[Pod timing].

## Build from an open PostgreSQL evaluation
%%%
tag := "check-postgres-cold-jobset"
%%%

Dispatches realization work from an open PG report stream before seal, verifying exact attribution and recovery.

## Replace an elected scaler while a stock Pod is building
%%%
tag := "check-postgres-cold-jobset-election"
%%%

Successor takes over via lease election without interrupting the live Pod build or double-opening its gate.

## Promote the managed writer during a stock Pod build
%%%
tag := "check-postgres-cold-jobset-promotion"
%%%

Confirms old-writer fencing and clean completion settlement on the surviving epoch during an active stock Pod build.

## Withdraw a worker after draining its active build
%%%
tag := "check-helm-worker-withdrawal"
%%%

Drains active Helm worker, confirms whole-attempt quiescence, and withdraws without premature charge release.

## Route a managed host worker through a Helm Service
%%%
tag := "check-helm-managed-host"
%%%

Routes a managed host worker through a Helm Service with challenge-verified `RouteCheck` before advertising.

## Managed staging promotion
%%%
tag := "check-helm-managed-staging-promotion"
%%%

Promotes the DB under managed staging while retaining pinned inputs and preventing rearmed Start.

## Managed Helm gateways
%%%
tag := "check-helm-managed-gateways"
%%%

Exercises concurrent gateway discovery and replay against managed Helm warm-pool services.

## Managed Helm gateways writer loss
%%%
tag := "check-helm-managed-gateways-writer-loss"
%%%

Drops the PG writer under managed Helm gateways and verifies trigger replay and run history after promotion.

## Managed Helm coordinators
%%%
tag := "check-helm-managed-coordinators"
%%%

Runs redundant managed Helm coordinators sharing one PG route and completion authority.

## Managed Helm coordinators node loss
%%%
tag := "check-helm-managed-coordinators-node-loss"
%%%

Drops the coordinator node mid-dispatch and verifies surviving takeover without duplicate launch.

## Warm pressure checks
%%%
tag := "warm-pressure-checks"
%%%

Verifies atomic `Baseline.Relay` publication and elapsed-watermark deduplication trigger standby activation only on fresh above-threshold rates.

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

Records cold Pod startup timings as advisory observations, not safety premises.
