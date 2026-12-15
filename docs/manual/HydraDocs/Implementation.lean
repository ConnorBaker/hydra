import HydraDocs.Implementation.Architecture
import HydraDocs.Implementation.Transports
import HydraDocs.Implementation.Controllers
import HydraDocs.Implementation.Evaluation
import HydraDocs.Implementation.Placement
import HydraDocs.Implementation.Completion
import HydraDocs.Implementation.Workers
import HydraDocs.Implementation.Stores
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Implementations" =>
%%%
tag := "implementations"
%%%

The default {ref "local-hydra-deployment"}[`hydra` app] can start several roles on one host. The {ref "system-architecture"}[deployment diagrams] show which roles share a host and {ref "executor-discovery"}[how controllers find executors]. Each adapter must meet the {ref "backend-conformance"}[conformance criteria] for the operations it offers.

:::table +header
* * Interface
  * Exchange and implementation
  * Flake app or host
* * {bpref "jobset-service-interface"}[Jobsets]
  * {ref "jobset-gateway-protocol"}[Triggers and history] through the {bpref "direct-jobset-profile"}[direct] or {bpref "jobset-web-gateway"}[general gateway]
  * {ref "local-hydra-deployment"}[`hydra-local-direct` or `hydra-local-web`]
* * {bpref "scoped-jobset-registration"}[Invocation]
  * {bpref "native-trigger-registry"}[Registry listener] and {bpref "protected-registration-read"}[retry]
  * {ref "remote-evaluator-deployment"}[`hydra-trigger-registry`]
* * {ref "evaluation-interface"}[Evaluation]
  * {ref "remote-evaluation-protocol"}[Report pages] from {bpref "durable-jobset-evaluator-adapter"}[Iets or `nix-eval-jobs`]
  * {ref "remote-evaluator-deployment"}[`hydra-evaluator-worker`]
* * {ref "realization-registration-interface"}[Build registration]
  * {ref "report-registration-protocol"}[Selected reports] or {ref "build-ingress-implementation"}[approved local submissions]
  * {ref "local-build-ingress-deployment"}[`hydra-build-ingress`] for {ref "external-realization-ingress"}[external callers]
* * {bpref "phase-measurement-source"}[Load samples]
  * {ref "forecast-adapters"}[Measurement and forecasting]
  * {ref "placement-evidence-deployment"}[`hydra-phase-collect`] (Linux) and {ref "placement-inputs-deployment"}[`hydra-phase-forecast`]
* * {ref "placement-snapshots"}[Placement]
  * {ref "placement-protocol"}[Proposals] from {ref "placement-implementations"}[first fit or HiGHS]
  * {ref "remote-placement-deployment"}[`hydra-scheduler`] or {ref "highs-placement-deployment"}[`hydra-scheduler-highs`]
* * {ref "admission-interface"}[Admission]
  * {ref "queue-admission-adapters"}[Queue runners] request a {ref "reservation-grant-protocol"}[grant]
  * {ref "queue-loops-deployment"}[`hydra-scheduler`]
* * {bpref "worker-control-port"}[Worker control]
  * {ref "worker-control-protocol"}[Dispatch] over {bpref "grpc-worker-control"}[gRPC]
  * {ref "realization-worker-deployment"}[`hydra-realization-worker`]
* * {ref "realization-interface"}[Realization]
  * {ref "nix-realization-adapter"}[Nix builds] and the {bpref "managed-local-nix-execution"}[managed build helper]
  * {ref "headless-admission-deployment"}[`hydra-run`] for {ref "one-shot-controller"}[one-shot runs], worker for managed builds on Linux
* * {ref "completion-interfaces"}[Completion]
  * {bpref "completion-exchange"}[Decisions] with {ref "sql-completion-adapter"}[SQLite or PostgreSQL] at different scopes
  * {ref "promotion-deployment"}[`hydra-postgres-promote`] for writer handoff
* * {ref "artifact-store-interface"}[Publication]
  * {ref "joint-observation-protocol"}[Joint check] through the {ref "nix-store-adapter"}[store adapter]
  * Destination store
* * {bpref "store-retention-versus-closure"}[Retention]
  * {ref "receipt-handoff"}[Receipt exchange] for a {ref "named-result-handoff"}[named result]
  * {ref "named-delivery-deployment"}[Receiver for one retained output]
* * {ref "delivery-interfaces"}[Notifications]
  * {bpref "notification-reconciliation-runner"}[Reconciliation] with {bpref "sqlite-notification-journal"}[SQLite inboxes]
  * {ref "lean-web-deployment"}[`hydra-web`] with {bpref "build-decision-notification-projection"}[unscheduled SQLite jobsets]
:::

An {bpref "notification-inbox-replay"}[inbox receipt] confirms admission only. The {ref "transport-implementations"}[transport catalog] separates service calls from {ref "transport-artifacts"}[artifact transfers].

To change the available workers, the {ref "warm-worker-deployment"}[pool controller] uses a separate {ref "worker-scaling-protocol"}[activation protocol] through {ref "pool-scaling-adapters"}[provider adapters].

{include 0 HydraDocs.Implementation.Architecture}

{include 0 HydraDocs.Implementation.Transports}

{include 0 HydraDocs.Implementation.Controllers}

{include 0 HydraDocs.Implementation.Evaluation}

{include 0 HydraDocs.Implementation.Placement}

{include 0 HydraDocs.Implementation.Completion}

{include 0 HydraDocs.Implementation.Workers}

{include 0 HydraDocs.Implementation.Stores}
