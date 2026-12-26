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

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Implementations" =>
%%%
tag := "implementations"
%%%

The default {ref "local-hydra-deployment"}[`hydra` app] can start several roles on one host. The {ref "system-architecture"}[deployment diagrams] show which roles share a host and {ref "executor-discovery"}[how controllers find executors]. Each adapter must meet the {ref "delivery-interfaces"}[conformance criteria] for the operations it offers.

:::table +header
* * Interface
  * Exchange and implementation
  * Flake app or host
* * {bpref "jobset-service-interface"}[Jobsets]
  * {ref "jobset-gateway-protocol"}[Triggers and history] through the {bpref "http-gateway-dispatch"}[direct] or {bpref "jobset-web-gateway"}[general gateway]
  * {ref "local-hydra-deployment"}[`hydra-local-direct` or `hydra-local-web`]
* * {bpref "scoped-jobset-registration"}[Invocation]
  * {bpref "native-trigger-registry"}[Registry listener] and {bpref "jobset-registration-protected-replay"}[retry]
  * {ref "remote-evaluator-deployment"}[`hydra-trigger-registry`]
* * {ref "evaluation-interface"}[Evaluation]
  * {ref "remote-evaluation-protocol"}[Report pages] from {bpref "durable-jobset-evaluator-adapter"}[Iets or `nix-eval-jobs`]
  * {ref "remote-evaluator-deployment"}[`hydra-evaluator-worker`]
* * {ref "admission-interface"}[Build registration]
  * {ref "report-registration-protocol"}[Selected reports] or {ref "one-shot-controller"}[approved local submissions]
  * {ref "local-build-ingress-deployment"}[`hydra-build-ingress`] for {ref "admission-interface"}[external callers]
* * {bpref "placement-snapshot-interface"}[Load samples]
  * {ref "forecast-adapters"}[Measurement and forecasting]
  * {ref "placement-evidence-deployment"}[`hydra-phase-collect`] (Linux) and {ref "placement-inputs-deployment"}[`hydra-phase-forecast`]
* * {ref "admission-interface"}[Placement]
  * {ref "placement-protocol"}[Proposals] from {ref "placement-implementations"}[first fit or HiGHS]
  * {ref "remote-placement-deployment"}[`hydra-scheduler`] or {ref "highs-placement-deployment"}[`hydra-scheduler-highs`]
* * {ref "admission-interface"}[Admission]
  * {ref "queue-admission-adapters"}[Queue runners] request a {ref "placement-protocol"}[grant]
  * {ref "queue-loops-deployment"}[`hydra-scheduler`]
* * {bpref "worker-control-port"}[Worker control]
  * {ref "worker-control-protocol"}[Dispatch] over {bpref "grpc-worker-control"}[gRPC]
  * {ref "realization-worker-deployment"}[`hydra-realization-worker`]
* * {ref "realization-interface"}[Realization]
  * {ref "nix-realization-adapter"}[Nix builds] and the {bpref "managed-worker-recovery"}[managed build helper]
  * {ref "headless-admission-deployment"}[`hydra-run`] for {ref "one-shot-controller"}[one-shot runs], worker for managed builds on Linux
* * {ref "completion-interfaces"}[Completion]
  * {bpref "recover-committed-completion"}[Decisions] with {ref "sql-completion-adapter"}[SQLite or PostgreSQL] at different scopes
  * {ref "promotion-deployment"}[`hydra-postgres-promote`] for writer handoff
* * {ref "realization-interface"}[Publication]
  * {ref "receipt-handoff"}[Joint check] through the {ref "nix-store-adapter"}[store adapter]
  * Destination store
* * {bpref "publication-establishes-usability"}[Retention]
  * {ref "receipt-handoff"}[Receipt exchange] for a {ref "named-result-handoff"}[named result]
  * {ref "named-delivery-deployment"}[Receiver for one retained output]
* * {ref "delivery-interfaces"}[Notifications]
  * {bpref "notification-backend-refinement"}[Reconciliation] with {bpref "notification-backend-refinement"}[SQLite inboxes]
  * {ref "lean-web-deployment"}[`hydra-web`] with {bpref "notification-backend-refinement"}[unscheduled SQLite jobsets]
:::

An {bpref "notification-inventory-reconciliation"}[inbox receipt] confirms admission only. The {ref "transport-implementations"}[transport catalog] separates service calls from {ref "transport-artifacts"}[artifact transfers].

To change the available workers, the {ref "warm-worker-deployment"}[pool controller] uses a separate {ref "worker-scaling-protocol"}[activation protocol] through {ref "pool-scaling-adapters"}[provider adapters].

{include 0 HydraDocs.Implementation.Architecture}

{include 0 HydraDocs.Implementation.Transports}

{include 0 HydraDocs.Implementation.Controllers}

{include 0 HydraDocs.Implementation.Evaluation}

{include 0 HydraDocs.Implementation.Placement}

{include 0 HydraDocs.Implementation.Completion}

{include 0 HydraDocs.Implementation.Workers}

{include 0 HydraDocs.Implementation.Stores}
