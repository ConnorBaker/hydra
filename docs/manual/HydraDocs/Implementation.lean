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

The {ref "system-architecture"}[deployment diagrams] show how the services connect and {ref "executor-discovery"}[how they find executors]. The {ref "local-hydra-deployment"}[local launchers] start the web UI with the direct gateway (`hydra-local-direct`) or general gateway (`hydra-local-web`). The default `hydra` app can also start configured local services. The {ref "backend-conformance"}[conformance criteria] apply to each adapter at the scope it claims.

:::table +header
* * Responsibility
  * Implementation
  * Separate flake apps
* * One-shot runs and jobsets
  * {ref "one-shot-controller"}[One-shot controller] and {bpref "jobset-web-gateway"}[web gateway]
  * {ref "headless-admission-deployment"}[`hydra-run`] and {ref "lean-web-deployment"}[`hydra-web`]
* * Trigger registration
  * {bpref "native-trigger-registry"}[Registry listener]
  * {ref "remote-evaluator-deployment"}[`hydra-trigger-registry`]
* * Evaluation
  * {bpref "durable-jobset-evaluator-adapter"}[Iets and `nix-eval-jobs` profiles], {ref "iets-evaluator-adapter"}[Iets reports] and {ref "evaluation-dispatch-adapters"}[remote dispatch]
  * {ref "remote-evaluator-deployment"}[`hydra-evaluator-worker`]
* * Placement
  * {ref "placement-implementations"}[First fit and HiGHS], {ref "planner-rpc-adapters"}[planner RPCs] and {ref "store-comparison-adapters"}[store locality]
  * {ref "remote-placement-deployment"}[`hydra-scheduler`] and {ref "highs-placement-deployment"}[`hydra-scheduler-highs`]
* * Load estimates
  * {ref "forecast-adapters"}[Measurements and forecasts]
  * {ref "placement-evidence-deployment"}[`hydra-phase-collect`] (Linux) and {ref "placement-inputs-deployment"}[`hydra-phase-forecast`]
* * Grants and decisions
  * {ref "sql-completion-adapter"}[SQLite and PostgreSQL] with different operation sets
  * {ref "promotion-deployment"}[`hydra-postgres-promote`] for writer handoff
* * Queue control
  * {ref "queue-admission-adapters"}[Queue runners] and {ref "pool-scaling-adapters"}[worker pools]
  * {ref "queue-loops-deployment"}[`hydra-scheduler`] for queues and {ref "warm-worker-deployment"}[pools]
* * Execution and artifacts
  * {ref "nix-realization-adapter"}[Nix builds], {ref "nix-store-adapter"}[store operations] and {ref "named-result-handoff"}[retained output transfer]
  * {ref "realization-worker-deployment"}[`hydra-realization-worker`] with a separate {ref "named-delivery-deployment"}[receiver] for coordinated delivery
* * Notifications
  * {bpref "notification-reconciliation-runner"}[Reconciliation] and {bpref "notification-inbox-replay"}[inbox admission]
  * Library with caller-supplied stores. The receipt covers admission only.
:::

The {ref "transport-implementations"}[transport catalog] separates service calls from {ref "transport-artifacts"}[artifact transfers].

{include 0 HydraDocs.Implementation.Architecture}

{include 0 HydraDocs.Implementation.Transports}

{include 0 HydraDocs.Implementation.Controllers}

{include 0 HydraDocs.Implementation.Evaluation}

{include 0 HydraDocs.Implementation.Placement}

{include 0 HydraDocs.Implementation.Completion}

{include 0 HydraDocs.Implementation.Workers}

{include 0 HydraDocs.Implementation.Stores}
