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

Lean orchestrates the services. The {ref "backend-conformance"}[conformance criteria] apply to each adapter at the scope it claims.

:::table +header
* * Responsibility
  * Available implementations
* * Jobset control
  * {ref "one-shot-controller"}[One-shot controller] and {bpref "jobset-web-gateway"}[web gateway]
* * Evaluation
  * {bpref "durable-jobset-evaluator-adapter"}[Iets and `nix-eval-jobs` profiles], {ref "iets-evaluator-adapter"}[Iets report handling] and {ref "evaluation-dispatch-adapters"}[remote evaluation]
* * Placement
  * {ref "placement-implementations"}[First fit and HiGHS], {ref "planner-rpc-adapters"}[planner RPCs], {ref "store-comparison-adapters"}[store locality] and {ref "forecast-adapters"}[forecasts]
* * Grants and decisions
  * {ref "sql-completion-adapter"}[SQLite and PostgreSQL] with different operation sets
* * Execution
  * {ref "queue-admission-adapters"}[Queue runners], {ref "pool-scaling-adapters"}[worker pools] and {ref "nix-realization-adapter"}[Nix]
* * Artifacts
  * {ref "nix-store-adapter"}[Store operations] and {ref "named-result-handoff"}[retained output transfer]
* * Notifications
  * {bpref "notification-reconciliation-runner"}[Reconciliation] and {bpref "notification-inbox-replay"}[inbox admission] use caller-supplied stores. The inbox receipt covers admission only.
:::

{ref "lean-grpc-endpoints"}[Protobuf and gRPC] carry selected remote exchanges. Operating system facilities, database engines and wire encodings belong to the adapters.

{include 0 HydraDocs.Implementation.Controllers}

{include 0 HydraDocs.Implementation.Evaluation}

{include 0 HydraDocs.Implementation.Placement}

{include 0 HydraDocs.Implementation.Completion}

{include 0 HydraDocs.Implementation.Workers}

{include 0 HydraDocs.Implementation.Stores}
