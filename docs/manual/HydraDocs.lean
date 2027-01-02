import HydraDocs.Background
import HydraDocs.Deployment
import HydraDocs.Design
import HydraDocs.Diagrams.JobsetFlow
import HydraDocs.DistributionStudy
import HydraDocs.Guide
import HydraDocs.Implementation
import HydraDocs.Interfaces
import HydraDocs.Protocols
import HydraDocs.Publishing.FormulaTests
import HydraDocs.Publishing.Premises
import HydraDocs.Publishing.SourcePages
import HydraDocs.Recovery
import HydraDocs.Review
import HydraDocs.Roadmap
import HydraDocs.Semantics
import HydraDocs.Terminology
import HydraDocs.Verification
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary

open Verso.Genre Manual
open Informal

run_cmd Lean.Elab.Command.liftTermElabM HydraDocs.Publishing.checkPremises

#doc (Manual) "Hydra Denotational Design" =>
%%%
tag := "hydra"
%%%

Hydra derives work from changes to a jobset’s inputs and from explicit requests. Policy determines which observations satisfy each request and which obligations remain. A reported job, a committed outcome and a usable artifact are distinct observations.

To {ref "component-guide"}[follow a request], start with a lost browser reply and trace one output through delivery. To {ref "operator-guide"}[run Hydra], choose a deployment. The {ref "conformance"}[conformance record] separates checked laws, tests and open obligations.

The {ref "design"}[denotational design] specifies the allowed observations. Every finite history a replacement exposes must be permitted by the policy. The {bpref "backend-substitution"}[substitution law] preserves that inclusion for a fixed client. {ref "design-admission"}[Eventual service] requires additional assumptions.

{flow_chart HydraDocs.JobsetFlow.diagram "Evidence for one selected output. Arrows show what each role contributes. The planner can propose a build while evaluation continues."}

The grant authority can accept or refuse a proposal. The {bpref "worker-settlement-quiescence"}[worker’s start rule] checks the live grant. For {bpref "attributed-job-publication"}[cited publication], the citation must match the reported job. The output must satisfy policy and be usable with its references at the destination.

A {bpref "grant-receipt-replay"}[grant receipt] records a past comparison. It still replays after completion, when there is nothing to dispatch. To {bpref "grant-dispatch-eligibility"}[discover work], check the {bpref "current-grant-record"}[current assignment] against pending authority. Tracking which committed occurrences still lack {bpref "recoverable-dispatch"}[acknowledgement] answers a different question. The gateway’s optional {bpref "notification-backend-refinement"}[build notifications] report terminal decisions.

See the {ref "system-architecture"}[deployment diagrams] for one host, remote evaluators and builders, and replicated databases. The {ref "semantics"}[publication diagram] traces the evidence behind an answer.

:::table +header
* * Responsibility
  * {ref "semantics"}[Semantics]
  * {ref "interfaces"}[Interface]
  * {ref "protocols"}[Exchange]
  * {ref "implementations"}[Implementation]
* * Jobsets
  * {bpref "standing-policy-reconciliation"}[Standing demand]
  * {bpref "scoped-jobset-registration"}[Registration]
  * {ref "jobset-gateway-protocol"}[Trigger and retry]
  * {bpref "jobset-web-gateway"}[Web gateway]
* * Transport
  * {ref "design-traces"}[Public traces]
  * {bpref "backend-substitution"}[Backend contract]
  * {ref "protocol-guide"}[Sessions]
  * {ref "transport-implementations"}[gRPC, HTTP and direct calls]
* * Evaluation
  * {ref "design-evaluation"}[Discovery]
  * {ref "evaluation-interface"}[Journal]
  * {ref "remote-evaluation-protocol"}[Report stream]
  * {ref "evaluation-implementations"}[Evaluators]
* * Scheduling
  * {ref "design-admission"}[Feasibility]
  * {ref "admission-interface"}[Snapshot]
  * {ref "placement-protocol"}[Proposal]
  * {ref "placement-implementations"}[Planners]
* * Admission
  * {ref "design-admission"}[Capacity]
  * {ref "admission-interface"}[Reservation]
  * {ref "placement-protocol"}[Grant]
  * {ref "queue-admission-adapters"}[Queue]
* * Realization
  * {ref "design-realization"}[Outputs]
  * {ref "realization-interface"}[Output bundle]
  * {ref "worker-control-protocol"}[Execution]
  * {ref "nix-realization-adapter"}[Nix]
* * Completion
  * {ref "design-completion"}[Decisions]
  * {ref "completion-interfaces"}[History]
  * {bpref "recover-committed-completion"}[Decision]
  * {ref "sql-completion-adapter"}[Persistence]
* * Publication
  * {ref "design-publication"}[Availability]
  * {ref "realization-interface"}[Store]
  * {ref "receipt-handoff"}[Joint check]
  * {ref "nix-store-adapter"}[Stores] and {ref "transport-artifacts"}[transfers]
* * Notifications
  * {bpref "recoverable-dispatch"}[Obligations]
  * {ref "delivery-interfaces"}[Delivery]
  * {bpref "named-delivery-session"}[Acknowledgement]
  * {bpref "notification-backend-refinement"}[Reconciliation]
:::

{ref "design-measurements"}[Measurements] inform placement. {ref "design-accounting"}[Accounting] assigns costs to actual work.
The {ref "placement-source-map"}[placement source map] traces one proposal from the model to Lean modules and service entry points.

{include 0 HydraDocs.Design}
{include 0 HydraDocs.Semantics}
{include 0 HydraDocs.Interfaces}
{include 0 HydraDocs.Protocols}
{include 0 HydraDocs.Implementation}

# Conformance
%%%
tag := "conformance"
%%%

* {ref "roadmap-evidence"}[Lean declarations] give exact hypotheses. Expand *Lean* on a claim to inspect its statement and source.
* {ref "recovery-across-authorities"}[Recovery across authorities] separates checked session and ledger laws from outstanding deployment obligations.
* {ref "verification"}[Integration tests] cover specific inputs, adapters and failures. {ref "verification-commands"}[Reproduce the checks] on Linux.
* The {ref "completion-checklist"}[completion checklist] tracks open claims and deployment acceptance work.

{include 2 HydraDocs.Roadmap}
{include 2 HydraDocs.Recovery}
{include 2 HydraDocs.Verification}

# Operator guide
%%%
tag := "operator-guide"
%%%

:::table +header
* * Task
  * Configuration
* * Run a jobset
  * {ref "lean-web-deployment"}[Local web UI]
* * Queue a fixed build
  * {ref "headless-admission-deployment"}[Headless example]
* * Compare evaluators
  * {ref "local-evaluator-comparison"}[Same-input comparison] or {ref "local-scheduled-comparison"}[queued comparison]
* * Distribute work
  * {ref "remote-evaluator-deployment"}[Evaluators], {ref "realization-worker-deployment"}[workers] and {ref "local-planner-deployment"}[planner]
* * Deploy replicas
  * {ref "helm-overview-deployment"}[Helm examples] and {ref "replicated-controllers-deployment"}[shared authority]
* * Inspect a retry
  * {ref "component-guide"}[Worked example from trigger to delivery]
:::

{include 2 HydraDocs.Deployment}
{include 2 HydraDocs.Guide}

# Reference
%%%
tag := "reference"
%%%

{ref "terminology"}[Vocabulary] and {ref "blueprint-index"}[Blueprint notation] apply throughout. The {ref "design-review"}[design review], {ref "distribution-study"}[backend comparison] and {ref "service-store-background"}[original Hydra services] record the rationale for design choices. The {ref "library-reuse-survey"}[Lean library survey] records reusable laws and their premises.

{include 2 HydraDocs.Terminology}
{include 2 HydraDocs.Review}
{include 2 HydraDocs.DistributionStudy}
{include 2 HydraDocs.Background}

## Reading the Blueprint
%%%
tag := "blueprint-index"
%%%

* *Blueprint Summary* lists definitions, checked theorems and open claims. A proof plan records an argument still to be checked.
* *Dependency Graph* draws an arrow from a prerequisite to a claim that uses it. Select *Discovery report delivery* under *View* for the four claims behind the {bpref "report-delivery-refinement"}[missing report counterexample].
* *Full Graph* includes dependencies across groups. A single group shows only internal edges. *Group View* summarizes status across members. Two groups may use each other’s results even when the individual claims have an acyclic dependency order.

{blueprint_graph (direction := LR) (pack := true)}
{blueprint_summary}
