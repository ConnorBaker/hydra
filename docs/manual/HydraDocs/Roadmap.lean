import HydraDocs.Publishing.OpenObligations
import HydraSystemLaws.Execution.Denotation
import HydraSystemLaws.Execution.JobOutputToStore
import HydraSystemLaws.Delivery.NamedDelivery.Grpc
import HydraSystemLaws.Delivery.NamedDelivery.Publication
import HydraSystemLaws.Web.Jobsets.NamedPublication.History
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
import HydraSystemLaws.Web.Jobsets.PublicationReads
import HydraSystemLaws.Execution.DatabaseFailover
import HydraSystemLaws.Execution.DeployedConformance
import HydraSystemLaws.Execution.ReplicatedController
import HydraEvaluationLaws.Execution.JobPublication
import HydraEvaluationLaws.Execution.JobPublication.Reads
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Status and roadmap" =>
%%%
tag := "status"
%%%

Hydra’s components expose the observations needed to select work, grant capacity, execute requests, and publish results across {ref "interfaces"}[interfaces], {ref "protocols"}[protocols], and {ref "implementations"}[implementations].

# Current implementation
%%%
tag := "roadmap-running"
htmlSplit := .never
%%%

* *Orchestration & placement.* `hydra-run` handles local single-output and controller flows; the {ref "headless-admission-deployment"}[headless queue] plans inline or via gRPC (reference first-fit or {bpref "direct-gateway-placement"}[HiGHS]) with optional {bpref "queue-recording-forecast"}[forecasts]; executor membership supports memory, fixed rosters, and {bpref "direct-gateway-placement"}[PostgreSQL].
* *Evaluation & shards.* {ref "remote-evaluator-deployment"}[Direct and managed profiles] support `iets` and `nix-eval-jobs` with {bpref "native-trigger-registry"}[recovery], {bpref "headless-named-evaluation-consumer"}[detached capture], and {bpref "web-shard-orchestration"}[static sharding].
* *Realization, publication & notices.* Status-only, evidenced SQLite/PostgreSQL, and {bpref "native-http-historical-publication"}[routed PostgreSQL] workers pair with local {ref "named-retention-deployment"}[retention], `--issue-named`/`--deliver-named` delivery, and {bpref "notification-backend-refinement"}[build notice inboxes].
* *Examples.* {ref "local-build-ingress-deployment"}[Build ingress], {ref "lean-web-deployment"}[local launcher], {ref "named-queue-deployment"}[scheduled profile], and {ref "scheduled-host-competition"}[three-host fixture].

# Checked models and open specifications
%%%
tag := "roadmap-evidence"
htmlSplit := .never
%%%

* *Discovery & replay.* {bpref "discovery-observation"}[Membership] identifies historical evaluations; {bpref "prelaunch-winner"}[promotion] preserves accepted prefixes; absence requires certified coverage.
* *Admission & recovery.* {bpref "worker-settlement-quiescence"}[Atomic grants] respect capacity; {bpref "grant-receipt-replay"}[replay] proves history without fresh launch authority; {bpref "worker-settlement-quiescence"}[settlement] requires whole-attempt quiescence.
* *Destination availability.* {bpref "joint-observation-exchange"}[Joint observation] and {bpref "retained-selection-transfer"}[capture] certify one coherent view; {bpref "store-retention-release"}[protection] is required for later use.
* *End-to-end contracts.* {bpref "distributed-evaluator-refinement"}[Discovery], {bpref "finite-jobset-verdict"}[aggregation], and {bpref "backend-substitution"}[substitution].

# First end-to-end workflow
%%%
tag := "roadmap-workflow"
htmlSplit := .never
%%%

:::group "end-to-end"
Job to publication
:::

:::theorem "attributed-job-publication" (parent := "end-to-end") (uses := "membership-history, accepted-realization-substitution, reference-closure-certificate") (lean := "Hydra.JobPublication.mem_cited_publication_iff, Hydra.JobsetFlow.proposal_attribution, Hydra.JobPublication.observed_family_iff")
An attributed publication requires three agreeing witnesses: historical lookup binding the job name to source and job, one allowed interpretation resolving the chain and supplying every selected output, and one coherent destination certificate containing the joint reference closure (`proposal_attribution`, `observed_family_iff`).
:::

:::theorem "published-output-reads" (parent := "end-to-end") (uses := "attributed-job-publication, retained-selection-transfer") (lean := "Hydra.JobPublication.published_reads_iff, Hydra.JobPublication.duplicate_hides_missing_output, Hydra.JobPublication.published_reads_after_collection_iff")
Covering output reads match iff source matches, one admitted interpretation supplies every reply, and every returned root is usable in one view (duplicate reads hide missing outputs, `duplicate_hides_missing_output`). Collection preserves reads iff it misses the reachable closure of the replies.
:::

:::theorem "job-output-to-store" (parent := "end-to-end") (uses := "attributed-job-publication, published-output-reads, nix-static-terminal, nix-store-interval, native-http-historical-publication") (lean := "Hydra.Execution.JobOutputToStore.job_output_to_store, Hydra.Web.Jobsets.NativeAttribution.historical_publication, Hydra.Web.Jobsets.PublicationReads.run_eligible_iff")
At one coherent receiving cut, `job_output_to_store` ties the audited selection and citation to the transferred roots. On the direct native route with dynamic scope use the very same matched registration and displayed rows from `historical_publication` in `run_eligible_iff`. Given the successful display, recorded source, discovery, bundle matches and delivered queries coherent in one receiving view, eligibility is equivalent to matching inventory, no fatal diagnostic and one admitted interpretation per job supplying all its displayed rows. Separately advertised rows need not coexist. For the same covering rows and extended history, {bpref "published-output-reads"}[collection] must miss their reference closure.
:::

:::theorem "named-delivery-deployment-refinement" (parent := "end-to-end") (uses := "attributed-job-publication, receiving-client-agreement, named-delivery-session") (lean := "Hydra.Controller.NamedDelivery.Grpc.client_confirmed_agree, Hydra.Store.NamedReceipt.Receiver.openCall_install, Hydra.Web.Jobsets.NamedPublication.Capture.restart")
For the same order and request, paired successful direct and gRPC calls with exact decoding agree on the receiving evidence. A confirmed install checks the closure even on a hit. With a paired route and the same protected first confirmation on every read, a successful observation-only restart and public capture verify the same handle and agree on the interpreted closure. This does not establish channel authenticity or permanence.
:::

:::group "running-jobset"
Configured jobset execution
:::

:::theorem "web-jobset-publication" (parent := "running-jobset") (uses := "job-output-to-store, typed-gateway-registration, managed-warm-selection-recovery, request-evidence-guard, native-http-historical-publication") (lean := "Hydra.Web.Jobsets.NamedPublication.trigger_publication, Hydra.Web.Jobsets.PublicationReads.run_eligible_iff, Hydra.Web.Jobsets.NativeAttribution.caller_replay")
For an ordinary scheduled trigger with a token and `force: false`, protected registration and a successful historical read of that invocation on the specified routes force agreement on the public epoch and identify the trigger and callback row for each displayed publication (`trigger_publication`). Linking the assignment to the original raw enrollment requires a matching protected lookup at the assignment cut. This does not guarantee that a publication exists. For a successful display, `run_eligible_iff` characterizes eligibility given a matching recorded source, discovery membership for every registered job, checked bundle matches, and delivery of each joint query into a coherent receiving view. Given a matching registration, reflected inventory, successful completion, positive resolution and the retry and gateway projections, `caller_replay` identifies the direct worker’s advertised result as replay of the protected success. See {ref "recovery-across-authorities"}[Recovery across authorities] for grouped recovery and independent receiving obligations.
:::

:::theorem "deployed-multi-service-conformance" (parent := "running-jobset") (uses := "database-failover-refinement, partition-promotion-provider-refinement, replicated-controller-refinement") (tags := "open-obligation") (lean := "Hydra.Execution.DeployedConformance.end_to_end_conformance, Hydra.Controller.Replicated.progress_under_failover")
Over one unified `DeployedTopology` and `DeployedExecution` trace, `PartitionFence.check`’s verified fence authorizes the exact `Failover.Transfer` whose promoted writer epoch preserves the explained history and exposed terminal decisions across both call cohorts, permits fresh commits on pending generations, and permanently fences the superseded writer epoch, closed acknowledgement register, and exclusive supervisor (`end_to_end_conformance`). Use that very successor for `states 0 = after`. A matching infinite run from a related specification start answers the given pending obligation under the response and recurring-opportunity hypotheses (`progress_under_failover`). Establishing those premises in the deployment is open.
:::

# Completion plan
%%%
tag := "completion-plan"
htmlSplit := .never
%%%

Fixed workload: one jobset, two successive revisions, an early job, a delayed sibling, a shared prerequisite, and a path resolved only at realization. Record acceptance evidence in {ref "verification"}[Verification], comparing evaluators, planners, wake policies, persistence backends, delivery routes, and {ref "bare-metal-nixos-ha"}[HA failover domains].

# Completion checklist
%%%
tag := "completion-checklist"
htmlSplit := .never
%%%

* ☑ End-to-end two-revision workflow, cold-store staging, full Nixpkgs evaluator comparisons, static shard recovery, SQLite/PG handoff, shared-subscriber build preservation, delivery routes, and headless gRPC build publication.
* ☑ Reference/HiGHS planning, persistent reconciliation under continued arrivals, forecasts/locality, launcher profiles, and Tribuchet component comparisons (`tribuchet-execution`, `tribuchet-reporting`, `tribuchet-transfer`).
* ☐ Linux CPU arbiter passed; native Darwin telemetry and live worker execution remain open pending CI hardware.
* ☐ *Bare-metal NixOS HA* and *Kubernetes/Helm/Envoy/Kubernetes-API* HA matrices: controlled promotions, guarded reboots, listener loss, and managed warm-pool drills passed; full multi-host partition-failover and unexecuted pending VM runs remain open.
* ☐ Web parity via `Hydra.Jobset.Service`: local stateful CRUD/reads/narinfo/admin controls implemented; durable RBAC/accounts, remote/scheduled mutations, and interactive HTML forms remain open.
* ☑ Release audits, protocol audits, Blueprint graph, and layout checks passed.

## Open Blueprint claims

This list comes from the `open-obligation` tags in the rendered Blueprint. Follow each claim for its statement, prerequisites, and proof evidence.

{open_obligations}

# Next refinements
%%%
tag := "roadmap-failures"
htmlSplit := .never
%%%

## Bare-metal NixOS HA
%%%
tag := "bare-metal-nixos-ha"
%%%

Open deployment target: declarative NixOS role modules and a runnable fleet example for redundant ingress, controllers, replicated PostgreSQL, evaluators, and builders running as self-hosted NixOS services without Kubernetes. Controlled promotion, guarded reboot, and separate settled evaluator/builder host replacements passed; automatic partition failover, multi-host partition drills, and pending Patroni VM runs remain open.

## Backend substitution and safety/progress

{bpref "backend-substitution"}[Backend substitution], {bpref "database-failover-refinement"}[database failover], {bpref "partition-promotion-provider-refinement"}[partition fencing], and {bpref "deployed-multi-service-conformance"}[service conformance] govern deployment boundary conditions; safety and progress depend on protected histories and {bpref "scheduler-progress"}[joint service opportunities].
