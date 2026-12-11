import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Status and roadmap" =>
%%%
tag := "status"
%%%

The design centers on what callers can establish from partial discovery, realization outcomes, and durable observations. The first end-to-end obligation is to justify that a discovered job leads to a usable named output in a specified destination. One VM execution follows two selected outputs through independent evaluation, controller recovery, and remote realization while evaluation remains open.

# Checked models and open specifications

The Blueprint attaches Lean declarations to individual claims. The prose specifications mark the parts that still need formal definitions or preservation laws.

* *Evidence and discovery.* Lean checks finite supports and {bpref "job-membership"}[historical membership] indexed by invocation. Equal effective inputs can have distinct histories. {bpref "evaluation-promotion-observations"}[The promotion law] preserves covered reports and retained terminal markers when the serving history extends the protected prefix through promotion. Absence still requires certified coverage. The evaluator correspondence must establish provenance and coverage.
* *Realization and destinations.* Lean checks {bpref "compose-output-lookups"}[lookup composition], the joint witness for selected names, and {bpref "addressed-closure-certificate"}[closure certificates] that require every declared reference to resolve in one destination observation. {bpref "store-retention-versus-closure"}[Pointwise retention and retention of exact identities] are different guarantees. Which external runs supply admissible witnesses, how adapters establish a complete view, and how mutable names change remain open.
* *Requests and standing policies.* Lean checks immutable terminal decisions, rejection of stale attempts, and {bpref "grant-receipt-replay"}[receipt replay]. {bpref "completion-promotion-observations"}[The completion promotion law] preserves covered decisions and exact grant receipts when the promoted and serving histories carry the protected prefix. A durable adapter for the {bpref "evidenced-completion-store"}[success-evidence interface] remains open. Standing evaluation distinguishes rechecks from a promise to evaluate every revision. Withdrawal, aggregate judgments, retention, and subscriptions remain policy specifications.
* *Scheduling.* Lean checks {bpref "selected-job-admission"}[one-output admission] and {bpref "realization-registration-replay"}[stable registration before a grant]. Two valid plans can compete for {bpref "stale-placement-race"}[the same last slot]. A successful fresh grant commits capacity and assignment together, and a capacity refusal leaves the original proposal available for retry. The {bpref "worker-start-replay"}[start law] permits at most one physical start per execution identity. {bpref "worker-settlement-quiescence"}[Settlement] depends on quiescence and accounting for exercisable permissions.
* *Sessions and choreography.* Lean checks role-local paths for {bpref "worker-completion-session"}[worker completion], {bpref "remote-evaluation-page-session"}[report paging], {bpref "report-registration-session"}[registration before checkpoint], and {bpref "placement-caller-session"}[placement advice]. Finite traces cover {bpref "early-dispatch-trace"}[early dispatch], {bpref "report-registration-exchange"}[registration], and {bpref "reserved-grant-runtime-trace"}[observed grants given per-reply evidence]. {bpref "grpc-placement-session-refinement"}[Native placement correspondence], general {bpref "completion-session-refinement"}[asynchronous correspondence], and {bpref "scheduler-progress"}[progress under churn] remain open.

# Current implementation

`hydra-run schedule` reads supplied reports for one selected job output. `hydra-run agent` delegates an admitted output to external Nix. `hydra-run controller` uses `iets` through the {bpref "evaluator-report-interface"}[evaluator interface] and starts work as soon as an accepted report supports admission. It returns evaluation and work outcomes separately. The Lean library also exposes {bpref "nix-derivation-handoff"}[separate-store realization], replayable {bpref "selection-registration-interface"}[pre-grant registrations], and a {bpref "bounded-dispatch-reconciliation"}[bounded concurrent sweep] that checks each current dispatch before starting work. An assigned evaluation can acquire a journal for its attempt and expose reports before its terminal outcome.

`hydra-scheduler` serves {bpref "grpc-snapshot-planner"}[standalone gRPC placement] for both classes of work. The {bpref "scoped-grant-admission-loop"}[admission loop] recovers and submits exact proposals using caller-supplied observations, authorization, and wakes. Production wiring still needs live capability and demand collection, current policy checks at authority, and worker admission and settlement.

The {ref "lean-web-deployment"}[web launcher] starts the Perl app and Lean jobset gateway together. The `jobset-gateway` VM passed for configured jobs, triggers, and rendered results through the actual web routes. The `jobset-distribution` VM passed for native gRPC staging and realization on two worker stores while discovery remained open. It checked the selected outputs and their dependency closures at the workers reported by the site.

The {ref "remote-evaluator-deployment"}[native evaluator app] serves configured Iets profiles and durable report pages. A two-guest VM exercised starts, replay, and page recovery after evaluator restart. The remote gateway path binds triggers to that evaluator authority and records accepted work and terminal decisions. The standalone realization worker exposes the native control operations. Integrating the remote web path, durable publication evidence, and worker supervision remains deployment work.

The {ref "verification"}[fixtures] exercise split-store realization, contested grant recovery through SQLite and PostgreSQL, and replay after controlled PostgreSQL promotion. Two native planning calls compete for one SQLite slot. The worker fixture loses admission and start replies while one live worker retains its launch records. Adjacent Nixpkgs revisions exercise the real release jobset. {bpref "backend-refinement"}[Backend correspondence] and {bpref "replicated-controller-refinement"}[replicated control] cover histories beyond these executions.

# First end-to-end workflow

Start with one accepted job and follow the selected output through one generated derivation into a named store. The proof must preserve which input observation and evaluation supplied the job, which realization supplies each selected output, and what the destination promises to serve. A direct request offers a comparison under the same resolution and output selection.

:::group "end-to-end"
Job to publication
:::

:::theorem "ci-and-direct-realization" (parent := "end-to-end") (uses := "job-membership, realization-witness")
Project a CI build result to its requested outputs.
Given the same derivation resolution, named output selection, and acceptance context, its realization demand has the same results as the corresponding direct request.
The CI request additionally requires evidence of the job's membership in the requested evaluation.
:::

:::theorem "job-output-to-store" (parent := "end-to-end") (uses := "iets-derivation-correspondence, ci-and-direct-realization, nix-realization-refinement, nix-store-refinement, nix-output-transfer, artifact-publication")
Starting with accepted membership, interpret the job's derivation and the requested output names under that membership's provenance. Resolve generated derivations in a coherent witness and establish that the requested artifacts and their reference closure are accessible in the named destination for the advertised availability guarantee.
Show that composing the adapters yields the publication of those artifacts under that guarantee. Justify that the evaluation report, build witnesses, and destination observation describe the same selected artifacts, including when evaluation, realization, and transfer run on different systems.
:::

:::proof "job-output-to-store" (uses := "compose-output-lookups, generated-output-publication, reference-closure-certificate")
The lookup composition law connects the output selections in one coherent interpretation. Once the generated derivation resolves, the publication law reduces the selected outputs to one joint closure check. A certificate can justify that check by containing the selected roots and being closed under outgoing references in one destination observation. The backend correspondences must establish that the evidence satisfies these premises and justify any advertised retention or durable release decision.
:::

# Next refinements

The first workflow depends on evaluator, realization, and store correspondence together. Authority recovery and session safety can advance against their interfaces as the durable controller is built.

* *Discovery.* The {bpref "iets-evaluation-journal"}[Iets journal] captures raw reports and the {bpref "grpc-evaluation-journal-page"}[native Lean RPC] reads committed pages remotely. Establish which observations justify report identity, citation, and coverage across covered failures. Connect the recovered registration inventory to a scheduler that checks each intent's current eligibility for a first grant. See {bpref "iets-discovery-refinement"}[evaluator correspondence] and {bpref "remote-discovery-refinement"}[remote discovery].
* *Realization and store.* Interpret observed Nix builds as coherent named bundles. Prove generated derivation lookup preserves the selected identities and that a destination observation supplies the complete closure at the promised point or interval. See {bpref "nix-realization-refinement"}[realization correspondence] and {bpref "nix-store-refinement"}[store correspondence].
* *Authority and delivery.* Interpret live inventory reads, races, lost replies, and recovered dispatches as legal histories. Protect exposed reports and decisions, fence replaced writers, and serve reads from a history that carries the protected observations. Fence stale effects at mutable destinations where policy requires it. See {bpref "assignment-grant-recovery"}[grants], {bpref "database-failover-refinement"}[authority promotion], and {bpref "recoverable-dispatch-refinement"}[dispatch].
* *Orchestration.* Connect recovered proposals to current eligibility and capacity for evaluation and realization. Relate worker start and settlement to complete accounting across worker restart and external execution. Relate deployed exchanges to the session paths and state progress under explicit connectivity, capacity, callback termination, and fairness assumptions. See {bpref "worker-execution-refinement"}[worker correspondence], {bpref "discovery-session-refinement"}[discovery sessions], and {bpref "scheduler-progress"}[scheduler progress].
* *Web deployment.* Exercise durable trigger replay, remote evaluation, and native gRPC realization from the site. Tie stored output and publication evidence to the accepted realization and keep it readable after a covered failure. Connect the worker-control service to scheduler authority, capability discovery, and epoch-aware settlement. See {ref "lean-web-deployment"}[web UI and Lean control plane].
