import Hydra.Denotation.JobPublication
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

Hydra can schedule a build from an early evaluation report, recover a committed trigger and verify selected outputs at a destination. The open question is when a caller can rely on all three observations together, especially after a service or host fails.

* {ref "roadmap-running"}[Current implementation] helps you choose a working example and interpret its result.
* {ref "roadmap-evidence"}[Checked models and open specifications] separates proved guarantees from assumptions about the deployment.
* {ref "roadmap-workflow"}[First end-to-end workflow] follows a selected output through the Blueprint, from discovery to publication.
* {ref "completion-plan"}[Completion plan] sets the order of work and acceptance checks for each milestone.
* {ref "roadmap-failures"}[Next refinements] distinguishes replacing a gateway, handing over a writer and recovering after authority loss.

# Current implementation
%%%
tag := "roadmap-running"
htmlSplit := .never
%%%

On Linux with flakes and a running Nix daemon, run `nix run .#hydra -- ./examples/local/deployment.json` from the checkout. Trigger `local/hello` and read `greeting.txt` at the displayed output path. This {ref "local-hydra-deployment"}[launcher] configuration keeps run history in memory and clears it on restart. To test recovery, choose the {ref "local-scheduled-comparison"}[scheduled configuration] with persistent state.

## Packaged web app

The {ref "lean-web-deployment"}[web launcher] runs the Perl UI and Lean jobset gateway. A trigger in the {ref "named-queue-deployment"}[scheduled configuration] records the selected work and either a fixed evaluator placement or a roster of eligible offers. The scheduler grants evaluation and realization separately.

Use the {ref "named-competition-check"}[single-host competition check] to see how a held slot changes the winning evaluator and worker. Replaying the trigger preserves those choices after capacity returns. The {ref "scheduled-host-competition"}[three-host test] exercises competing destinations for both kinds of work.

After a successful build, the job page can show a {bpref "scheduled-report-path"}[literal path from the report]. The path alone gives no evidence of current availability. For a path unknown until realization, the optional {bpref "scheduled-worker-result"}[worker lookup] needs the winning assignment from a successful decision. If the worker is unavailable, historical status may still be visible.

## Local orchestration and placement

For a single selection, `hydra-run schedule` reads supplied reports, `hydra-run agent` delegates admitted work to Nix and `hydra-run controller` starts eligible work as Iets reports arrive. Evaluation and work outcomes remain separate.

For a {ref "headless-admission-deployment"}[queue without a browser], the {bpref "durable-queue-admission"}[admission loop] reads registrations for both work classes. It can use an inline planner or a {bpref "remote-queue-placement"}[gRPC planner]. The reference planner takes the first fitting offers. Within its numeric limits, {bpref "highs-snapshot-advice"}[HiGHS] seeks the largest feasible count. A {bpref "phase-forecast-feed"}[forecast] can change the proposed placement within the original limits. Check the {bpref "scheduler-admission-reporting"}[grant decision] to see what the authority accepted.

On Kubernetes the {ref "warm-worker-deployment"}[warm worker example] can activate a standby on a grant or under measured pressure. The {ref "warm-worker-checks"}[worker checks] exercise configured claimants. Safety across interruption still depends on the {bpref "warm-pool-correspondence"}[relationship between the serving worker, the gate and the provider's actions].

## Evaluation on separate hosts

The {ref "remote-evaluator-deployment"}[evaluator service] supports direct and managed profiles for `iets` and `nix-eval-jobs`. The {bpref "remote-jobset-registration-recovery"}[gateway recovery sweep] resumes an exact retained attempt. In {bpref "detached-managed-evaluator-capture"}[managed mode] the capture owner can keep recording reports while the gRPC frontend is replaced. Replacing the producer itself needs a fresh attempt.

The {bpref "web-shard-orchestration"}[static sharded route] records the plan with the trigger. A positive report keeps its {bpref "sqlite-shard-positive-receipts"}[first citation] and can support a build while another producer remains open. The {bpref "sqlite-shard-parent-seal"}[parent decision] covers the finite request. Names outside that evidence stay unknown.

## Realization and publication

Choose the check by the evidence you need.

* *Did the build finish?* The {bpref "web-native-worker-realization"}[status route] records completion. Nix can exit successfully while a descendant still holds the slot. The {bpref "managed-local-nix-execution"}[execution boundary] checks quiescence before settlement.
* *Can the gateway recover the output?* The {ref "managed-publication-checks"}[test with a managed evaluator and direct worker] replaces the gateway and publishes the recorded worker result to another store on the same guest. The gateway and direct worker share SQLite state.
* *Can a separate receiver use it?* The {ref "named-retention-deployment"}[worker retention command] protects a local result. Preserve the journal and selected bytes through capture and keep the source protected through confirmation. The {ref "scheduled-receiver-checks"}[cross-host tests] check the destination closure after transfer.
* *Which job am I sending?* On the original managed `named-sqlite` worker, {ref "named-order-deployment"}[`--issue-named`] needs local access to both the scheduled registrations and the worker ledger. The first report for the name must be positive and checkpointed. Evaluation can still be open. The {bpref "named-delivery-worker-read"}[worker check] requires a winning grant without a predecessor. A replacement grant falls outside this route. The {bpref "named-delivery-issuance"}[issuer] checks the {bpref "named-delivery-attribution"}[winning offer and retained output] against the selection. Preserve the original worker receipt, pinned reference and issuance record.
* *Who initiates delivery?* An operator provisions one order at both ends and invokes the {ref "named-delivery-deployment"}[delivery command] for one retained output. While the order is pending, `--deliver-named` probes first and pushes to niks3 only if requested. Once the sender records confirmation, both `--deliver-named` and `--check-named-delivery` only ask the receiver to recheck the saved reference. Neither {bpref "named-delivery-command"}[command] releases a root. The gateway and scheduler leave order issuance and retries to the operator.

# Checked models and open specifications
%%%
tag := "roadmap-evidence"
htmlSplit := .never
%%%

A Blueprint declaration establishes a claim under its stated premises. A fixture exercises particular adapters. Connecting those adapters to the premises is a separate proof obligation.

## Discovery and replay

{bpref "job-membership"}[Historical membership] identifies the evaluation that supplied a job. Under a protected prefix, {bpref "evaluation-promotion-observations"}[promotion] preserves accepted reports and retained terminal markers. An absent name still requires certified coverage.

The reader can see a report before the Start caller hears its admission. If the history of first-use decisions behind the page is a prefix of the journal before the {bpref "evaluation-report-before-start-reply"}[confirmed Start] begins, that call must report an existing attempt. Response order alone cannot establish this. The deployment must correlate each physical call and preserve the winning journal.

## Admission and recovery

The {bpref "authority-history-safety"}[atomic grant history] maintains capacity bounds. Two controllers can each make a locally valid choice for the same last slot. Their grants need a {bpref "concurrent-grant-history"}[common order]. Recovering a {bpref "grant-receipt-replay"}[receipt] proves a historical decision. The worker must check current authority before a fresh launch.

A {bpref "named-authority-lost-claim"}[lost launch claim reply] may leave a consumed permission even if the caller never learned it could start. The {bpref "worker-replacement-settlement"}[settlement model] requires accounting for both live work and exercisable permissions. A terminal report or process exit alone cannot discharge that obligation.

## Availability at one destination

Suppose a release needs `out` and `dev` together. The receiver verifies `out`, collection removes it, then the receiver verifies `dev`. Both receipts can be valid even if the receiver never had both outputs together.

In the model, the {bpref "joint-observation-exchange"}[projected exchange] lets the caller require the entire selection in one certificate. The selection fixes which name denotes which artifact. The {bpref "joint-capture-transfer"}[capture check] compares the selected roots and their dependencies with the origin.

A shared label cannot establish simultaneous availability. The deployment must authenticate the selection and capture and justify a coherent observation. Later use requires fresh evidence or {bpref "publication-retention-contract"}[continued protection].

## Contracts still to complete

* Establish {bpref "distributed-evaluator-refinement"}[one admissible evaluation] across shards, retries and replacements, including the scope of any negative answers.
* Connect the {bpref "finite-jobset-verdict"}[aggregate verdict] to actual constituent evidence. Specify when {bpref "shared-work-reasons"}[shared work] can be withdrawn and which {bpref "standing-delivery-recovery"}[subscriber obligations] remain.
* Show that each deployed adapter preserves the observations and service guarantees promised by its {bpref "backend-substitution"}[replacement contract], including through the covered failures.

# First end-to-end workflow
%%%
tag := "roadmap-workflow"
htmlSplit := .never
%%%

Start with one job selected by name at one revision. Compare its result with a direct build of the same selection. Then ask what the receiver can read and how long it may rely on that answer.

## From a job to its selected outputs

:::group "end-to-end"
Job to publication
:::

:::theorem "ci-and-direct-realization" (parent := "end-to-end") (uses := "job-membership, realization-witness") (lean := "Hydra.JobPublication.citedResults_of_lookup, Hydra.JobPublication.image_citedResults_of_lookup, Hydra.JobPublication.citedResults_foldl_record")
For an accepted historical job lookup, projecting the results of the attributed request to their outputs gives the corresponding direct request's results. The projection keeps the same selection and acceptance conditions. Extending the accepted history preserves that demand at the original lookup.
:::

:::theorem "attributed-job-publication" (parent := "end-to-end") (uses := "ci-and-direct-realization, compose-output-lookups, reference-closure-certificate") (lean := "Hydra.JobPublication.mem_directResults_iff, Hydra.JobPublication.mem_cited_publication_iff")
An attributed publication requires one accepted historical membership, one coherent generated-output realization for all selected names, and one closed reference certificate for those outputs at the requested destination. The admissible results have exactly those witnesses.
:::

:::theorem "job-output-to-store" (parent := "end-to-end") (uses := "iets-derivation-correspondence, attributed-job-publication, joint-artifact-capabilities, nix-realization-refinement, nix-store-refinement, nix-verified-output-transfer, artifact-publication") (tags := "open-obligation")
*Open obligation.* Starting with accepted membership, interpret the job’s derivation and selected output names under that membership’s provenance. Establish one coherent realization of generated derivations and one destination observation covering those artifacts and their reference closure. Justify the advertised availability guarantee even when evaluation, realization and transfer run on different systems.
:::

:::proof "job-output-to-store" (uses := "compose-output-lookups, generated-output-publication, reference-closure-certificate, nix-cited-publication-bridge, retained-job-transfer")
*Proposed argument.* Link the {bpref "iets-derivation-correspondence"}[cited report] to its derivation and output declaration at the origin. Apply the attributed publication theorem to that selection. For {bpref "retained-job-transfer"}[transfer], check every declared reference and bind the {bpref "named-receipt-handoff"}[worker receipt] to the intended route. Establish that the receiving observation covers the full selection. For availability over an interval, account for protection throughout the handoff.
:::

:::theorem "named-delivery-deployment-refinement" (parent := "end-to-end") (uses := "attributed-job-publication, named-delivery-issuance, named-delivery-command, named-delivery-retention, named-delivery-echo, named-receipt-transfer, publication-retention-contract") (tags := "open-obligation")
*Open obligation.* Establish that each confirmed order, including one recovered after a lost reply, traces to the authorized assignment and the intended receiving authority. For local issuance, justify the link between the pinned run, the accepted job at its revision and the registration and worker histories. A forked restore can reuse the same identifiers. Authenticate the original worker report and its separately pinned source reference. Show that the protected issuance record binds this evidence to the selected output and winning grant across recovery. Two assignments can produce identical bytes. The order alone omits the job citation.

Provision the same immutable order at both ends and authenticate the channel to the designated receiver. Show that each confirmation reflects a fresh check of its active root and entire closure. A peer can echo a new challenge with an old report. Preserve both histories, including releases, through the covered failures. Keep the source protected through confirmation. For later use, justify continued protection at the receiver or obtain a fresh observation.
:::

## Configured web jobset

:::group "running-jobset"
Configured jobset execution
:::

:::theorem "web-jobset-publication" (parent := "running-jobset") (uses := "job-output-to-store, early-job-admission, report-materialization-runtime, remote-discovery-refinement, evaluation-start-transport-refinement, jobset-gateway-transport-refinement, assignment-grant-recovery, request-policy-refinement, publication-acknowledgment-refinement") (tags := "open-obligation")
*Open obligation.* Relate a configured web jobset and its durable trigger to observed publication of a selected output. After a gateway replacement, recover outstanding work from retained authority and resume the same attributed attempt when its evaluator is available. Show that an eligible selected positive can reach realization while the evaluator remains open, and that the web observation cites the exact decision and publication evidence after a covered failure.
:::

:::proof "web-jobset-publication" (uses := "remote-jobset-registration-recovery, gateway-retained-publication, scheduled-evaluator-selection, scheduled-journal-route, scheduled-journal-observation, scheduled-worker-result")
*Proposed argument.* Tie the trigger, first citation, dispatch, decision and publication receipt to one request. Recover the trigger’s original offers and identify the winning journal. Verify the selected citation and the authority for the decision at commit. A seal on the first page can describe rows that the reader has yet to receive.

Authenticate the winning dispatch behind a {bpref "scheduled-worker-result"}[worker path]. Establish publication separately. If the reply is lost, preserve uncertainty until the authority answers. If revocation is permitted, also establish the {bpref "guarded-outcome-refinement"}[order of replacement and resolution].
:::

## Replication and continued service

:::theorem "replicated-web-jobset-publication" (parent := "running-jobset") (uses := "web-jobset-publication, recoverable-dispatch-refinement, worker-execution-refinement, database-failover-refinement") (tags := "open-obligation")
*Open obligation.* Preserve the configured jobset's observations when gateways contend, workers are replaced, or the persistence authority changes. Check shared capacity at the grant, preserve the charge on an uncertain physical attempt, and establish the surviving committed prefix before the successor serves authoritative reads. A deployment that updates a mutable publication name also needs the {bpref "mutable-publication-refinement"}[destination guard].
:::

:::theorem "replicated-jobset-service" (parent := "running-jobset") (uses := "replicated-web-jobset-publication, scheduler-progress, partition-promotion-provider-refinement, replay-unacknowledged-delivery, trace-equivalence-allows-deadlock") (tags := "open-obligation")
*Open obligation.* In a deployment promising service after loss of a control-plane host, specify the covered failures, surviving authorities, available evidence, fair retry and intervals of compatible capacity. Once these conditions hold, show that every outstanding request in a promised class eventually advances to its policy's resolution and that surviving replicas can accept fresh work. Cover a producer paused after an eligible report and an attempt whose reply was lost. If success is promised, establish the additional assumptions needed to realize and publish the selected output.
:::

# Completion plan
%%%
tag := "completion-plan"
htmlSplit := .never
%%%

Use one jobset with two successive source revisions. Include an early job, a delayed sibling, a shared prerequisite and an output whose path becomes known only during realization. Keep this workload fixed when changing one component.

## Delivery order

1. *Reproduce the scheduled build.* Trace both grants and the actual launches from a browser trigger to a selected output. Compare the result with a direct build of the same selection.
2. *Move the work.* Run the same case locally and across independent hosts. Substitute one planner, transfer path, persistence authority or notification adapter at a time.
3. *Keep serving through a failure.* Lose a host while work remains charged. Recover the original request and admit fresh work through unchanged ingress. See {ref "roadmap-failures"}[the failure cases] for the authorities that must survive.

## What still separates the examples from the goals

The {ref "scheduled-cross-host-checks"}[cross-host comparisons] connect two evaluators to scheduled builds. For each provider the tests change the source and profile between runs of the same jobset. The gated variants drop the first trigger response after commit and restart the gateway with the registry intact. Replaying that token after the second run must recover the original binding and leave the second run visible as the latest.

The {ref "scheduled-niks3-checks"}[niks3 fixture] invokes the local issuer for one selected output per provider. The driver takes the worker reference from the original retention report and checks it again after collection. It requires rejection of a different job with the same dotted spelling and checks that repeating issuance preserves the order and local record. It retries after the publisher reports failure despite a successful upload. To exercise {bpref "named-receipt-handoff"}[handoff] recovery, the driver restores only the sender’s pending record and requires a fresh confirmation with niks3 offline.

The next milestone is to {bpref "named-delivery-deployment-refinement"}[preserve attribution across a restart] and recover pending deliveries without the test driver. Interrupt the issuer after it saves its record. Recover the same order for that run even after a later run produces identical bytes. Interrupt the {bpref "named-output-handover"}[local handover] and account for provisional roots on restart. Compare the signed cache with bounded direct transfer between Nix daemons. Interrupt a transfer in flight. After separately authorized source collection, recheck the destination independently. Then remove its protection to distinguish historical success from current availability.

## Integration checks

Repeat the two revisions under these conditions.

* *Cold stores.* Grant evaluation before {bpref "evaluator-input-staging"}[input staging]. Take the origin offline, stage from a verified replica and stop the replica. Start the builder without the selected derivation or output, with output substitution disabled. Verify that the builder imports the cited derivation through a separate cache.
* *Spare capacity.* Hold back the sibling until the worker protects the selected closure. Check that the shared prerequisite was absent before the first dispatch and available for the second.
* *One shared slot.* Observe the wait, unblock the sibling and require evaluator settlement before the build can start. Both requests must finish.
* *No artificial gate.* Use the {ref "scheduled-paired-live"}[live comparison] to observe which job becomes eligible first. Report order and overlap can vary. The wrapper marker precedes Nix. Measure physical starts separately from driver observations.

## Compare evaluators on the same inputs

Start with the {ref "evaluator-comparison-check"}[small comparison] and the {ref "full-release-streams"}[whole-release streams]. Pin the source, arguments, evaluation context and store dependencies. Compare segmented names, diagnostics, derivations, systems and named outputs, including unresolved paths. Record incomplete traversal and warning differences even when all selected jobs agree.

Run both provider orders. Vary cache warmth and worker budget separately. Record time to first usable report, actual build start, evaluation end, CPU, peak memory and transfer volume. Preserve missing measurements. Compare the whole run with static shards, then repeat with delegated and replaced subtrees. Challenge the combined result with a missing producer and incompatible answers.

## Schedule and execute both kinds of work

*Resume discovery.* Put the selected job on page two with a one-report limit. Start a fresh `--once` process per visit. Lose a registration reply after commit. Require the {bpref "named-report-visit"}[report consumer] to recover the same key and first citation, including after evaluator capacity is released.

*Test admission under contention.* Give both planners the {bpref "placement-snapshot-interface"}[same offers]. Change eligibility after planning, race two controllers for the last unit and lose a grant reply. Check current eligibility and capacity at grant time. Recover the original grant without a second launch. Revisit an older deferred request during continuous arrivals.

*Measure placement.* Compare placement with and without forecasts under the same hard limits. Reverse background load without changing offers. Replace a meter between readings and check fallback. Compare {ref "worker-locality-deployment"}[input estimates] with actual traffic when several jobs share inputs. Vary store contents between probes and dispatch. For both planners, measure planning, validation, waiting and execution separately as offers, selections and resources grow.

## Make the local workflow repeatable

Reproduce the {ref "local-scheduled-comparison"}[scheduled greeting] from a fresh account on NixOS and a second Linux distribution with Nix. Restart after trigger acceptance, change the configured evaluator and retry. Check the original provider on replay and the new provider on a fresh run.

Expose each run’s diagnostics, pending reason and publication evidence through the same commands used by the Perl UI. Test two requests sharing one build, withdrawal of one reason and {bpref "notification-subscriber-recovery"}[separate subscriber acknowledgements] after replacement. For a release, check the {bpref "release-policy-correspondence"}[complete inventory and common destination view] before claiming all required members are available together.

## Survive loss of a host

The {ref "kubernetes-failure-checks"}[Kubernetes checks] include loss of the answering gateway and writer host with the trigger response unread. The survivor must recover that run and accept another trigger. A different jobset uses independent capacity. The builder-loss case retains the charge and leaves the attempt unresolved after reboot.

Extend these checks to competing jobsets sharing capacity. Recover or fence the missing producer, account for delegated work and require a subsequent build to use the released slot. Test loss of the journal disk separately from reboot with retained data.

## Parallel work and remaining evidence

The scheduled comparison can use fixed eligible workers. Develop fleet discovery, transfer alternatives and physical measurement in parallel. The {bpref "queue-recording-forecast"}[recording adapter] needs comparable histories and trusted attribution to the measured workers. Check that {bpref "usage-provider-partitions"}[meter records] cover each physical increment once across restarts and retries. A zero CPU delta over one measured interval says nothing about an unmeasured interval.

## Establish the evidence for each claim

For each operation identify the observation, the authority that coordinates concurrent callers and the choices an adapter can vary. Relate the {ref "protocols"}[projected sessions] to the actual local and remote calls under retry, disconnection and restart. Include a positive execution and a counterexample with one premise removed. Test progress separately under explicit service assumptions. For {bpref "controller-worker-trace-refinement"}[worker control], split identical replies across different reads within one byte budget and deadline. Preserve refusals and recover uncertain operations by identity.

## Review and release

Use the {ref "parallel-review"}[independent review process] for each change and the assembled workflow. On the same revision run the {ref "verification"}[packaged checks], {ref "check-jobset-commands"}[scheduled jobset cases including competition and repair] and {ref "check-comparison-commands"}[evaluator and cross-host comparisons]. For continued service add {ref "check-loss-commands"}[writer, evaluator and builder loss and both concurrent gateway cases]. Record the exact failures exercised, recovery times and untested premises. Rebuild the manual and inspect declaration links, generated diagrams and open prerequisites for the release claims.

# Next refinements
%%%
tag := "roadmap-failures"
htmlSplit := .never
%%%

Choose a recovery case by the authority that can still answer. Each step needs stronger evidence about who may write and which decisions survived.

## Fixed writer with replaceable gateways

Keep the registry, worker and journal available. The `postgres-native-worker-gateway` fixture replaces a gateway while the writer remains reachable. Replay recovers the trigger and terminal result, and the worker releases its slot after quiescence.

Next, interrupt the {ref "remote-evaluator-deployment"}[remote workflow] after the first attributed report and again after publication commits. Require a replacement gateway to recover that citation and decision. Change the address of the same service separately from replacing the registry behind an unchanged address.

## Cooperative authority handoff

The {bpref "authority-handoff-history"}[handoff model] closes the old writer to obtain a final protected prefix. The successor must apply that prefix before publishing its route. If the old writer cannot close or its cutoff is unavailable, this protocol stays pending.

The {ref "routed-realization-deployment"}[routed PostgreSQL example] uses an independent SQLite route ledger. One direct promotion preserves the consumed claim and allows the successor to record settlement of a live builder. The example provides status only. Extend it to retained artifact evidence and the other authorities required for {bpref "replicated-web-jobset-publication"}[replicated publication].

## Fenced topology across authority loss

When the writer is unreachable, require an {bpref "partition-promotion-cut"}[independent fence and a recoverable protected prefix]. Keep a cached client and a remote execution active during promotion. Reject attempts to authorize new work under the closed epoch. Account for delayed replies to calls authorized before closure. A mutable publication name also needs a {bpref "destination-publication-authority"}[fence at the destination].

Repeat the workflow through stable ingress. Lose each authority, worker, source store and route separately before combining failures. Demonstrate recovery of outstanding operations and service for new ones without a manual route change.

## Backend substitution

The {bpref "finite-backend-substitution"}[finite composition result] covers a modeled client. Compare deployed alternatives under the same failures, including effects whose replies were lost. Replace notification hints while keeping authoritative reads and receipts fixed. Verify that reconciliation still progresses with every hint missing.

Keep Lean orchestration independent of platform-specific supervision, telemetry and transport. The {ref "distribution-study"}[distribution study] identifies candidates for separate checks. Repeat the same provider checks on a real Darwin host, including missing measurements, and state which capabilities require a remote provider.

## Safety and progress

Keeping an uncertain attempt charged can be safe indefinitely. To establish {bpref "replicated-jobset-service"}[continued service], restore the authorities, retry fairly and provide an interval when an eligible worker has capacity. The {bpref "paged-first-fit-progress"}[selection bound] and {bpref "bounded-prepared-grant-progress"}[grant retry bound] depend on those opportunities reaching the caller. Capacity that returns only {bpref "missed-page-budget"}[between visits] can leave a request waiting forever. Check that the original outstanding request advances after recovery.
