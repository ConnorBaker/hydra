import HydraDocs.Publishing.OpenObligations
import HydraExecutionLaws.JobsetFlow
import HydraExecutionLaws.JobPublication
import HydraExecutionLaws.JobPublication.Capabilities
import HydraExecutionLaws.JobPublication.Reads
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

Hydra’s components expose the observations needed to select work, grant capacity, execute requests and publish results. The {ref "interfaces"}[interfaces] define those observations. The {ref "protocols"}[protocols] constrain their exchanges, and the {ref "implementations"}[implementations] provide interchangeable adapters where their guarantees agree.

:::table +header
* * Scope
  * Status
* * {ref "roadmap-evidence"}[Specification]
  * Checked models cover discovery, grants and joint observation under explicit premises.
* * {ref "roadmap-running"}[Implementation]
  * Early builds, committed trigger recovery and selected transfers run in tested configurations.
* * {ref "verification"}[Package boundaries]
  * Entry points build against their selected imports. Shared contracts, protocol implementations and provider composition have separate owners.
* * {ref "roadmap-workflow"}[Conformance]
  * Open. The deployed services must preserve those observations together.
* * {ref "completion-plan"}[Acceptance]
  * Repeat one workload across substitutions and {ref "roadmap-failures"}[authority failures].
:::

# Current implementation
%%%
tag := "roadmap-running"
htmlSplit := .never
%%%

## Local orchestration and placement

:::table +header
* * Operation
  * Behavior
* * `hydra-run schedule`
  * Reads supplied reports for one selection.
* * `hydra-run agent`
  * Delegates admitted work to Nix.
* * `hydra-run controller`
  * Starts eligible work during Iets reporting. Evaluation and build outcomes remain separate.
* * {ref "headless-admission-deployment"}[Headless queue]
  * The {bpref "durable-queue-admission"}[loop] reads both classes of registrations and plans inline or over {bpref "remote-queue-placement"}[gRPC].
* * Placement
  * The reference planner takes the first fitting offers. {bpref "highs-snapshot-advice"}[HiGHS] seeks the largest feasible count within its numeric limits.
* * Admission
  * {bpref "phase-forecast-feed"}[Forecasts] can change placement within hard limits. A {bpref "scheduler-admission-reporting"}[grant] reserves capacity. Launch still requires current permission.
* * {ref "executor-directory-interface"}[Executor membership]
  * The registration contract has its own Lean package. Deployments choose memory, fixed rosters or {bpref "postgres-executor-directory"}[shared PostgreSQL] with optional {bpref "kubernetes-refresh-admission"}[Kubernetes refresh].
* * {ref "warm-worker-deployment"}[Kubernetes standby]
  * Grants or measured pressure can activate {ref "warm-worker-checks"}[configured workers]. After interruption the {bpref "warm-pool-correspondence"}[gate must agree with the serving worker and provider actions].
:::

## Evaluation on separate hosts

* {ref "remote-evaluator-deployment"}[Direct and managed profiles] support `iets` and `nix-eval-jobs`. {bpref "remote-jobset-registration-recovery"}[Recovery] can resume an open attempt when its journal and producer remain available. {bpref "detached-managed-evaluator-capture"}[Managed capture] survives gRPC frontend replacement. A lost producer with an incomplete journal requires a new attempt. The paired reboot test recovers a completed journal from the original disk.
* {bpref "web-shard-orchestration"}[Static sharding] persists the plan with the trigger. A {bpref "sqlite-shard-positive-receipts"}[first positive citation] can support a build during sibling discovery. The {bpref "sqlite-shard-parent-seal"}[parent verdict] covers the finite request. In an ordinary unreserved profile, an {bpref "web-shard-replacement"}[explicit replacement] can change the authority of one chunk while preserving the original run and selected realization. The registry and origin evidence must survive.

## Realization and publication

* *Completion.* The {bpref "web-native-worker-realization"}[status route] records completion. A descendant can hold capacity after Nix succeeds. {bpref "managed-local-nix-execution"}[Managed settlement] checks quiescence.
* *Recovery.* The {ref "managed-publication-checks"}[managed evaluator test] replaces the gateway and publishes a recorded result to another store on the same guest. Gateway and direct worker share SQLite.
* *PostgreSQL evidence.* The fixed-writer VM replaces the worker and gateway during a detached build and verifies the original result, exact release and receiving closure. The {bpref "web-routed-postgres-evidence"}[routed mode] adds guarded writer promotion with the same completion and publication history.
* *Retention.* {ref "named-retention-deployment"}[Local protection] requires the journal and selected bytes through capture, then source protection through confirmation. {ref "scheduled-receiver-checks"}[Cross-host tests] check the transferred closure.
* *Issuance.* {ref "named-order-deployment"}[`--issue-named`] reads local registrations and the worker ledger on the original managed `named-sqlite` worker. The first report for the name must be positive and checkpointed. Evaluation may remain open. A {bpref "named-delivery-worker-read"}[winning grant] must have no predecessor. The {bpref "named-delivery-issuance"}[issuer] checks the {bpref "named-delivery-attribution"}[offer and retained output] against the selection. `--resume-named` recovers the original request and receipt from the protected issuance record and rechecks both histories and live retention.
* *Delivery.* The operator provisions both ends with one {ref "named-delivery-deployment"}[order] per retained output. Retry manually or use a {bpref "named-delivery-reconciliation-report"}[timer] over a protected inventory. While pending, `--deliver-named` probes first and transfers through the configured cache or daemon socket only on request. After confirmation, both `--deliver-named` and `--check-named-delivery` only ask the receiver to recheck the saved reference. Neither {bpref "named-delivery-command"}[command] releases roots.
* *Build notices.* The SQLite gateway and the {bpref "postgres-build-decision-source"}[fixed PostgreSQL gateway] can {bpref "build-decision-notification-projection"}[reconstruct historical decisions] for independent subscriber inboxes. The {ref "check-paired-build-notifications"}[paired inbox check] compares separate deployments with a SQLite or PostgreSQL subscriber inbox. Each reopens the gateway between two ordinary jobset revisions and verifies the same selected outputs. The inbox receipt confirms admission. Plugin execution and external delivery require separate evidence.

## Example deployments

* The {ref "local-build-ingress-deployment"}[build ingress] registers operator-approved requests through gRPC. Clients can replay a receipt and observe the winning grant and its charge.
* The {ref "lean-web-deployment"}[local launcher] combines a Perl UI with the Lean jobset gateway. The {ref "named-queue-deployment"}[scheduled profile] gives evaluation and realization separate grants. The {ref "scheduled-host-competition"}[three-host fixture] exercises both competitions and their recovery.

# Checked models and open specifications
%%%
tag := "roadmap-evidence"
htmlSplit := .never
%%%

## Discovery and replay

{bpref "job-membership"}[Membership] identifies the historical evaluation. {bpref "evaluation-promotion-observations"}[Promotion] preserves accepted reports and retained terminal markers under prefix protection. Absence requires certified coverage.

A {bpref "evaluation-report-before-start-reply"}[confirmed Start] reports an existing attempt if a nonempty accepted page and its marker agree with a protected prefix of that attempt’s first-use history before the call begins. A page can arrive before the reply even when the original Start admits a fresh attempt.

## Admission and recovery

* {bpref "authority-history-safety"}[Atomic grants] respect capacity. Two local decisions can consume the last slot twice without a {bpref "concurrent-grant-history"}[common order].
* {bpref "grant-receipt-replay"}[Replay] proves a historical grant. Fresh launch requires current authority.
* Launch permission may be consumed despite a {bpref "named-authority-lost-claim"}[lost claim reply]. {bpref "worker-replacement-settlement"}[Settlement] must account for live work and exercisable permissions even after a terminal report or process exit.

## Availability at one destination

The {bpref "joint-observation-exchange"}[exchange] lets the caller require one certificate for the entire mapping of names to artifacts. {bpref "joint-capture-transfer"}[Capture] compares roots and dependencies with the origin. Authenticate the selection and capture, establish one coherent observation and require fresh evidence or {bpref "publication-retention-contract"}[protection] for later use.

*Counterexample.* Verify `out`, collect it, then verify `dev`. Both receipts can share a label although the outputs never coexist.

## Contracts still to complete

* {bpref "distributed-evaluator-refinement"}[Discovery]. Establish one admissible evaluation across shards, retries and replacements. Bound negative answers by coverage.
* {bpref "finite-jobset-verdict"}[Aggregation]. Derive the verdict from constituent evidence. Specify withdrawal of {bpref "shared-work-reasons"}[shared work] and surviving {bpref "standing-delivery-recovery"}[subscriber duties].
* {bpref "backend-substitution"}[Substitution]. Prove each deployed adapter preserves promised observations and service through covered failures.

# First end-to-end workflow
%%%
tag := "roadmap-workflow"
htmlSplit := .never
%%%

## From a job to its selected outputs

:::group "end-to-end"
Job to publication
:::

:::theorem "ci-and-direct-realization" (parent := "end-to-end") (uses := "job-membership, realization-witness") (lean := "Hydra.JobPublication.citedResults_of_lookup, Hydra.JobPublication.image_citedResults_of_lookup, Hydra.JobPublication.citedResults_foldl_record")
Fix the invocation, job name, request and facts. If historical lookup returns the source and job, projecting away the source gives exactly the direct results for that source and job. Extending the accepted history preserves this demand.
:::

:::theorem "attributed-job-publication" (parent := "end-to-end") (uses := "ci-and-direct-realization, compose-output-lookups, reference-closure-certificate") (lean := "Hydra.JobPublication.mem_directResults_iff, Hydra.JobPublication.mem_cited_publication_iff")
An attributed publication is admissible exactly when three witnesses agree.

1. Historical lookup binds the job name to the cited source and job.
2. One allowed interpretation resolves the generated derivation chain and supplies all selected outputs.
3. One certificate accepted at the destination contains those outputs and resolves every reference within the certificate.
:::

:::theorem "proposal-attribution" (parent := "end-to-end") (uses := "standing-evaluation-evidence, rotating-admission, causal-admission-safety, membership-history, attributed-job-publication") (lean := "Hydra.JobsetFlow.History, Hydra.JobsetFlow.Input, Hydra.JobsetFlow.proposal_attribution")
Suppose each rotating proposal takes effect in the next frame. For one proposal, let history accept the evaluation prefix and let the request permit its source and effective inputs. The next frame has the live assignment. Counting that prefix as evaluation evidence discharges the evaluation request. The recorded invocation and name identify the same source and job.

For the selected direct output, cited publication holds exactly when the answer is admissible and its artifacts are usable together at the destination. The grant alone establishes neither execution nor availability.
:::

The {bpref "web-jobset-publication"}[gateway] must still connect this request to the actual trigger.

:::definition "publication-reads" (parent := "end-to-end") (uses := "service-denotation, service-prefixes") (lean := "Hydra.JobPublication.reads")
For a successful publication, a caller pins the source and asks for selected output names in order. The replies are prefixes of the values supplied by one attributed answer. Without an answer for that source there are no such prefixes.
:::

:::theorem "published-output-reads" (parent := "end-to-end") (uses := "publication-reads, attributed-job-publication, ci-and-direct-realization") (lean := "Hydra.JobPublication.mem_reads_iff, Hydra.JobPublication.published_reads_iff")
Start from a positive lookup and allow any further membership records. Ask only for selected names, covering each at least once. A complete exchange is permitted exactly when the pinned source matches the original, one interpretation admitted for that source and job resolves the chain and supplies every reply, and each returned root is usable at the same destination observation. These checks establish one answer and joint usability. An empty selection still requires chain resolution.
:::

:::theorem "repeated-output-omission" (parent := "end-to-end") (uses := "publication-reads") (lean := "Hydra.JobPublication.duplicate_hides_missing_output")
Two reads of the first output agree with the sole interpretation and return a usable root. The second selected output is unavailable. Counting two replies would miss the omission.
:::

:::theorem "published-reads-after-collection" (parent := "end-to-end") (uses := "published-output-reads, retained-job-transfer, completion-without-publication") (lean := "Hydra.JobPublication.published_reads_after_collection_iff")
Fix the citation, request and evidence. Query every selected name at least once. Suppose collection only removes accepted artifacts, leaving declarations and address resolutions fixed. The same exchange is permitted afterwards exactly when it was permitted before and collection misses the entire reference closure of the replies, including the replies themselves.
:::

Suppose {bpref "repeated-output-omission"}[one interpretation] supplies both selected outputs and no other interpretation is allowed. Read only the first twice. Collect the second, which the first does not need. The replies still have their whole closure, yet the original selection is unavailable. A request selecting only the first output can still succeed.

The {ref "scheduled-receiver-checks"}[receiver check] separates loss of a pin from loss of artifacts. While the bytes remain usable, a retention check can already fail. After collection, justify the fixed bindings or establish {bpref "published-output-reads"}[fresh usability] at the new observation.

:::theorem "observed-job-family" (parent := "end-to-end") (uses := "attributed-job-publication, joint-artifact-capabilities, retained-job-transfer") (lean := "Hydra.JobPublication.publication_calls, Hydra.JobPublication.recordedDestination, Hydra.JobPublication.family_closure, Hydra.JobPublication.usable_at_cut_iff, Hydra.JobPublication.observed_family_iff")
Fix an accepted invocation and job name. Use the historical input and job to determine the root derivation, generated output chain and complete selection of terminal names. A successful {bpref "joint-artifact-capabilities"}[publication call] identifies the realization reply and the ensuing read of the exact set of selected artifacts at the requested destination. Names may alias.

Require the actual realization reply to supply an allowed interpretation for that input, job and evidence. Its successful classifications of generated artifacts must agree with the classifier for the same input and job. Interpret the destination reply at one receiving observation. For each artifact reachable from the selection in the reply, require agreement on its declared addresses and their resolutions.

Then the named answer is an {bpref "attributed-job-publication"}[attributed publication] there exactly when the receiver accepts the union of the recorded closures of the selected outputs. This includes the roots. Unrelated certificate rows need no physical interpretation. For an empty selection, the chain must still resolve.
:::

:::proof "observed-job-family"
Recover the two provider calls with the state between them. The checked interpretation supplies the terminal derivation and the artifact for each name. Restrict the certificate to objects reachable from those artifacts. Every declared address still resolves inside that set. Agreement gives a {bpref "retained-job-transfer"}[transfer] with that exact set as the receiving acceptance set. Hence the physical and recorded closures coincide. Actual acceptance of this set is necessary and sufficient. Each reachable object has a path from some selected name, even when several names share the object.
:::

:::theorem "swapped-generated-outputs" (parent := "end-to-end") (uses := "observed-job-family") (lean := "Hydra.JobPublication.swapped_generated_outputs")
Take two derivations. One assigns two names to two distinct artifacts. The other swaps the assignments. Follow one output of the first derivation as a generated derivation. Classifying its artifact as the first or the second derivation yields the same set of selected roots. Both selections check under their respective classifiers. The first named answer is inadmissible under the second classifier even with the same interpretation. Comparing the root set at the receiver cannot recover this part of the provenance.
:::

:::theorem "job-output-to-store" (parent := "end-to-end") (uses := "iets-derivation-correspondence, observed-job-family, swapped-generated-outputs, nix-realization-refinement, nix-store-refinement, nix-verified-output-transfer, artifact-publication, native-job-at-destination") (tags := "open-obligation")
*Open obligation.* For the {bpref "observed-job-family"}[joint capability call], bind the actual build and store contexts to the cited request and physical receiver. Establish the provider premises, including the {bpref "swapped-generated-outputs"}[classifier] and acceptance of the entire reachable set at the same cut. The {bpref "native-job-at-destination"}[ordinary native route] links one selected output to a retained receiving observation under explicit history and store premises. Establish those premises in deployment. Interpret the derivation and output names under the accepted membership’s provenance. Establish one coherent realization of generated derivations and one observation of the artifacts and reference closure at the destination. Justify advertised availability across evaluation, realization and transfer systems.
:::

:::proof "job-output-to-store" (uses := "compose-output-lookups, generated-output-publication, reference-closure-certificate, nix-cited-publication-bridge, retained-job-transfer, published-output-reads, named-receipt-handoff, native-shared-publication, scheduled-shared-publication, direct-sender-publication")
*Proposed argument.* Link the {bpref "iets-derivation-correspondence"}[report] to the origin derivation and declared outputs. Apply attributed publication. Check every declared reference during {bpref "retained-job-transfer"}[transfer], bind the {bpref "named-receipt-handoff"}[receipt] to the route and prove every selected name was queried. Apply {bpref "published-output-reads"}[complete reads] with one interpretation and a common receiver observation. Interval guarantees require protection throughout handoff.

For separate {bpref "native-shared-publication"}[native captures] or {bpref "scheduled-shared-publication"}[scheduled named captures], trace each selected root through protected steps to that observation. Establish acceptance there of the union of the captured closures. The {bpref "direct-sender-publication"}[direct sender] establishes one output at its receiving query under the original export and confirmation premises. A family of such replies still needs a common observation.
:::

:::theorem "named-delivery-deployment-refinement" (parent := "end-to-end") (uses := "attributed-job-publication, named-delivery-issuance, named-delivery-command, named-delivery-push, named-delivery-reconciliation-report, named-delivery-retention, named-delivery-echo, named-receipt-transfer, publication-retention-contract, named-receiver-observe, retention-lock-calls, named-receiver-verified-transfer, issued-delivery-reads, named-delivery-source-handoff, named-journal-source-handoff, named-delivery-unary-observation, scheduled-publication-observation, named-publication-index-read, scheduled-retained-observation, managed-retired-observation, direct-sender-publication, scheduled-shared-publication") (tags := "open-obligation")
*Open obligation.* Trace every confirmation, including recovery after reply loss, to the authorized assignment and intended receiver.

* *Issuance.* Link the pinned run and accepted job revision to registration and worker histories. Authenticate the original report and separately pinned source reference. Protect the record binding them to the selection and winning grant. A forked restore can reuse identifiers. Distinct assignments can yield identical bytes. The order omits the citation. For the {bpref "direct-sender-publication"}[direct sender], preserve the original binding and match the order read at delivery to that export even after repair.
* *Confirmation.* Connect the {bpref "issued-delivery-reads"}[local callback result] and the {bpref "named-delivery-unary-observation"}[pinned unary observation] to the deployed channel. Provision one immutable order at both ends. Authenticate the receiver channel and establish a fresh check of the active root and entire closure. A fresh challenge can accompany an old report.
* *Recovery.* Preserve both histories including releases. Account for omitted orders and show that each {bpref "named-delivery-reconciliation-report"}[skipped record] preserves an authentic earlier confirmation. The {bpref "named-delivery-push"}[cache publisher guard] ends when the callback finishes. Preserve the same issuance across an uncertain upload and authenticate a later receiving confirmation. The {bpref "managed-publication-journal"}[managed receiver recovery] reopens a reserved order and installs from its configured cache after sender loss. Protect the source through confirmation and justify authority for any {bpref "named-delivery-source-handoff"}[guarded release]. The {bpref "named-journal-source-handoff"}[journal handoff] rechecks the first reference through a local receiver and keeps a shared guard during source retirement. Establish the release mandate across all holders and maintain both authorities through retry. Later use requires receiver protection or fresh observation.
* *Selected outputs.* For the {bpref "scheduled-shared-publication"}[scheduled family], identify one physical store behind the per-source destination labels. Show that every verified capture reaches the same observation under continuous protection. Check one allowed realization for the full selection.
* *Historical reads after worker replacement.* In `NamedQueueGateway.py`, after the worker stops and its output is deleted, a historical GET with the {bpref "scheduled-retained-observation"}[retained worker observation] and original claimant route recovers the same build row and makes a fresh receiver call. The peer checks the pinned order and reference but supplies synthetic retention evidence. Losing the receiver removes the publication while preserving the worker result. For the {bpref "managed-retired-observation"}[managed fallback], show that the scoped winner, retired launch, execution boundary and quiescence record belong to one protected history. Authenticate the replacement worker’s result for that dispatch. Show that the {bpref "named-publication-index-read"}[protected association] and a fresh check of the same receiver reference justify the {bpref "scheduled-publication-observation"}[historical display] for that occurrence. Equal bytes or an active root alone cannot identify its winner.
:::

## Configured web jobset

:::group "running-jobset"
Configured jobset execution
:::

:::theorem "web-jobset-publication" (parent := "running-jobset") (uses := "job-output-to-store, early-job-admission, report-materialization-runtime, remote-discovery-refinement, evaluation-start-transport-refinement, jobset-gateway-transport-refinement, assignment-grant-recovery, request-policy-refinement, publication-acknowledgment-refinement, captured-display-reads, protected-native-result-attribution, native-advertised-artifact") (tags := "open-obligation")
*Open obligation.* Link the configured jobset’s durable trigger to observed publication. An eligible positive must be able to reach realization during evaluation. Gateway replacement must recover outstanding work from retained authority and resume the same attributed attempt when the evaluator is available. After covered failures the web view must cite the exact decision and publication evidence.
:::

:::proof "web-jobset-publication" (uses := "native-opened-publication, native-http-historical-publication, native-http-fixed-history, native-browser-commit, native-caller-commit, native-trigger-retained-read, native-joint-history, native-worker-advertised-commit, gateway-protected-history, remote-jobset-registration-recovery, native-registered-start, gateway-retained-publication, scheduled-trigger-publication, scheduled-publication-enrollment, scheduled-evaluator-selection, scheduled-report-reader, scheduled-journal-route, scheduled-journal-observation, scheduled-worker-result, durable-run-verdict, displayed-publication-reads, reserved-publication-origin, joint-capture-projections, displayed-release-eligibility, guarded-outcome-refinement, open-run-selection-attribution, native-history-inventory, native-advertised-artifact, sql-realization-inventory-reflection")
*Proposed argument.* Recover the original offers and winning journal. Bind trigger, first citation, dispatch, decision and receipt to one request. Verify the citation and decision authority at commit. A first-page seal can cover unread rows.

The {bpref "native-http-historical-publication"}[historical GET handler] connects the durable trigger handler’s response to a checked run in the same project and jobset. The run ID alone cannot identify the epoch. Match each browser request and delivered JSON body to these handlers and preserve the registration’s source and selection through evaluation. A successful historical read can still show pending work or unconfirmed retention. On the {bpref "native-http-fixed-history"}[fixed-profile route], a historical path follows from the displayed selection and an exact grant lookup under the protected history premises. Publication still requires receiving-store evidence.

For a historical native read, {bpref "gateway-protected-history"}[the protected registry page] gives the run reader the receipt from the original trigger. Separately, {bpref "sql-realization-inventory-reflection"}[inventory reflection] supplies the original bindings when the SQL rows project the protected realization history. For the direct dynamic worker, the {bpref "native-trigger-retained-read"}[receiving observation at the selected position] connects a checked trigger to an advertised artifact. Establish the page and inventory premises for the deployment, show that the inventory covers the displayed selection and tie the selected report to the evaluator and worker launches. When direct coordination starts from the registered journal state, the {bpref "native-registered-start"}[Start association] identifies the exact original attempt, profile and operation. An already-open journal can resume without invoking Start again.

For that exact inventory key and read, {bpref "native-worker-advertised-commit"}[the worker and gateway projections] must place the terminal read at or after the guarded commit in one decision history and justify the receipt round trip. For an ordinary POST with an explicit token and `force = false`, the {bpref "native-browser-start"}[installed trigger proof] gives the Start association under the protected-page and direct coordination premises.

For several outputs of one direct native job, the {bpref "native-joint-history"}[joint receiving observation] checks the family at one receiver. Establish that the separate worker decisions together witness one authorized realization of that job.

For the named scheduled route, pair the {bpref "scheduled-trigger-publication"}[ordinary POST continuation and historical GET] for the returned invocation. Establish continuity of the protected registration at the historical page and the scheduler lookup. Each published row then links the original enrollment to the worker result and receiving observation at that index. The gateway’s SQLite publication observer makes a third registry lookup before reading the checkpoint. Show that its parsed registration agrees with the original enrollment, including the scheduler fields, and that the restored delivery receipt belongs to that same occurrence. The observer compares registration JSON with the checkpoint. Identical binding bytes suffice for this comparison, while matching the typed launch alone leaves the grant operation undetermined.

Apply the {bpref "scheduled-publication-enrollment"}[enrollment proof] to a separately observed Start attempt, including replay or a Start-side error. Extend both grant reads to one protected history. Check that the selected grant carries the evaluator inputs and dispatch the installed callbacks faithfully.

The {bpref "scheduled-report-reader"}[scheduled reader] validates a finite registered prefix under the original key bindings. Establish those bindings and coverage separately. Connect the {bpref "registered-report-grant"}[registered report to the granted realization] and authenticate the winning dispatch for the {bpref "scheduled-worker-result"}[worker path]. Use the {bpref "named-receiver-source"}[receiver’s source binding] together with the original protected issuance and a fresh authenticated observation at the pinned receiver.

On the direct reserved SQLite route, the {bpref "reserved-trigger-capture"}[protected trace] relates evaluator Start and the historical GET to the same registration. If the GET displays an output path, one joint capture at the opened destination supplies all displayed paths. Check the {bpref "durable-run-verdict"}[displayed selection] and the {bpref "reserved-publication-origin"}[source reports]. The {bpref "joint-capture-projections"}[projection theorem] yields the per-job deliveries for {bpref "displayed-release-eligibility"}[release eligibility] under the origin and coverage premises, including one admitted interpretation per job. Preserve uncertainty after reply loss until the authority answers. With revocation, establish the {bpref "guarded-outcome-refinement"}[order of replacement and resolution].
:::

## Replication and continued service

:::theorem "replicated-web-jobset-publication" (parent := "running-jobset") (uses := "web-jobset-publication, recoverable-dispatch-refinement, worker-execution-refinement, database-failover-refinement, evidenced-session-handoff") (tags := "open-obligation")
*Open obligation.* Preserve observations across gateway contention, worker replacement and authority changes. Check shared capacity at grant, keep uncertain attempts charged and recover the committed prefix before the successor serves authoritative reads. Mutable names require a {bpref "mutable-publication-refinement"}[destination guard].
:::

:::proof "replicated-web-jobset-publication" (uses := "shared-gateway-recovery")
The {bpref "shared-gateway-recovery"}[historical callback law] identifies the dispatch, decision and release used by the shared gateway. An independent history can report the same result for a coincident dispatch. The deployment must recover the original authority and establish quiescence and receiving-store evidence through the handoff.
:::

:::theorem "replicated-jobset-service" (parent := "running-jobset") (uses := "replicated-web-jobset-publication, scheduler-progress, partition-promotion-provider-refinement, replay-unacknowledged-delivery, trace-equivalence-allows-deadlock") (tags := "open-obligation")
*Open obligation.* After control-plane host loss, specify covered failures, surviving authorities, evidence, fair retry and intervals of compatible capacity. Under those premises every outstanding request in a promised class must eventually reach policy resolution and survivors must accept fresh work. Include a producer paused after an eligible report and a lost attempt reply. Promised success requires sufficient conditions for realization and publication.
:::

# Completion plan
%%%
tag := "completion-plan"
htmlSplit := .never
%%%

*Fixed workload.* One jobset, two successive revisions, an early job, a delayed sibling, a shared prerequisite and a path resolved only at realization.

## Acceptance evidence

* *Tested across hosts.* {ref "scheduled-cross-host-checks"}[Both evaluators] feed scheduled builds. For each, change source and profile between runs of one jobset. Gated cases drop the first trigger reply after commit and restart the gateway with its registry intact. Replay must recover the first binding while the second run stays latest.
* *Planner substitution.* The paired HiGHS fixture fixes Iets in both runs and changes only the configured planner. It compares both output closures at two revisions, checks the placement and grant observations, and reads the retained receiver after the source guests stop.
* *Wake policy.* With Iets fixed, the {ref "scheduled-wake-policies"}[paired wake check] compares polling and file hints. Both recover the original historical Perl route after reply loss and a later revision.
* *Producer reboot.* The paired producer-recovery fixture uses both evaluators. It reboots the producer with its flushed disk retained after the first managed evaluation joins and while its grant is charged. Ingress stays on the controller, and the worker checks its first retained output during the outage. Recovered reports complete the first run before the test submits the next revision and checks the receiving closure.
* *Producer journal loss.* Headless {bpref "evaluation-replacement-command"}[replacement] uses another protected journal and spare capacity. The native fixture preserves the old charge and its materialized report while the successor reaches a terminal result. A browser {bpref "scheduled-linked-restart"}[linked restart] creates a separate run. In the ordinary unreserved, finite shard case an authorized {bpref "web-shard-replacement"}[replacement] can preserve the original invocation. The {bpref "web-shard-runtime-refinement"}[broader correspondence] still requires a compatible report history.
* *Managed browser path.* The {ref "managed-publication-checks"}[single-guest fixture] follows a Perl form through two grants and their launch records to retained publication. After a lost worker reply, a reopened frontend shows the exact run’s retained path even after source deletion. The evidence for identical outputs across separate runs comes from a separate fixture.
* *Persistence substitution.* The {ref "check-native-publication-providers"}[paired planned publication check] compares the exact selected output, grant, receipt and receiving closure across SQLite and fixed PostgreSQL. It checks lost worker reply recovery and browser trigger replay with each history intact. The proof connecting the deployed observations to the {bpref "web-jobset-publication"}[whole workflow] and the {bpref "replicated-jobset-service"}[continued service] check remain open.
* *{ref "scheduled-niks3-checks"}[niks3 fixture].* Start with one order per provider. Reject a different segmented name with identical dotted spelling. Recover the order after export fails and both inputs disappear. Retry a successful upload reported as failed. Recheck retention after collection. The first receiver must refuse another controller’s order for the same output. Separately, interrupt the sender’s confirmation write with niks3 offline. Require a {bpref "named-delivery-reconciliation-report"}[timer retry] to recover the original reference from the receiver.

## Required workflow observations

* Trace both grants and launches from the browser trigger to the UI’s publication evidence. Match that evidence to the direct builds already checked for the same selection and revision. Preserve the attribution across recovery when distinct requests produce identical bytes. {bpref "web-jobset-publication"}[Web correspondence] and {bpref "named-delivery-deployment-refinement"}[named delivery correspondence] track these obligations.
* The {ref "scheduled-niks3-checks"}[paired delivery test] confirms one listed order while a second stays pending, then recovers the original order after the inventory expands. Establish complete discovery of pending orders and recover provisional roots left by interrupted {bpref "named-output-handover"}[handover]. The {ref "stock-delivery-checks"}[guest transfer check] exercises inter-host and receiver-side interruptions. Verify source collection authority across placement and authority changes.
* The {ref "check-notification-handoff"}[ordinary gateway] and {ref "check-native-publication-handoff"}[managed Perl] comparisons recover outstanding receipts and admit fresh work through their original ingress after controlled writer replacement. Automatic fencing and promotion remain open. The {bpref "replicated-jobset-service"}[service obligation] records the required authorities, capacity and retry assumptions.

## Integration checks

:::table +header
* * Condition at both revisions
  * Required observation
* * Cold stores
  * Grant evaluation before {bpref "evaluator-input-staging"}[staging]. Take the origin offline, stage from a verified replica and stop it. A builder lacking derivation and output imports the cited derivation through a separate cache with output substitution disabled.
* * Spare capacity
  * Delay the sibling until the worker protects the closure. The shared prerequisite is absent before first dispatch and available for the second.
* * One shared slot
  * Observe waiting. Unblock the sibling. Evaluation settles before build start and both requests finish.
* * {ref "scheduled-paired-live"}[Ungated]
  * Record first eligibility. Order and overlap can vary. Measure physical starts separately from driver observations. The wrapper marker precedes Nix.
:::

## Compare evaluators on the same inputs

* *Equivalence.* Pin source, arguments, context and store dependencies for {ref "evaluator-comparison-check"}[small] and {ref "full-release-streams"}[whole-release] comparisons. Compare segmented names, diagnostics, derivations, systems and named outputs including unresolved paths. Record warnings and incomplete traversal even on selected-job agreement.
* *Cost.* Run both provider orders. Vary cache warmth and worker budget independently. Record first usable report, physical build start, evaluation end, CPU, peak memory and transfer volume. Preserve missing measurements.
* *Composition.* Compare whole runs, static shards, delegation and subtree replacement. Omit a producer and inject incompatible answers.

## Schedule and execute both kinds of work

* *Discovery.* One report per page, selected job on page two, fresh `--once` process per visit. Lose the committed registration reply. Recover the {bpref "named-report-visit"}[same key and first citation] even after evaluator capacity is released.
* *Admission.* Give both planners {bpref "placement-snapshot-interface"}[identical offers]. Change eligibility after planning. Race two controllers for the last unit. Check eligibility and capacity at grant. Lose the reply and recover without relaunch. The {bpref "paged-grant-recovery-window"}[recovery bound] assumes protected history, service contacts and an actual capacity budget. Under continued arrivals, distinguish {bpref "bounded-registration-pages"}[deferred registrations] from {bpref "held-grant-progress"}[already charged grants]. Dispatch and release have separate conditions.
* *Placement.* Hold offers and limits fixed. Compare forecasts on and off, reverse load and check fallback after meter replacement between readings. Compare {ref "worker-locality-deployment"}[shared input estimates] with traffic. Change stores between probe and dispatch. For each planner measure planning, validation, wait and execution separately as offers, selections and resources grow.
* *Planner replacement.* Change the {ref "remote-placement-deployment"}[address behind one service name] after a grant commits. Verify that fresh placement uses the replacement and that replay recovers the original assignment and charge. Exercise both through the deployed scheduler and ledger. The {bpref "grpc-placement-session-refinement"}[invocation correspondence] covers the selected transport independently.

## Make the local workflow repeatable

* *Tested.* Fresh accounts on {ref "alpine-scheduled-replay"}[separately booted Alpine and NixOS guests] ran the {ref "local-scheduled-comparison"}[scheduled greeting] with preloaded Nix stores. Replay kept the accepted provider across restart. A new trigger used the replacement and returned the same derivation and output paths.
* Expose diagnostics, pending reasons and publication evidence per run through the Perl UI’s commands. Extend the {ref "check-shared-subscribers"}[typed withdrawal and recovery fixture] to the gateway. Track {bpref "notification-subscriber-recovery"}[subscriber effects] separately from inbox acknowledgements.
* Release availability requires {bpref "release-policy-correspondence"}[complete inventory and a joint destination observation].

## Survive loss of a host

* *Tested.* {ref "kubernetes-failure-checks"}[Kubernetes] loses the answering gateway and writer host with trigger reply unread. The survivor must recover and admit another trigger. Another jobset uses independent capacity. Builder loss leaves an unresolved charge after reboot.
* *Tested.* The fixed-writer status and evidence fixtures preserve charged work across gateway replacement. The evidence fixture also replaces the worker and verifies publication in a separate store.
* *Tested.* Following a {bpref "postgres-route-provider-refinement"}[routed writer loss], a second jobset on the surviving worker gets a committed quota refusal, then uses the shared slot after the first whole action joins.
* *Open.* Recover or fence a missing producer, account for delegated work and reuse the released capacity. The builder-loss fixture checks fresh ingress and evaluation while the old unresolved grant still charges the sole build slot. Test journal disk loss separately from reboot with retained data.

## Parallel work and remaining evidence

The scheduled comparison permits fixed eligible workers. Fleet discovery, alternative transfers and physical measurement remain independent goals. {bpref "queue-recording-forecast"}[Forecasts] require comparable histories and trusted worker attribution. {bpref "usage-provider-partitions"}[Meters] must cover every physical increment once across retries and restarts. Measured zero CPU cannot fill a missing interval.

## Establish the evidence for each claim

* Specify the observable result, coordinating authority and permitted variation. Relate {ref "protocols"}[sessions] to local and remote calls across retries, disconnects and restarts.
* Pair each successful execution with a missing-premise counterexample. Check progress separately under explicit service assumptions.
* `WorkerCompletionEcho.lean` checks that owned worker-control calls accept a valid reply split across more than 200 reads, preserve refusals, and respect the byte budget and deadline. {bpref "controller-worker-trace-refinement"}[Full refinement] still needs attribution across retries.

## Review and release

Apply {ref "parallel-review"}[independent review] to each change and the assembled workflow. On one revision run {ref "verification"}[packaged checks], {ref "check-jobset-commands"}[scheduled competition and repair] and {ref "check-comparison-commands"}[evaluator and cross-host comparisons]. Continued service requires {ref "check-loss-commands"}[writer, evaluator and builder loss and both concurrent gateway cases]. Record failures, recovery times and untested premises. Check declaration links, diagrams and open prerequisites in the rebuilt manual.

# Completion checklist
%%%
tag := "completion-checklist"
htmlSplit := .never
%%%

Check an acceptance task when its full scope has evidence for one revision. Record the result in {ref "verification"}[Verification]. Use the {ref "completion-plan"}[fixed workflow] for backend comparisons.

## Workflow and backend changes

* ☑ Follow the same trigger through both grants, launches, result and retained closure to the exact browser response. Compare the result with a direct build at each revision. Repeat across a lost reply and gateway and worker replacement. Use different requests producing identical bytes to test attribution.
  * The {ref "scheduled-niks3-checks"}[paired Niks3 VM] passed at `05e36f51`. The two Perl rows matched their direct outputs and receiving closures after process replacement over retained state. A genuine crossed confirmation for identical output removed only the receiving claim. Restoring the correct receipt restored that claim without extra launches.
* ☑ Repeat two-revision publication with cold stores. Stage inputs from a verified replica after losing the origin. Fetch the cited derivation on a worker that lacks both derivation and output, with output substitution disabled. Check that the delayed sibling can reuse the shared prerequisite.
  * The {ref "scheduled-niks3-checks"}[cold-store Niks3 VM] passed at `05e36f51` for both revisions with both evaluators. The receiver retained the selected closures after shutdown and collection. Nix reported one local shared-prerequisite build for the first selected job in each pair and none for the second.
* ☑ Compare both evaluators on the complete Nixpkgs streams with identical effective inputs. Compare segmented names, diagnostics, systems, derivations, and output maps. Run both orders with controlled cache warmth and worker budgets, recording first usable report, physical build start, evaluation end, CPU, memory, transfer, and missing readings.
  * All eight {ref "release-cache-matrix"}[residency-controlled VM checks] passed at `93062f1f`. The 32 full streams matched job identity and diagnostic status within each revision. The archived results preserve timing intervals, evaluator CPU and peak memory, diagnostic differences, and verified NAR transfer bytes. Wire bytes remain unmeasured.
* ☑ Compare whole evaluation, static shards, delegation, and subtree replacement. Exercise an omitted producer, incompatible answers, reboot with disk retained, and journal loss. Connect the configured replay result to the checked typed checkpoint.
  * The {ref "check-shard-recovery"}[VM and direct checks] passed at `a9a0fdaf`. They compare the same workload and verify the original and replacement receipts in the ordered SQLite checkpoint. The VM recovers a sealed page after reboot and leaves the frontier open after losing the journal. The separate direct check refuses an omitted producer. {bpref "durable-shard-delegation"}[Deployment correspondence] still needs protected storage and authenticated inputs.
* ☑ Repeat SQLite/PostgreSQL persistence and notification comparisons across authority loss. Recover exact receipts, verify both existing and fresh work through original ingress, and keep subscriber effects distinct from inbox acknowledgement.
  * The {ref "check-notification-handoff"}[three matched ordinary gateway runs] passed at `c8606809`. Each recovered the exact registration, decision, intent and receipts after controlled writer replacement, served the historical result, and finished fresh work through the original HTTP address. The recipient’s separate record changed while its inbox entries remained unacknowledged.
* ☑ Share one build across two subscribers. Withdraw one subscriber's reason while the other still needs the work. Check that the remaining reason preserves the build and that independent acknowledgements survive replacement.
  * The {ref "check-shared-subscribers"}[typed SQLite fixture] passed at `5b699906` with withdrawal before issuance and during a live build. Each run used one Nix build. In the live case the remaining subscriber kept its hold until settlement and the launching process stayed live. Fresh controllers recovered the exact subscriber receipts before replay.
* ☑ Compare delivery and store adapters without requiring a Nix client plugin or SSH store transport. Exercise lost replies, interrupted uploads and root handoffs, omitted pending orders, source collection, and retained receiving closures. Include a cache-backed path and a replaceable direct transfer path.
  * At `fd4f936f`, the {ref "scheduled-direct-checks"}[cross-host comparison] retained and verified the same four closures through both routes. The {ref "check-delivery-routes"}[paired receiver check] interrupted archive streams and the root handoff, recovered omitted orders and verified the closures after source collection. The {ref "check-delivery-channel"}[channel check] recovered a lost confirmation and verified each peer profile.
* ☑ Follow an approved headless gRPC build through submission, observation, remote managed execution and selected artifact publication. Use a cold remote executor and a caller without the Nix store plugin.
  * The {ref "scheduled-niks3-checks"}[Niks3 VM] passed at `9ad10f01`. The operator issued the order using the retired grant. The receiver recovered the original confirmation after replacement and verified the retained closure after shutdown and collection. A wrong destination and a receipt from an independent request for the same output were refused.

## Placement, worker operation, and portability

* ☑ Run both reference and HiGHS planners on the same offers for evaluation and realization. Measure planning, validation, wait, and execution as inputs grow. Exercise multi-request batches, ties, missing telemetry, stale advice, and contention for the final available unit.
  * The {ref "check-measurement"}[scheduler VM] passed six trials across three matched workload sizes at `2434940d`. Both planners settled every request in batches of two, four and eight. The fixture reports planning, validation and bounded process timings separately. The same VM derivation and the paired native advice and contention checks passed at `cc1b13f9`.
* ☑ Show that persistent reconciliation finds late reports and already-held grants under continued arrivals, a lost registration reply, and fresh scheduler processes. With spare capacity, dispatch before evaluation closes. With one shared slot, show that realization waits for evaluation to settle. In an ungated run, measure physical starts separately from dispatch markers. Prove the conditions under which a visited request progresses.
  * All seven checks passed at `cf2e4cad`. The {ref "check-report-backlog"}[native reconciliation check] recovered a lost registration, revisited held grants during fresh arrivals, and registered reports 99 and 483. Both {ref "scheduled-web-checks"}[gated capacity cases] and the {ref "full-release-streams"}[ungated physical measurements] passed. The {bpref "maximal-held-service"}[held-service proof] states the conditions under which a serviced request progresses.
* ☑ Compare placement with and without forecasts, including counter resets, changed meter identity, and missing samples. Compare estimated locality with actual transfer bytes after store changes, shared inputs, and retries.
  * At `0f5f3840`, the packaged `lean-laws` check passed all 26 {ref "check-load"}[forecast cases] and eight {ref "worker-locality-checks"}[HTTP locality cases]. Both planners preserved baseline placement for reset, replaced or missing inputs. Retrying a retained copy transferred zero archive body bytes. Evicting the derivation added 396 compressed bytes on retry. Production {bpref "resumed-cpu-endpoints"}[collector handoff] still requires continuity evidence and a durable cursor.
* ☐ Validate Linux freeze and thaw with real workload and telemetry, holding capacity until the whole attempt is quiescent. Validate comparable scheduler inputs and missing-data behavior on real Darwin hardware, including delegated work and departed processes where the adapter claims coverage.
  * The {ref "check-cpu-arbitration"}[Linux guest] passed at `b053eea2`. Arbiter loss and a separate stall both thawed the original build. Worker and arbiter replacement preserved the spent registration and the original charge until the pinned child exited. At `ed3f1618b`, the replacement worker also refused fresh Start for the active execution, and the collector withheld readings for invalid or unavailable observations. The real Darwin comparison remains open.
* ☑ Verify the local launcher with separately built services on the supported platform profiles. Publish a reproducible Darwin result or state exactly which capabilities need a remote provider.
  * At `dd8b4871`, all nine {ref "check-launcher-profiles"}[profile and platform combinations] evaluated. The x86-64 Linux VM passed all eight launcher cases. Native Arm Linux exercised the bundled and split services and the identical direct derivation verified at `4f61a784`. Darwin needs a Linux provider for managed supervision, cgroup measurements, freezer control and phase collection.
* ☑ Keep reusable mechanisms from Tribuchet independently buildable and replaceable. Compare transfer, execution, and reporting components through their interfaces, including acceptance and replay after interruption.
  * All three {ref "distribution-study"}[matched component checks] passed at `ec4e0317`. The transfer check recovered the same Nix archive after interruption. The execution check recovered one child result on each side and exposed the loss of upstream live adoption state. The report check recovered exact evidence after a lost reply and a fresh adoption. Durable hub reporting and full agent lifecycle remain open.

## Failure domains and deployment profiles

Every high-availability profile must survive the loss of either coordinator host. Demonstrate durable progress from both coordinators before the fault. The original survivor must drive the exact held work to settlement and admit fresh work through the original ingress while the failed host stays off. It must do so without its peer’s files, a coordinator restart, manual leader selection or route edits.

Trigger registration, admission, grants, launch and settlement records, acknowledged evaluation reports and required recovery receipts must survive coordinator or evaluator replacement. For high-availability acceptance, disable Hydra’s SQLite providers and provision replacements with empty local Hydra state directories. Exercise database promotion and evaluator loss separately before combining faults. After losing the evaluator host and its disk, replay the durable prefix or authorize a fenced successor from that prefix. Reject stale owners at both authority and effect boundaries.

* ☐ *Bare-metal NixOS HA.* Ship a runnable fleet example and declarative NixOS role modules for redundant ingress, controllers, evaluator and worker hosts, a self-hosted replicated authority, and artifact services. Run the same modules in a multi-guest failure fixture. Use stable browser and RPC addresses. Recover exact committed receipts and admit fresh work after individual role and host losses. Require old-writer exclusion and applied history before promotion. Run with NixOS services alone. {ref "bare-metal-nixos-ha"}[Bare-metal acceptance criteria]
  * {ref "bare-metal-nixos-ha"}[Verified controlled promotion, guarded reboot, and separate settled evaluator and builder host replacements]. The listener-loss run also retained a live, charged build.
  * At `3bd9c0df`, the {ref "check-loss-commands"}[six-guest Patroni drill] recovered the registry at its original address after writer power loss. The promoted standby returned the exact receipt and accepted fresh work. The former writer rejoined read-only. Other authorities and partition fencing remain open.
  * At `5e9500f9f`, the {ref "check-loss-commands"}[Patroni jobset test] recovered the original receipt through the same browser address and verified a fresh build before the former writer returned.
  * At `5278991fb`, the {ref "check-loss-commands"}[application host replacement test] moved the retained receiver disk and browser address to a cold spare after the original host powered off. The spare replayed the original receipt before reconciliation and verified a fresh build. Automatic takeover and recovery after disk loss remain open.
  * At `acff0ce4`, the {ref "check-loss-commands"}[coordination contact-loss drill] observed the old registry writer refuse writes while its original lease remained recorded. The successor served the exact receipt after applying the protected history. The former writer rejoined read-only. The test kept the old host responsive and a working etcd majority.
  * After {ref "check-routed-journal-loss"}[evaluator journal loss] at `5a2977f3`, ingress replayed both receipts and registered another trigger. The replacement evaluator could neither verify the original journal nor free its held slot. Recovery after in-flight host loss and automatic partition fencing remain open.
* ☐ Complete the Helm/Kubernetes topology using real distributed evaluation and builds, replicated authorities, gateway replicas, and warm workers. Verify enrollment, scaler reconciliation after worker or coordinator loss, safe removal of busy workers, and fresh work after failover. Retain the Envoy and HAProxy ingress recovery checks.
  * The {ref "warm-jobset-checks"}[combined VM] passed at `b1c46942`. The PostgreSQL executor directory recovered across writer host loss while two builds completed and the replacement scaler drained the idle worker. A fresh job completed afterward. At `75dc23a5`, the queue host restarted on its retained disk. Both SQLite databases and the original receipts survived while A’s build continued. A fresh build completed after restart.
  * At `6394042a`, the {ref "warm-jobset-checks"}[cross-host recovery VM] powered off the old queue host, waited for it to exit and moved its retained disk and worker authority address to a cold host. The replacement recovered the original receipt. A’s build continued and both evaluator journals were unchanged. The scaler drained the standby after settlement and fresh work completed. Replicated queue storage, automatic takeover and recovery after disk loss remain open.
  * The {ref "kubernetes-failure-checks"}[cold frontend replay] passed at `0b8d2744` with direct PostgreSQL reservations. After writer loss and frontend replacement, the original ingress recovered the same run and claimed builder, then admitted fresh work.
  * At `a8ba10310`, the {ref "check-helm-worker-withdrawal"}[orderly withdrawal test] kept a direct worker charged during drain. After settlement, stale registrations failed and the replacement scaler removed the idle Pod. The other worker completed the deferred build.
  * At `5b17fd65` a {ref "check-helm-managed-host"}[managed host worker] completed a stock Nix build through one Helm Service. A new supervisor invocation at the same host and address replayed the exact completion after drain and registration.
  * At `fde1dca76`, the {ref "check-helm-managed-host"}[replacement Helm gateway] recovered publication on another node behind the same Service without mounting sender files. The sender host stayed live. This test used one PostgreSQL writer.
  * At `20b73be44`, the {ref "check-helm-managed-staging-promotion"}[writer failed during input staging]. Both grants stayed charged across promotion. The missing advertisement still prevented launch. After the driver restored the advertisement, the worker completed the original assignment once. The receiving closure survived garbage collection.
  * At `807924190`, the {ref "check-helm-managed-gateways"}[two managed gateways] confirmed the same retained publication. After the driver scaled down the gateway that acknowledged the trigger, the survivor replayed the receipt through the same Service and accepted a fresh cold build. The CloudNativePG writer stayed available.
  * The {ref "check-helm-managed-gateways-writer-loss"}[combined six-guest test] adds writer host loss before launch, gateway Pod replacement and an interruption of the host actuator during a charged build. The {ref "check-helm-managed-coordinators"}[concurrent coordinator test] adds committed progress from two Pods and deletes the grant writer’s Pod during a live build. The {ref "check-helm-managed-coordinators-node-loss"}[node-loss variant] powers off the granting coordinator’s VM. Both coordinator variants use PostgreSQL for the evaluator journal. The generated drivers passed static checks. Guest runs remain pending.
  * The [all-cold K3s test](https://github.com/ConnorBaker/hydra/pull/1) entered this branch at `e1cd0ef44`. That revision resolved to the exact tested derivation from `f672ee51d`. Two SQLite reservations woke two Pods from zero and both builds settled. Both Deployments returned to zero with their Deployment and Service UIDs intact.
  * At `12c829ee1`, the `kubernetes-warm-postgres-scaler` guest passed in 221.22 seconds. The same scaler resumed after three failed reads across explicit writer fencing and promotion. It kept the original unlaunched charge, Pod and directory revision. The successor rejected the old scaler’s gate close and contracted only after unused retirement and release. A replacement Pod kept the Service address and advanced the directory once after route refresh. The fixture used a route responder. See the {bpref "postgres-warm-scaler-command"}[managed PostgreSQL scaler] for the elected Helm variant.
  * *Shared recovery.* Test {bpref "warm-pool-correspondence"}[wake, charged handoff and drain] against PostgreSQL. Keep SQLite for local adapter comparisons. In the managed PostgreSQL profile, bind admission, scaling, directory and launch claims to one protected writer. Check current admission atomically with directory replacement. Fence the old scaler at provider commit. Delay its zero request across takeover and a fresh hold with the {bpref "warm-pool-zero-fence"}[Deployment version] unchanged. Preserve the serving worker and charge. At `12c829ee1`, the `kubernetes-managed-warm-scaler` guest passed. After the first of two Deployment owner updates, Kubernetes rejected the delayed zero while the second update was still pending. Both acknowledgments readmitted the same Pod and preserved its unlaunched charge. Cleanup finished in 88.65 seconds. The fixture used an explicit scaler successor and pause-image Pods. The Helm scaler replacement passed at `41b3f3ae4`. Exercise a host that never joins and a host reclaimed during charged work. Replay the capacity request, reject {bpref "superseded-host-capacity"}[stale membership] and retain charges until verified retirement.
  * At `5b06cbece`, the {bpref "managed-warm-pod-worker"}[stock PostgreSQL worker Pod] passed cold start, exact build settlement, stale UID refusal and completion replay after Pod replacement. The {ref "check-postgres-cold-jobset-election"}[elected scaler] and {ref "check-postgres-cold-jobset-promotion"}[synchronous writer promotion] variants require the live Pod to survive and fresh work to complete. The companion guests passed the parked PostgreSQL replay and the controlled writer promotion. Exact runs on this branch remain pending. Keep charged recovery after loss before join open.
  * At `97c94a75d`, the {ref "check-postgres-cold-jobset"}[cold scheduled jobset] passed. HiGHS selected one protected realization in an open Iets evaluation. The stock Pod settled it before the evaluation sealed. The gateway replayed the trigger and result at the original address after restart and worker scale-to-zero.
  * *Placement and execution.* Give HiGHS one snapshot of {ref "executor-directory-interface"}[routes] and independently verified capabilities across evaluators and Pod workers. Recheck capacity and assignment at their authorities. Withdraw a route or change an advertised replica after planning. Require a cold Pod to {bpref "worker-locality-correspondence"}[verify remote inputs] before launch. Keep existing work charged through replacement until retirement.
  * *Publication.* Give the {bpref "named-delivery-deployment-refinement"}[delivery provider] the verified result and destination directly. Record realization and receiver confirmation separately. Recover the same closure receipt after restart without rebuilding.
  * *Scoped ingress.* Start a replacement gateway while one jobset authority is unavailable. Keep healthy scopes ready to accept and replay commands through the same ingress. Report unavailability for the affected jobset and aggregate reads that require it. Recover its original receipts when the authority returns, without restarting the gateway.
  * *Evaluator continuity.* The {ref "managed-iets-postgres-check"}[packaged listener-replacement test] replayed an open PostgreSQL report while its original capture continued. The {ref "managed-iets-postgres-loss-check"}[two-guest test] recovered the exact open report and signed derivation closure after losing the evaluator VM. Its PostgreSQL journal and cache stayed available. Test successor authorization after loss and replay after a report commit with no reply. Preserve the trigger, citation and child registration. Separately, reconnect a partitioned predecessor to exercise the {bpref "evaluation-replacement-reports"}[replacement policy]. The {bpref "sqlite-report-admission"}[SQLite admission] and {bpref "postgres-first-report-admission"}[PostgreSQL admission] reject new reports and seals from a superseded producer at the checkpoint. SQLite can finish an accepted page from its ledger without contacting the producer. The explicit {bpref "managed-warm-selection-recovery"}[PostgreSQL repair] can recover one accepted selection with its original grant and ledgers while the evaluator and journal are unavailable. The explicit {bpref "managed-warm-successor-visit"}[successor visit] starts a separately protected evaluator and compares its first reports with the retained prefix. The PostgreSQL fixture retains both charges through comparison. Verify automatic routing, one successor child registration, one realization, one publication and exact settlement.
* ☑ {ref "aws-reconciliation-options"}[Compared SQS, Lambda and Step Functions] for wake-ups and supervision. The example retains polling.
* ☐ Validate a representative managed-cloud deployment with stable ingress, managed persistence, and replaceable reconciliation or wake-ups. Exercise the same fault and recovery contract. The {ref "managed-cloud-profile"}[local recovery check] covers stable ingress and a supervised writer handoff.
  * *Hosted evidence deferred.* Run the proposed {ref "eks-worker-design"}[EKS deployment] across zones with two gateways, two concurrently active coordinators, a protected Multi-AZ ledger and multiple evaluator and worker hosts. Lose a coordinator during a charged build. Acquire fenced authority without its files or route edits. Delayed launch and settlement may replay receipts only. Finish once and accept fresh work through the same ingress. Repeat the scaling and evaluator faults above across zones. Exercise node provisioning and Spot interruption.
  * The [EKS fleet recipe](https://github.com/ConnorBaker/hydra-examples/blob/62844e9/aws/eks-fleet/README.md) keeps its queue in one coordinator StatefulSet and binds each admitted invocation to an evaluator’s SQLite journal. Replace both authorities with shared durable implementations. Use independently replaceable coordinators behind one ingress. Verify that a replacement starts with empty local state, recovers the exact invocation and accepts fresh work while the failed host remains down. Repeat during workload-driven scaling and worker withdrawal.
  * The {bpref "managed-group-selection-read"}[grouped replacement check] starts a new coordinator and evaluator listener with fresh working directories. They reopen one unsealed report at the same PostgreSQL journal authority and epoch, preserve its original producer binding and enroll one child with the ordered worker alternatives. The producer does not relaunch and its charge remains held. Deployment must still cover evaluator host loss with successor authorization and shared writer failover.
  * Replace the output parser and signing wrapper described in the [EKS proposal](https://github.com/ConnorBaker/hydra/blob/26e081cb8f60f07a0e6d06c7d65c90a7782b3ae9/docs/manual/HydraDocs/Roadmap.lean#L201) with the delivery provider. The {bpref "managed-publication-journal"}[Garage component test] installed the original order after publisher failure and sender file loss. It uses a SQLite evaluator journal. The separate [private-cache K3s run](https://github.com/ConnorBaker/hydra/blob/6a6de88869c1d9de8921830bea053621bbb82ef4/docs/manual/HydraDocs/Verification/Completion.lean#L326) used PostgreSQL and a local Garage cache with distinct publisher and receiver credentials. The original Pod and its execution volume were gone before installation. The same receiving reference survived garbage collection. Validate hosted credentials, bucket policy, TLS and access across zones separately.
* ☐ Run the failure matrix for each supported HA profile. Lose ingress, controller, writer or route authority, evaluator, worker, and source store independently before combining failures. Distinguish unreachable from fenced, and reboot with intact disk from loss of durable state. Record which promises survive each fault and how long recovery takes.

## Packaging, interface review, and release

* ☑ Integrated the reviewed placement and typed checkpoint proofs and recorded the expanded VM and notification results. The combined packaged import and Lean-law checks passed at `3979fcb6`.
* ☑ Audit changed package edges and representative standalone closures. Check unique Lean module roots, direct Lake requirements, source filtering, dynamic library linkage, and platform-specific adapters. Build interface clients without pulling in a service or provider.
  * At `c0e8a9a0`, the {ref "verification-focused"}[packaging audit] checked 66 isolation variants, six x86-64 Linux runtime closures and an independent interface client. Both Arm configurations passed Nix evaluation.
* ☑ Recheck session and choreography coverage against the actual entry points, including exact route, request, reply, retries, and state changes. Review generated diagrams and Lean-backed formulas against the installed types. Keep wire limits and codecs at transport boundaries.
  * The {ref "check-protocol-coverage"}[entry-point audit] records the exchanges exercised at `fae03686`, the rendered checks and the remaining correspondence obligations.
* ☐ Finish web parity through the jobset interface. Expose diagnostics, pending reasons, and publication evidence per run. Cover project and jobset editing, history and comparison, live steps and attempt-specific logs, queue order and machine liveness and load, dependencies and aggregate views, build controls, products, channels, cache access, and administration. {bpref "jobset-web-gateway"}[Gateway feature inventory]
* ☑ On one revision run the required Nix package, Lean conformance, local, and multi-host acceptance checks. Have an independent reviewer exercise a missing premise for each new guarantee and review boundaries, names, and layout.
  * At `9999de8b`, all 63 {ref "verification-release"}[release targets] passed. Independent review checked failure controls, package boundaries, names and layout.
* ☑ Built and published `ac4972bb` after checking graph links and open prerequisites, proof attachments, diagrams, formulas and table layout. Verified the commit link on the public site. {ref "verification-commands"}[Publishing evidence]

## Open Blueprint claims

This list comes from the `open-obligation` tags in the rendered Blueprint. Follow each claim for its statement, prerequisites, and proof evidence.

{open_obligations}

# Next refinements
%%%
tag := "roadmap-failures"
htmlSplit := .never
%%%

## Fixed writer with replaceable gateways

* *Tested.* `postgres-native-worker-gateway` retains writer, registry, worker and journal during gateway replacement. Replay recovers trigger and result. Quiescence precedes slot release.
* *Tested.* `postgres-evidenced-worker-gateway` also retains the detached occurrence across worker replacement. It checks the canonical result receipt, the exact released slot, and the receiving closure after garbage collection.
* *{ref "managed-publication-checks"}[Managed Iets].* Preserve SQLite histories on one guest. Interrupt the gateway after the first citation and grant, after worker success and after publication. The third replacement must recover the published path with the worker offline and the source output deleted.
* *Open.* Repeat these interruptions on independent hosts. Distinguish address changes from registry replacement at one address.

## Cooperative authority handoff

* *Required.* {bpref "authority-handoff-history"}[Close the writer] and apply its final protected prefix before publishing the successor route. Missing closure or cutoff leaves handoff pending.
* *Tested.* {ref "routed-realization-deployment"}[Routed PostgreSQL] uses an independent SQLite route ledger. One direct promotion preserves a consumed claim through successor settlement of a live builder.
* *Evidenced handoff.* `postgres-routed-evidenced-worker-gateway` exercises physical promotion and fencing during a charged build. The successor recovers the original occurrence, settles the slot once, and publishes the exact retained result. The test keeps the route authority, worker boundary and receiving store. The general {bpref "replicated-web-jobset-publication"}[publication correspondence] remains open.
* *External route.* Two five-guest tests stop the route primary during a charged build. Before route publication, `postgres-external-route-gateway` recovers the pending reservation and rejects a rival while data replay lags. After route publication, `postgres-external-evidenced-worker-gateway` recovers the exact receipt and checks the receiving closure. Both rely on a known shutdown and a verified replay cutoff. Partition fencing and progress during the route outage remain open.

## Fenced topology across authority loss

An unreachable writer requires {bpref "partition-promotion-cut"}[independent fencing and a recoverable protected prefix]. Mutable names also require a {bpref "destination-publication-authority"}[destination fence].

* *Route authority test.* The standalone PostgreSQL fixture fences the route primary and verifies standby replay through the published route. After promotion, libpq selects the successor through the unchanged service and recovers the exact receipt. Discard the first admission command’s output and verify a fresh client can commit before retry. A later withdrawal still permits a cached transaction. After closure, a delayed release fails and the {bpref "promotion-release-after-install"}[historical retry] preserves the new reservation. The {bpref "route-service-recovery"}[handoff proof] assumes one protected history and closure of the old epoch. Election, exclusive admission and verification of the final prefix belong to the deployment.
* Keep a cached client and remote execution active during promotion. Reject new authorizations under the closed epoch. Account for delayed replies to earlier authorizations.
* Lose each authority, worker, source store and route separately before combining failures. Recover outstanding operations and serve fresh work through stable ingress without manual rerouting.

## Bare-metal NixOS high availability
%%%
tag := "bare-metal-nixos-ha"
%%%

*Open deployment target.* Provide declarative NixOS role modules and a runnable fleet example for physical hosts. Run Hydra, its persistent authorities, ingress and artifact services as self-hosted NixOS services. The deployment requires no Kubernetes, cloud-managed services or designated Hydra head.

* Provide stable addresses for browser and RPC callers through redundant ingress. Run replaceable gateways and reconciliation processes on independent hosts. Preserve one protected history per coordinating scope across automatic writer failover. Start with self-hosted replicated PostgreSQL as a candidate. Any provider must establish the {bpref "database-failover-refinement"}[same history and receipt guarantees].
* Schedule remote evaluation and realization on independent hosts. Preserve authorized assignments, access to inputs and protected journal history across covered failures. Recover committed work and its receipts. Release a charge only after confirming whole-attempt quiescence or retiring an unused launch permission. Verify that publication remains usable at the intended receiving store after the source host is gone.
* Test the same role modules in a multi-guest NixOS VM fixture. Use both revisions of the fixed workload. Lose the active ingress host, a controller, the current writer, an evaluator and a builder in separate runs. Lose a reply after commit and retry at the unchanged address. Require the successor to recover the exact receipt and admit fresh work. Check stale clients at the old writer as well as capacity and the retained closure. Distinguish reboot with retained disk from journal loss. For an unreachable writer, exercise {bpref "partition-promotion-provider-refinement"}[fencing and protected-prefix verification]. Keep the affected scope unavailable for authoritative decisions until both succeed.

The grouped NixOS role example configures the scheduler and reconciler on two independent hosts using the same protected installation receipt. Two evaluator listeners can serve one PostgreSQL journal behind an operator-provided address. Offline NixOS evaluations and a PostgreSQL 17 command rehearsal passed. A deployment run must still verify the systemd credential paths and recovery at the stable addresses. [Grouped NixOS role example](https://github.com/ConnorBaker/hydra/blob/98430f7c8563a94b17bada54e2e70225cf717192/examples/nixos-fleet/grouped/README.md)

The NixOS fixtures exercise separate failure sequences within this deployment.

* `nixos-ha` recovers exact trigger registrations over one floating address after ingress loss and an operator-fenced writer handoff. It rejects promotion before committed WAL is applied, and the retired writer stays unavailable after reboot.
* The {ref "check-scoped-registry-handoff"}[`nixos-ha-scoped-registry` handoff] preserved an acknowledged registration across controlled writer promotion while a separate evaluation stayed charged. The replacement replayed the original trigger and admitted fresh work after the scripted evaluation settled.
* `nixos-ha-browser` recovers a lost redirect and accepts a second successful remote run after the frontend host crashes. The controller, writer and worker stay live.
* `nixos-ha-browser-execution` passed at `568058ec`. The browser replays the original trigger while its evaluator and worker host is offline. Rebooting the retained disk recovers the settled report and output. A fresh trigger starts a new evaluation and reaches the same output after the reboot. The outage starts after settlement.
* `nixos-ha-browser-open-evaluation` passed at `fdb65c03` in 59.64 s including cleanup. After losing the redirect and the answering frontend, the browser retried at the same address while the evaluator and worker host was off. The retry returned the redirect and preserved the exact registration. Rebooting from the retained disk recovered the open journal, its single report and the verified greeting output without relaunching the producer. A fresh invocation completed with the same output using spare capacity. The original evaluation remained open and held its slot.
* `nixos-ha-routed-browser` passed at `e9f5891e`. Its fixed frontend covers a controlled PostgreSQL handoff, retained browser receipt, fresh jobset and stale-writer rejection.
* `nixos-ha-route-authority` passed at `dba8ccab`. The self-hosted route pair checks operator fencing and applied WAL before promotion. The old route host reboots from its original disk and refuses PostgreSQL startup. The stable route recovers the exact publication receipt and serves fresh work. The data pair uses the fixture bootstrap. Automatic promotion during a partition remains open.
* `nixos-ha-routed-frontends` passed at `087d9cba`. The answering frontend dies, a second takes over the same browser address, and the original browser submission recovers after controlled writer promotion. The gateways, evaluator and worker run on the execution host.
* `nixos-ha-routed-headless` passed at `f39b2f4a` with the standalone NixOS reconciler module. The inactive service allows registration before polling begins. Its host then dies with a charged build. After controlled writer promotion, exact replay and fresh registration work over the same address. An operator-directed replacement resumes work without repeating the original launch.
* `nixos-ha-routed-execution` passed with the services from `6df38660` and the replacement harness from `2a61b03f`. After both original jobs settled, the fixture moved the gateway and the combined evaluator and builder to separate replacement hosts. The stable address recovered both original receipts. The test compared nine retained tables and the protected route, then verified a distinct third output from the replacement execution host. It used nine guests and ran seven at once.
* `nixos-ha-routed-builder` and `nixos-ha-routed-evaluator` passed at `5bd69b60`. Each independently powers off one settled role and restores its archive after exclusion, keeps the other role and both promoted databases live, recovers both original receipts through the same browser address, and checks a distinct new output. The builder fixture also restarts the worker listener while the same detached builder remains charged through retry and retires after join. Both fixtures pre-provision the derivations.
* `nixos-ha-routed-builder-reboot` passed at `3cb38241` in 146.46 s including cleanup. With the worker listener stopped, the detached builder finished the third invocation’s build and recorded its join on disk. While the builder host was off and again after reboot, the same browser address returned the original run and the gateway replayed the exact receipt. The grant stayed charged through both checks. Reopening the listener recovered the retained join and released the grant without repeating the build command. A fourth invocation completed with a distinct execution and a previously prepared output.
* The six-guest run of `checks.x86_64-linux.nixos-ha-patroni-worker-reboot` is pending. The fixture powers off the worker after settlement. With the worker offline it verifies the retained closure after garbage collection on the live receiver and replays the original form. It then restarts the worker from the same disk and checks a distinct cold build. At `25de0ba0f`, the generated driver passed Python compilation, Ruff’s `F` checks and Ty.

* The seven-guest `checks.x86_64-linux.nixos-ha-patroni-managed` fixture uses the operator’s NixOS modules, two coordinators and a protected PostgreSQL evaluator journal. It exercises loss of the answering coordinator and the database writer while the evaluator and builder remain available. Driver evaluation and static checks passed. The guest run is pending.
* The `nixos-ha-patroni-managed-coordinator-first` and `nixos-ha-patroni-managed-coordinator-second` variants check both loss directions independently. For the same request, they require a reservation from one already-running coordinator and a grant from its peer. They power off the grantor and require the same surviving process to recover the held work and grant a fresh build through the original address. The database writer stays up. Both drivers passed static checks and await guest execution.
* The `nixos-ha-patroni-managed-gateway-stall` variant suspends the gateway on the ingress owner while its static web server remains available. The managed health probe detected the stalled process over real loopback and recovered after resume. The guest check requires address transfer, replay and fresh work through the surviving gateway. Its run is pending.
* The `nixos-ha-patroni-managed-worker-reboot` variant keeps both coordinators and the writer live. It stops the worker listener during execution, then powers off the host after a local join while its grant is still charged. Driver evaluation and static source checks passed. The guest run remains pending.

The two-host fleet fixture verifies provisioning and restart. The combined deployment still needs {bpref "replicated-jobset-service"}[continued service] across the declared failures, including browser publication and remote worker recovery.

## Backend substitution

The {bpref "finite-backend-substitution"}[finite result] covers a modeled client. The {ref "check-notification-providers"}[notification journal fixture] exercises both sender and inbox substitutions under lost replies and restart. It reconciles without hints and accepts fresh work. Deployed alternatives must keep authoritative reads and receipts fixed when changing hints, and require progress without them.

The native admission controller takes a proposal journal through its interface. A paired adapter fixture checks a lost grant reply, recovery of the original grant, and a changed dispatch descriptor on both backends. The {ref "check-native-publication-providers"}[paired browser fixture] exercises planned admission through receiving-store publication with evidenced completion. Test writer replacement separately and admit a fresh run through the original ingress after recovery.

Keep Lean orchestration independent of platform supervision, telemetry and transport. Repeat {ref "distribution-study"}[provider checks] on real Darwin hardware including missing measurements. Identify capabilities requiring remote providers.

## Safety and progress

Keeping an uncertain attempt charged can remain safe indefinitely. {bpref "replicated-jobset-service"}[Service] requires restored authorities, fair retries and accessible eligible capacity. The {bpref "paged-first-fit-progress"}[selection] and {bpref "bounded-prepared-grant-progress"}[grant retry] bounds require opportunities during visits. Capacity available only {bpref "missed-page-budget"}[between visits] permits starvation. Verify progress of the original request after recovery.

The {ref "check-worker-recovery"}[worker recovery VM] tests {bpref "named-sqlite-unused-settlement"}[settlement after route loss] on one guest. Fresh scheduler processes release unused holds, preserve the successor and recover enough capacity for a new grant. Recovery after host loss and other backends need equivalent evidence. Consumed permissions still require the original execution boundary’s settlement evidence.
