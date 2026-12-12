import Hydra.Agent.NamedAuthority
import Hydra.Completion.Discovery
import Hydra.Completion.Evidence
import Hydra.Completion.ManagedRetention
import Hydra.Completion.Reserved
import Hydra.Completion.ReservedEvidence
import Hydra.Completion.Store
import Hydra.Controller.DecisionRecovery
import Hydra.Controller.GrantProposalJournal
import Hydra.Controller.GrantRecoveryTrace
import Hydra.Controller.JobsetRunRegistry
import Hydra.Controller.Notifications
import Hydra.Controller.Notifications.Inbox
import Hydra.Controller.Notifications.Runtime
import Hydra.Controller.Notifications.Subscribers
import Hydra.Controller.RealizationHandoff
import Hydra.Controller.ReportMaterialization.Ordered
import Hydra.Controller.ReportMaterialization.Recovery
import Hydra.Controller.ReportMaterializationRefinement
import Hydra.Controller.WorkerDispatch
import Hydra.Denotation.BackendSubstitution
import Hydra.Denotation.CompletionContext
import Hydra.Denotation.InvocationHistory
import Hydra.Denotation.InvocationNamespace
import Hydra.Denotation.Persistence
import Hydra.Denotation.ScopedCompletionObservations
import Hydra.Evaluator.Backend
import Hydra.Evaluator.Journal
import Hydra.Scheduler.Snapshot
import Hydra.Store.Capabilities
import Hydra.Usage.PhaseSampler
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Interfaces" =>
%%%
tag := "interfaces"
%%%

Choose the observation your caller needs. A Lean signature tells you which operations to call. The {ref "semantics"}[request semantics] explain what their answers mean. Each adapter must justify those answers under its own failure assumptions.

* *Which work was requested?* Follow an {ref "evaluation-interface"}[evaluation report] to the {ref "realization-registration-interface"}[registry] that assigns a key to selected work. For an external evaluator, see the {ref "external-realization-ingress"}[submission proposal].
* *Who may act?* Check {ref "admission-interface"}[admission and dispatch] for eligibility and {ref "completion-interfaces"}[completion authority] for the current {tech}[assignment] and any terminal decision.
* *Can I use the result?* Identify the {ref "realization-interface"}[named outputs], then check {ref "artifact-store-interface"}[availability at the destination]. A {ref "delivery-interfaces"}[notification] has its own acknowledgement and recovery rules.

Use {ref "protocols"}[Protocols and sessions] for legal exchanges and {ref "implementations"}[Implementations] for concrete adapters. The {ref "backend-conformance"}[conformance obligations] identify what remains to justify when replacing an adapter.

# Evaluation and discovery
%%%
tag := "evaluation-interface"
%%%

An {tech}[evaluation invocation] supplies named reports attributed to its {tech}[input observation]. A caller may use an accepted report while the invocation continues. An earlier discovery can supply evidence when the caller's input and freshness policy accepts it. The cited observation retains its original invocation and provenance, and any coverage certificate remains scoped to the claims it certifies.

Terminal status records how evaluation ended. A missing report establishes absence only within certified coverage. See the {bpref "discovery-observation"}[discovery model], {bpref "evaluation-reuse"}[evidence reuse], {bpref "accepted-report-prefix"}[prefix operations], and {bpref "absence-requires-coverage"}[absence law].

:::group "evaluation-contracts"
Evaluation interface
:::

:::definition "evaluator-report-interface" (parent := "evaluation-contracts") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.Backend")
The callable signature represents one invocation. It interprets typed events as answers for segmented job names and supplies those events to a consumer before returning the invocation's outcome. At this callable boundary, callbacks are serial and end before the invocation returns or raises an I/O error. An adapter can normalize concurrent or reordered transport delivery while preserving invocation attribution.

Coverage evidence is supplied separately. The calling workflow supplies source attribution. A backend correspondence still needs to establish attribution, report interpretation, and the promised delivery behavior.
:::

A workflow may stage inputs or reuse accepted input observations before invoking a backend. Evaluation and admission can run in separate processes or locations and exchange reports through any transport that preserves the required observations.

The {bpref "evaluator-input-staging"}[staging adapter] binds the input root’s resolved path, NAR hash and size in the evaluation profile. The evaluator chooses how to obtain it. Each route must supply the bound artifact, justify its references and preserve its closure through use. A journal binding alone cannot establish that the transfer completed or that the evaluator read the input.

## Registering an invocation

:::definition "scoped-jobset-registration" (parent := "evaluation-contracts") (lean := "Hydra.Controller.JobsetRunRegistry.Registry, Hydra.Controller.JobsetRunRegistry.maxPageSize")
A registration binds one trigger in a declared scope to its exact request, candidate launch binding, and allocated invocation. An exact retry retrieves that original binding. A recovery page observes the first committed receipts strictly after the supplied invocation, in ascending order, up to its limit. New registrations extend that scope's ordered history. Different pages may observe different committed states. An empty page at a positive limit marks the end of the ordered receipts in the snapshot it read. A caller may start a new pass from the beginning to revisit unresolved work.
:::

The binding and receipt order belong to the logical registration scope. Replicas serving that scope must agree on the effect of a retry. Different scopes can allocate independently when their attempts have distinct identities at downstream journals. A deployment supplies persistence, replica coordination, failover, and its promise of availability under specified failures.

:::theorem "journal-invocation-namespace" (parent := "evaluation-contracts") (uses := "scoped-jobset-registration") (lean := "Hydra.Evaluation.InvocationNamespace.key_injective_iff, Hydra.Evaluation.InvocationNamespace.disjointIntervals, Hydra.Evaluation.InvocationNamespace.disjointIntervals_strictMono")
A local invocation is qualified by its allocator. A shared journal can use only the invocation key exactly when the sets assigned to its allocators are pairwise disjoint. Otherwise overlapping allocations can name one journal entry. Separate journals can use the same keys when their logical authority selects separate histories. Bounded disjoint intervals embed local ordinals into a common numeric key space and preserve order within each allocator's inventory.
:::

## Durable evaluation journal
%%%
tag := "evaluation-journal-interface"
%%%

:::definition "durable-evaluation-journal" (parent := "evaluation-contracts") (uses := "input-does-not-identify-membership, absence-requires-coverage") (lean := "Hydra.Evaluator.Journal.Store, Hydra.Evaluator.Journal.Reader")
The journal binds an attempt identity to the effective input observation of one producer run. Repeating the same binding confirms it, and reusing the identity with different inputs conflicts. A new run has a distinct attempt identity even when its inputs agree.

Each committed report has an immutable ordinal within its attempt. A fresh append uses the next ordinal. At an occupied ordinal, an exact retry confirms acceptance and a different report conflicts, including after sealing. Each write compares and applies any change at one committed state. The calling protocol establishes who may write to each attempt.

A caller supplies the next ordinal to read and a positive limit on the report count. The page's attribution, contiguous reports, and terminal observation come from one committed state. A retained report at the requested ordinal is included. An empty page at the end of an unsealed prefix can reflect a running producer or a producer that stopped before recording an outcome.

The result distinguishes an unknown attempt, an ordinal ahead of the committed prefix, and an ordinal that has expired. The latter two include the end of the committed prefix and the first available ordinal, respectively. An I/O error can leave a write's effect uncertain or prevent the caller from obtaining a read observation.

An explicit seal records the producer outcome and the final report count. The first seal must match the count at its commit, and repeating it confirms the recorded marker. A reader can see the marker before fetching all the reports. A consumer can also use an accepted report before seeing the marker. Absence of a named report requires separate coverage evidence for that name. Backends must establish the write and read correspondence for the failures they cover.
:::

The {bpref "job-membership"}[membership model] gives an accepted report its citation in the original invocation. The citation keeps that attribution if a caller later reuses the evidence. A journal service specifies which positions and terminal markers remain readable under its retention and failure policies. Reading the cited report later requires a retention promise that covers it or a separately retained copy.

## Report materialization

:::group "report-materialization-refinement"
Report materialization
:::

:::definition "report-materialization-contract" (parent := "report-materialization-refinement") (uses := "durable-evaluation-journal, accepted-report-preservation, selection-registration-interface") (lean := "Hydra.Controller.ReportMaterialization.acceptReports, Hydra.Controller.ReportMaterialization.Checkpoint")
A page can advance the cursor when the table’s encoded source matches the cursor, every report on the page is accepted and every selected registration is secured. The caller keeps the cursor and accepted table together. The first answer for a name fixes its binding. An equal answer preserves it, and a conflict prevents advancement.

Coverage concerns the set of selected intents. A policy that promises a notification for every occurrence has a stronger obligation when the same intent appears twice. The {bpref "ordered-registration-pass"}[ordered consumer] illustrates that distinction.

The contract takes the selection and the evidence for secured registrations as parameters. The {bpref "report-receipt-checkpoint-counterexample"}[checkpoint counterexample] shows why securing every registration alone is insufficient.
:::

:::theorem "report-materialization-checkpoint" (parent := "report-materialization-refinement") (uses := "report-registration-checkpoint, report-materialization-contract") (lean := "Hydra.Controller.ReportMaterialization.acceptReports_append, Hydra.Controller.ReportMaterialization.Checkpoint.project")
Applying report acceptance to consecutive parts of the same ordered sequence produces the same accepted prefix or the same first rejection. The checkpoint guard ties the prior prefix to the cursor's source, requires acceptance of the full framed page, and requires coverage of every selected registration. Given a path to the working state, its projection appends the checkpoint message to the existing registration session.
:::

:::theorem "report-receipt-checkpoint-counterexample" (parent := "report-materialization-refinement") (uses := "report-materialization-checkpoint, realization-registration-replay") (lean := "Hydra.Controller.ReportMaterialization.receipt_checkpoint_can_contain_conflicting_report")
A contiguous page reaching its terminal count supplies two contradictory answers for one name. The first positive report justifies a registration at ordinal zero. The registry commits its exact receipt, and the receipt-only session can reach a checkpoint. The report fold rejects the guarded checkpoint with the contradiction at ordinal one. The first answer remains accepted, and the original registration still replays to its first key.
:::

### Processing each occurrence in order

:::definition "ordered-registration-pass" (parent := "report-materialization-refinement") (uses := "report-materialization-contract, realization-registration-replay") (lean := "Hydra.Controller.ReportMaterialization.Recovery.Calls, Hydra.Controller.ReportMaterialization.Recovery.Exit, Hydra.Controller.ReportMaterialization.Recovery.Pass, Hydra.Controller.ReportMaterialization.Recovery.Pass.confirmed, Hydra.Controller.ReportMaterialization.Recovery.Pass.committed, Hydra.Controller.ReportMaterialization.Recovery.Run, Hydra.Controller.ReportMaterialization.Recovery.advance")
Fix a framed page of stable observations and an ordered list of selected registrations with their original evidence. Consider a consumer that waits for each receipt and its callback to return before it processes the next selection. For a nonempty list it also waits for the final page callback. Other policies can secure a registration by retaining evidence for reconstruction.

The registry may commit an intent whose reply never arrives. A receipt may arrive and its callback may fail after performing an effect. Record each occurrence in order, distinguishing registry commits, receipts observed by the consumer and callbacks that returned. A failed pass supplies no new checkpoint.
:::

:::theorem "ordered-registration-retry" (parent := "report-materialization-refinement") (uses := "ordered-registration-pass, report-materialization-checkpoint") (lean := "Hydra.Controller.ReportMaterialization.Recovery.Pass.prefixes, Hydra.Controller.ReportMaterialization.Recovery.Calls.recorded_all, Hydra.Controller.ReportMaterialization.Recovery.Run.confirmed, Hydra.Controller.ReportMaterialization.Recovery.Run.retry, Hydra.Controller.ReportMaterialization.Recovery.blocked_retry, Hydra.Controller.ReportMaterialization.Recovery.projected, Hydra.Controller.ReportMaterialization.Recovery.retry_complete_iff")
The callbacks that returned form a prefix of the confirmed receipts, which form a prefix of the commits. A stopped pass, a source mismatch or a rejected report proposes no replacement for the old cursor and table. Repeating the committed prefix with its exact evidence recovers the same keys without allocation, even at capacity.

A replay consisting only of that prefix can advance after successful callbacks exactly when it accounts for all selected occurrences in order, the source matches and the whole page is accepted. Advancement projects to a checkpoint in the registration session. Retrying can repeat notification effects.
:::

:::theorem "repeated-registration-loss" (parent := "report-materialization-refinement") (uses := "ordered-registration-retry, report-registration-checkpoint") (lean := "Hydra.Controller.ReportMaterialization.Recovery.duplicate_loss")
Select the same intent twice. The first receipt arrives and the second reply is lost. The registration session permits a checkpoint because the first receipt covers the only distinct intent. The ordered consumer must wait. If the source matches, the page is accepted and the callbacks return successfully, exact retry can recover the original key twice and allow advancement. A policy that only promises one durable binding per distinct intent need not distinguish these occurrences.
:::

:::theorem "ordered-registration-correspondence" (parent := "report-materialization-refinement") (uses := "ordered-registration-retry, ordered-report-checkpoint, ordered-registration-projection") (lean := "Hydra.Controller.ReportMaterialization.Recovery.Pass.proposal, Hydra.Controller.ReportMaterialization.Recovery.Pass.checkpoint_mem, Hydra.Controller.ReportMaterialization.Recovery.Pass.ordered_returns, Hydra.Controller.ReportMaterialization.Recovery.ReportGuard, Hydra.Controller.ReportMaterialization.Recovery.Run.failure_trace, Hydra.Controller.ReportMaterialization.Recovery.advance_iff_ordered, Hydra.Controller.ReportMaterialization.Recovery.ordered_replay")
Fix a registry history and the selected occurrences for one page. A proposed checkpoint advances exactly when its proposed events form a successful ordered session with the recorded keys and report guard. The trace determines every receipt in order. Incomplete passes project to valid session prefixes. An interruption may leave the last request undecided. A completed exchange with a rejected report guard cannot checkpoint.

Conversely, a successful session justified by the final registry admits an exact replay from that registry. This constructs a fresh pass. The observations alone cannot reconstruct earlier writes or callback effects.
:::

### Recovering after an interrupted page

:::theorem "report-materialization-runtime" (parent := "report-materialization-refinement") (uses := "ordered-registration-correspondence, report-receipt-checkpoint-counterexample, selection-from-open-prefix, ordered-runtime-retry, ordered-runtime-lost-reply, ordered-runtime-resumed, ordered-runtime-selection, open-report-pass, named-report-visit, named-sqlite-replay") (tags := "open-obligation")
*Open obligation.* Show that the same citations and keys survive interruptions, duplicate observations, page boundary changes and sealing.

The {bpref "ordered-runtime-page"}[successful page step] relates a checkpoint proposal to its poll, classification and ordered registration rounds in Lean for the caller's registration policy. The {bpref "ordered-runtime-selection"}[named selection law] identifies requests at the first occurrence of a name when the reported job provides the requested output.

After a failed page notification, the {bpref "ordered-runtime-retry"}[page retry law] gives the same ordered intents and keys on a second successful step from the old checkpoint. This requires the same fresh rows, interpretation, job observations, selection and evidence functions. Each successful registration and callback must preserve earlier bindings and record the returned pair. The bindings must survive the interruption and the next poll.

If a {bpref "ordered-runtime-lost-reply"}[registration call raises an I/O error], the consumer has confirmed only a prefix. The interrupted request has no observed answer and the page cannot advance. If the registry retains the earlier bindings and an exact binding for this request, the model can replay through it without allocating a new key. An earlier occurrence of the same intent may already supply that binding. The interruption alone leaves the effect of this call uncertain.

The {bpref "ordered-runtime-resumed"}[resumed step] connects this interruption to a successful retry from the old checkpoint. With the same interpretation, job observation, selection and evidence functions, only the fresh rows through the interrupted row need to repeat. Both passes must satisfy the registration and callback law above, and the next poll must preserve the bindings represented immediately before the failed call.

The retry recovers the confirmed pairs in order and returns a key for the interrupted request. A binding for that request in the registry after the new poll determines the key. The key alone cannot tell who allocated it.

The {bpref "open-report-pass"}[pass from zero] reconstructs local checkpoints over successful single-report pulls whose first ranges observe an open journal. The {bpref "named-report-visit"}[named consumer] registers the due requests in order before appending a page. A successful classification with fixed policy, work and ordinals gives the same requests across page splits when the relevant prior names agree. For {bpref "named-sqlite-replay"}[replay from a durable journal], justify each first-answer query against the retained prefix at that visit.

Authenticate the producer, polled prefix and prior answers. Determine which append took effect before resuming. A callback can perform an effect and then fail. Any promise of unique delivery needs evidence beyond exact registration replay.
:::

# Realization
%%%
tag := "realization-interface"
%%%

A realization request selects named outputs of a derivation in an acceptance context. A successful response supplies one coherent bundle for those names. If an output designates another derivation, following that output continues in the same interpretation. The {bpref "dynamic-output-lookup"}[lookup model] and its {bpref "compose-output-lookups"}[composition law] give this operation its meaning. The {bpref "mixed-output-counterexample"}[mixed-output counterexample] explains why using separate witnesses for a joint request can admit an impossible result.

A report can name an output before its path is known. The {bpref "ordered-runtime-selection"}[selection rule] can cite that output immediately. A missing name supplies no such citation. When the report gives a path, check the result against that path in the same store namespace. When the path is deferred, bind the learned path to the original derivation and output name. In either case a publication claim also needs evidence of usability at the requested destination.

An accepted witness may come from new work or earlier evidence, including an import or a cache entry. Both routes must justify the same requested names and the caller's acceptance conditions. A policy that demands a fresh {tech}[attempt] supplies its own freshness condition.

The Lean lookup and witness models start from supplied interpretations and an admissibility policy. The {bpref "joint-artifact-capabilities"}[callable capabilities] can pass these observations to the controller. Concrete realizers still need to establish the witness and explain what an unsuccessful or uncertain response says about performed work. See the {bpref "realization-witness"}[witness model] and {bpref "realization-acceptance-policy"}[acceptance obligation].

# Store access and publication
%%%
tag := "artifact-store-interface"
%%%

A store observation belongs to a named logical destination. An endpoint and path locate a possible object in a namespace. The request's artifact identity and trust requirements determine which objects it accepts there.

Index metadata can identify a candidate object or reference. Evidence of usability also needs readable artifacts and complete reference resolution in the same observation. A known reference remains part of the {tech}[reference closure] even when its target is unavailable. Independently named destinations have separate observations. Several endpoints may serve one logical destination if their evidence supports one coherent interpretation of accepted artifacts and references.

{tech}[Publication] requires usable roots for all selected names in one destination observation. {tech}[Retention] requires usable selected roots at every promised observation. A policy may additionally promise that the resolved closure keeps the same exact artifact identities throughout the interval.

Lean checks these conditions for a supplied observation. A concrete destination reader still needs to join reference resolution with availability, including when it performs separate reads. See the {bpref "resolved-store-observation"}[destination observation], {bpref "reference-closure-certificate"}[closure certificate], and {bpref "store-retention-versus-closure"}[retention and exact closure].

## Keeping outputs available

Retention can begin after realization. Suppose a worker reports success and a consumer later asks to retain the result. The consumer must identify the winning result and check the selected artifacts and their closure at the destination. An artifact could have been removed and restored between the report and the first check. A promise covering that interval needs evidence of continuous protection. See the {bpref "publication-retention-contract"}[retention contract].

The {bpref "named-output-handover"}[named worker] can protect an output against collection until a registry takes over. This requires the store to honor both sets of roots and the deployment to preserve the links. A provisional root can persist indefinitely if the handoff stops. Progress needs a caller that resumes the handoff and a responsive store and registry.

After a lost reply, {bpref "receipt-handoff-retry"}[retrying installation] can recover the same reference if the receiver kept the binding. With the reference, an operator can request a fresh observation without reinstalling the binding. Check that the response describes this observation. An old tag can still match the reference.

A {bpref "named-receipt-transfer"}[verified receiving receipt] can identify the same reachable closure at another store. Authenticate the original selection and tie both store observations to the receipt. To promise availability over time, justify the {bpref "retained-job-transfer"}[transfer conditions] at each promised receiving observation. Before releasing the worker’s root, establish how the receiver preserves its own roots.

## Choosing store capabilities

Reading, realizing, transferring, retaining, and updating a mutable publication name are separate capabilities. A deployment selects the capabilities its requests require.

A transfer across namespaces needs evidence that the receiving locators resolve the intended artifacts and references. Transfers may run asynchronously, complete partially, or leave their effect uncertain when a reply is lost. After an uncertain or partial transfer, a fresh destination observation can establish which outputs and references are usable. A retention capability specifies the lifetime it promises. A mutable publication capability specifies which authority may update the name and what an acknowledged update establishes.

:::group "artifact-capabilities"
Realization and destination evidence
:::

:::theorem "joint-artifact-capabilities" (parent := "artifact-capabilities") (uses := "realization-witness, reference-closure-certificate") (lean := "Hydra.Store.Capabilities.observePublication, Hydra.Store.Capabilities.Request.select_eq_some_iff, Hydra.Store.Capabilities.RealizationView.resolveChain_of_classified, Hydra.Store.Capabilities.CertifiedView.usable, Hydra.Store.Capabilities.selected_and_usable")
A realization returns a candidate interpretation or reports refusal or uncertainty. The workflow checks all requested names in that one interpretation and asks a named destination for a single closure observation of the selected exact artifacts. If that read is interrupted, the caller keeps the checked selection. Given sound classification of generated derivations and the supplied closure certificate, Lean proves admissibility and usability in that observation.
:::

# Admission and dispatch
%%%
tag := "admission-interface"
%%%

An admission decision cites accepted discovery evidence and identifies the work it permits. The policy determines which other conditions must hold. They can be satisfied while evaluation continues.

A handoff identifies the required inputs and conveys any supporting observations with their source context. The consuming operation must establish usability at the point of use in its own acceptance context. A workflow may provide inputs before admission, stage them after admission, or satisfy the demand from an accepted witness without starting a fresh build. Evaluator, controller, and worker can occupy separate processes or hosts once their handoffs preserve the required observations.

A planning proposal identifies work and the allocations it requests. The {bpref "scoped-reservation"}[reservation model] evaluates it against the supplied current authority, eligibility, and capacity observation. A previously observed fit can justify trying the proposal. A conforming backend must interpret the current checks and installation of the reservation as one legal transition. Competing allocations must preserve the constraints they share, such as a common capacity limit.

A committed reservation establishes the allocations counted by the policy. A lost reply can leave that commit uncertain, so recovery depends on authoritative observations or the receipt contract offered by the interface. Release and the end of physical execution have their own observations. See the {bpref "reservation-capacity-preservation"}[reservation preservation law].

A policy that limits simultaneous use counts overlapping allocations for each resource. Two attempts can use one slot successively and complete a joint request if the evidence from both remains usable together. A progress promise applies to the work classes and executions covered by its eligibility, availability, retry, and fairness assumptions.

The {bpref "selected-job-admission"}[checked one-selection rule] covers the matching report and output name. The broader {bpref "early-job-admission"}[admission] and {bpref "scheduler-progress"}[progress] obligations remain open. The {bpref "scoped-capacity-composition"}[capacity laws] describe composition under disjoint resource scopes.

## Realization registration
%%%
tag := "realization-registration-interface"
%%%

:::group "registration-contracts"
Realization registration
:::

:::definition "selection-registration-interface" (parent := "registration-contracts") (uses := "realization-intent-registration, realization-registration-replay") (lean := "Hydra.Controller.RealizationHandoff.Registry")
A selection policy supplies an opaque identity for the selected request. The attempt, job name, and selection identity identify one logical intent. The caller supplies the canonical accepted report position and the exact attributed evidence, either as a retained record or by immutable reference. The registry atomically commits that binding with a completion-generation key. Distinct origins receive distinct keys within the allocation scope.

An exact retry recovers the original key, including after completion. An altered ordinal or evidence for the same origin conflicts. An exhausted registry refuses new bindings and continues to serve exact retries. An I/O failure can leave commitment uncertain.

The registry observes all bindings in its configured finite scope once each at one committed state, including intents that have never received a grant. An empty result describes that scoped state. An I/O failure leaves the inventory unobserved. A replacement planner can reread the durable inventory after losing local state and notifications.

A registered key can be visible before its completion generation is reserved. The planner still checks current demand and eligibility. {bpref "current-grant-discovery-interface"}[Current-grant discovery] observes pending grants, and {bpref "recoverable-completion-store"}[per-generation dispatch] reads the corresponding work descriptor and authority. Backends must establish exact identity, allocation uniqueness, per-operation atomicity, and recovery under their stated failure model.
:::

### Proposed submissions from external evaluators
%%%
tag := "external-realization-ingress"
%%%

The {ref "headless-admission-deployment"}[headless example] uses a trusted producer. This proposal would let external CI request one named output. Two callers might need the same build at different destinations. They can share execution while retaining separate delivery obligations. Authorize both calls in the caller’s scope.

* `Submit` would bind a caller token within one scope and protected history. Before sending, persist the token and exact request specifying an authenticated immutable input closure, derivation, output name, optional expected path, policy and requested destination, if any. Keep inputs available through staging.
* `Observe` would read by identity without allocating. Check any expected key. Without one, verify the returned request or retry `Submit` exactly. An authoritative read can show absence, pending confirmation or registration. Absence cannot exclude a concurrent submission. Pending confirmation can hide a commit.

Each identity must have a single binding. An adapter to the {bpref "selection-registration-interface"}[registry] could record the request, eligible alternatives, resource demands and a fresh origin disjoint from evaluator and other submission origins. Resume with that binding after interruption. Return a receipt only after the registry commits the generation key. Work may start before acknowledgment. Exact retries recover a committed receipt even after exhaustion. Changed requests must conflict. Otherwise, switching outputs could allocate two keys under one token.

Observe grants, decisions, holds and destination evidence separately. Bind results to the key, assignment, operation and output. A historical receipt cannot establish {bpref "completion-without-publication"}[current availability].

## Placement snapshots
%%%
tag := "placement-snapshots"
%%%

:::group "placement-contracts"
Placement contracts
:::

:::definition "placement-snapshot-interface" (parent := "placement-contracts") (uses := "scoped-capacity, scoped-reservation") (lean := "Hydra.Scheduler.Snapshot, Hydra.Scheduler.Snapshot.Plan, Hydra.Scheduler.Snapshot.validate")
The caller supplies one fixed finite snapshot of observed evaluation and realization work and its eligible placement alternatives. It names the resource dimensions and supplies exact capacity limits and all charges currently counted by its policy. Each offered alternative identifies a destination and supplies a nonnegative demand in each dimension. The snapshot suffices to propose placements. Gathering measurements or using history to form those offers is an upstream policy choice.

A candidate batch carries the caller's snapshot identifier for correlation and selects at most one offered alternative for each work identity. Validation checks each selection against the original offers and checks the cumulative charges in batch order, adding each demand to the held charges. An empty dimension list imposes no capacity bound. The authority rechecks current assignment, eligibility, and charges when deciding whether to reserve and grant a validated proposal.

Expiry, worker readiness, store usability, and locality can inform the caller's eligibility or placement policy. Any guarantee that depends on those observations needs evidence at the point where it applies. Validation establishes feasibility for the supplied snapshot.
:::

## Interpreting resource measurements

The caller translates platform observations into a placement snapshot. Two providers implement the same observation contract when they each establish the required scope, units, time basis, and availability for their readings. For example, CPU consumed by one process and CPU consumed by an entire delegated build can use the same unit and describe different work.

An unavailable measurement needs an explicit policy before it can yield an offer or a charge. The planner receives eligible alternatives and their charges, and returns proposals in those terms. The grant authority adjudicates a proposal against current state.

:::definition "phase-measurement-source" (parent := "placement-contracts") (uses := "scoped-cpu-accounting, aligned-memory-samples") (lean := "Hydra.Usage.PhaseProfile.Scope, Hydra.Usage.PhaseProfile.RetainedProfile, Hydra.Usage.PhaseSampler.Source, Hydra.Usage.PhaseSampler.Reading, Hydra.Usage.PhaseSampler.interval, Hydra.Usage.PhaseSampler.collect")
A measurement source attaches to one exact execution and returns time-stamped readings for its declared process population, metric basis, and clock. It identifies the physical incarnation in each reading. CPU observations give a cumulative charge over that scope. Runnable demand and memory are sampled gauges supplied when the source can measure them. An unavailable measurement remains distinct from zero.

The sampler keeps a finite prefix and ends it if the incarnation changes or the source becomes unavailable. An ordered pair of readings yields a CPU increment when both cumulative values are present and the counter has not decreased. Readings may describe a single process, a supervised process population, or a resource group. Whole-attempt coverage requires an account of all measured work. Launch and settlement use separate observations.
:::

## Worker control

:::group "dispatch-contracts"
Worker dispatch interfaces
:::

:::definition "worker-control-port" (parent := "dispatch-contracts") (uses := "worker-control-session") (lean := "Hydra.Controller.WorkerDispatch.Client, Hydra.Agent.Control.Reply, Hydra.Agent.Control.Failure")
One callable route submits a command on an exact held dispatch to its worker authority. A delivered reply records the worker's observation for that operation. Launch selection and scope refusals describe checks before the worker acts. An unobserved result can conceal an applied command.

A replacement route must reach the same reservation ledger and protecting execution scope. The {bpref "worker-control-session"}[worker session] describes the legal sequence of commands and physical observations. For a named output, preserve the selected derivation, output name and any path already supplied by the caller through dispatch and result recovery.
:::

:::definition "named-authority-port" (parent := "dispatch-contracts") (uses := "worker-control-port, named-authority-exchange") (lean := "Hydra.Agent.NamedAuthority.Route, Hydra.Agent.NamedAuthority.Command, Hydra.Agent.NamedAuthority.Reply, Hydra.Agent.NamedAuthority.Call, Hydra.Agent.NamedAuthority.Command.accepts")
The controller asks a worker to act on a dispatch. A direct worker can in turn ask a reservation authority to check its route, inspect permission or current ownership, claim or retire a launch, resolve a decision or release a hold. The route fixes the ledger history, reservation scope and claimant. Every command except route verification carries the original dispatch handle.

Only a fresh acquisition permits launch. A missing reply can hide a committed claim. A retry must preserve the fact that the claim was consumed. Replaying the first successful answer could authorize two launches. An uncertain release likewise requires another check. The caller must distinguish a confirmed absence of a hold from a failure to observe it.
:::

The {bpref "worker-control-exchange"}[dispatch exchange] follows the controller’s command. The {bpref "named-authority-exchange"}[authority exchange] follows a direct worker’s request for permission to launch.

# Completion history and authority
%%%
tag := "completion-interfaces"
%%%

:::group "completion-contracts"
Completion history and authority
:::

The {bpref "request-resolution"}[request outcome policy] determines which evidence and principals may propose a terminal decision for each generation. A scheduler applies its own policy for choosing work and allocating resources. Where the outcome policy can revoke or replace the authority used by a worker, a conforming resolution must check that authority at the decision effect.

After a lost grant reply, ask two separate questions. The {bpref "grant-proposal-journal-interface"}[prepared proposal] identifies which comparison to recover. A {bpref "recoverable-completion-store"}[current dispatch query] checks which assignment is still pending at the time of the read. A replayed grant can name an assignment that has already been replaced. Check the current {tech}[dispatch] before acting.

## Reading the decision and current assignment

:::definition "completion-store-interface" (parent := "completion-contracts") (uses := "sequential-completion-history") (lean := "Hydra.Completion.Store")
The effectful interface reserves a generation, resolves a proposed terminal decision, and reads the committed observation of a generation. An I/O failure can leave the operation's effect uncertain. The Lean declaration gives the callable signature. A conforming backend must relate observed successes and uncertain effects to the sequential completion model under its persistence contract.
:::

:::definition "guarded-completion-store" (parent := "completion-contracts") (uses := "guarded-completion-history") (lean := "Hydra.Completion.GuardedStore")
For requests with revocable assignment authority, the guarded signature reserves a generation without assigning it, grants a successor while the generation is pending and the expectation matches, and resolves a worker proposal under the recorded assignment. A read exposes the request's completion observation. After a lost grant reply, repeating the comparison against the former expectation may refuse because the original grant took effect or because a concurrent claimant advanced the assignment. Both outcomes leave the original caller's ownership uncertain.
The {bpref "shared-work-cancellation"}[withdrawal policy] determines how to dispose of a caller's outstanding request, including before any worker is assigned.
:::

:::definition "recoverable-completion-store" (parent := "completion-contracts") (uses := "grant-receipt") (lean := "Hydra.Completion.RecoverableStore")
The callable signature is parameterized by the operation identity, claimant, and work descriptor types. It records or replays a grant using the generation, operation identity, claimant, expected assignment, and descriptor. Its dispatch query observes the current pending grant for one known generation. Resolution checks the claimant and assignment against the recorded authority. The calling protocol establishes who is making the request and who may grant authority.

Identity and replay laws compare logical request and generation keys. The {bpref "grant-receipt-replay"}[grant laws] distinguish recovery of an original receipt from present eligibility to dispatch.
:::

:::definition "current-grant-discovery-interface" (parent := "completion-contracts") (uses := "current-dispatch-keys") (lean := "Hydra.Completion.DispatchDiscovery")
The sibling discovery capability returns each eligible generation key in its configured scope exactly once at one committed state during the read. The order is unspecified. An empty result establishes that the scope contained no eligible current grant at that state. A failed read propagates an I/O error. The backend must establish that its scope and read satisfy the {bpref "current-dispatch-keys"}[scoped observation model]. The calling protocol governs who may use the handle.
To act on a discovered key, query its current dispatch through the {bpref "recoverable-completion-store"}[completion interface]. That lookup can see a replacement dispatch or a generation that has become ineligible. Resolution then checks the applicable authority at the decision effect. Discovery can be repeated after missed wake-ups.
:::

A scoped {bpref "recoverable-generation-runner"}[runner] uses the per-generation completion signature to retrieve a dispatch, ask a worker for publication evidence, and attempt success only when the caller accepts that evidence. This exercises the callable boundary. Authenticating the worker, establishing that the evidence is valid, and justifying recovery of concurrent or repeated effects require further correspondence and policy.

## Charging and releasing capacity

:::definition "unit-reserved-completion-store" (parent := "completion-contracts") (uses := "recoverable-completion-store, atomic-reservation-and-grant, read-only-grant-receipt") (lean := "Hydra.Completion.ReservedStore")
This optional signature counts one hold for each fresh accepted grant in its configured capacity scope. Reserving a generation establishes the logical request. The grant checks capacity against the current held count and compares the expected assignment. A fresh success installs the hold, dispatch authority, and receipt in one committed transition.

Capacity refusal leaves the operation fresh. Once the assignment comparison runs, its receipt persists even when the comparison refuses. An exact retry recovers that historical receipt before consulting current capacity and leaves the held set and current dispatch unchanged.

Dispatch requires that the generation is pending and that its current assignment still has a hold. Discovery returns those keys once each from one committed observation. The {bpref "current-grant-discovery-interface"}[base grant observation] can include a current assignment whose hold has settled. The held observation also includes assignments that have been replaced or whose generation has resolved, until those exact attempts settle.

The authority read returns the committed entry for a known key, including a pending assignment stamp after its hold has settled. A fresh planner can read that stamp and propose a successor with a fresh operation identity. The grant compares the expectation again at its commit. The authority read describes the ledger. A dispatcher uses the separate observation of pending work with a current hold.

The receipt read compares the supplied original proposal against the stored operation in the same logical authority scope. It observes an exact recorded result, a claimant mismatch, a conflicting request, or an unrecorded operation at that read. This lets a controller look for an original response when it lacks authority to submit again. An unrecorded observation can be followed by a commit from an earlier in-flight submission.

Settlement identifies the generation and assignment. It reports whether the call removed that hold. Repeating settlement leaves the state unchanged and preserves other holds. An I/O error can leave the grant or settlement effect uncertain. The calling protocol establishes claimant identity and checks that the exact attempt has stopped consuming capacity before settling it. The completion guard and outcome policy still govern resolution of a delayed result.

The checked capacity law bounds held allocation identities. Two concurrent runners can both observe the same held assignment and each try to start it. Establishing that every physical start is covered by a distinct count, and that settlement tracks actual use, remains an open deployment obligation.
:::

:::definition "grant-proposal-journal-interface" (parent := "completion-contracts") (uses := "ambiguous-grant-retry") (lean := "Hydra.Controller.GrantProposalJournal.Journal")
Before submission, a caller prepares the exact grant request in a configured journal scope. The generation and operation identity bind the original claimant, expected assignment, and descriptor. An exact repeat recovers the pending preparation or its recorded receipt. A different call at that identity conflicts. Callers supply the scope and operation identities. A lookup recovers the call and any receipt for one operation. The pending inventory enumerates the prepared calls with no known receipt in the whole configured scope at one committed observation.

Settlement requires a recorded grant comparison for the exact prepared call, whether the comparison granted the assignment or refused it. The calling protocol authenticates the original logical grant authority and associates its reply with that submission, including when a replacement endpoint serves the same authority. A capacity refusal, grant conflict, or claimant mismatch leaves the journal unchanged.

Repeating settlement with the same call and receipt confirms the record. Conflicting calls or receipts preserve the original. An I/O error can leave preparation or settlement uncertain. Retrying the exact operation recovers the journal observation, while current dispatch authority is observed separately.
:::

## Keeping the winning evidence

:::definition "evidenced-completion-store" (parent := "completion-contracts") (uses := "recoverable-completion-store, evidenced-terminal-history") (lean := "Hydra.Completion.EvidenceStore, Hydra.Completion.EvidenceStore.readStatus")
This optional signature lets callers recover the immutable identity of the accepted success evidence. It retains reservation, grant replay, and dispatch for a known generation. Guarded resolution takes the full decision. Success includes an evidence reference. The signature assumes the caller supplies a trusted claimant identity and checks that the referenced observation meets its acceptance policy. A conforming backend must commit the outcome and reference together and preserve access to the cited record under the same recovery contract.
The read recovers the committed decision and its success reference. The status projection gives a completion-status read. Commit and retry both take the full decision. An I/O failure can leave commitment uncertain. An exact retry under the recorded authority confirms the decision and preserves its reference. A retry under that authority with a different success reference conflicts even though the outcomes have the same status.

Availability at a later time, retention, and authority at a mutable destination each require evidence for that promise. The {bpref "sqlite-evidenced-completion"}[persistence adapter] persists the reference with the outcome. The deployment must make the referenced evidence recoverable for as long as the contract requires.
:::

:::definition "managed-publication-retention" (parent := "completion-contracts") (uses := "evidenced-completion-store, store-retention-release") (lean := "Hydra.Completion.ManagedRetention.Authority, Hydra.Completion.ManagedRetention.Releaser, Hydra.Completion.ManagedRetention.reclaim")
A fresh success can commit only after the backend confirms retention of an open reference belonging to the winning grant. A historical success records the accepted reference. Each subsequent use can acquire its own durable hold while admission remains open. A published view can hold a reference for as long as it promises access. An exact retry can recover an admitted hold after closure. Ending a hold requires positive evidence that its use has stopped, and a delayed acquisition under the ended identity is refused.

Retirement leaves a still-eligible completion open. Once its grant cannot commit fresh success, retirement permanently closes the reference to new holds. After all admitted holds end, the authority identifies the exact dispatch for physical release. An uncertain operation can be retried with the same reference and identity. The backend preserves the release decision against delayed preparation.

A {bpref "managed-release-acknowledgment"}[release acknowledgement] concerns one reference. Releasing it withdraws one reason for protection. Another consumer can still need the same artifact through a different root. The {bpref "retention-release-authority-refinement"}[collection obligation] concerns all live reasons at the time of removal.
:::

:::definition "reserved-evidence-store" (parent := "completion-contracts") (uses := "unit-reserved-completion-store, evidenced-completion-store, reserved-evidence-settlement") (lean := "Hydra.Completion.ReservedEvidenceStore, Hydra.Completion.ReservedEvidenceStore.readStatus")
One authority admits work against the shared pool and records the full decision under that grant. Success binds an exact evidence reference. The status projection provides a read. Every terminal decision leaves outstanding holds charged until exact physical settlement. A retry recovers the full decision, while an incompatible reference conflicts. The deployment independently establishes the scope of holds, accepts the claimed evidence, and supplies physical settlement authority.
:::

## Accounting for calls in a recovered history

:::theorem "invocation-history" (parent := "completion-contracts") (uses := "concurrent-grant-history") (lean := "Hydra.InvocationHistory.Explains, Hydra.InvocationHistory.Explains.bounds, Hydra.InvocationHistory.Explains.admits, Hydra.InvocationHistory.unanswered_of_surplus")
Which calls can account for a committed journal? Fix an initial state and a sequential interpretation of each command. One order must respect response precedence, explain every observed reply and yield exactly the logical journal when we keep only the commands. Replaying this journal gives a final state admitted by the same history.

Count repeated commands separately, including exact retries. For each command the journal count lies between the number of answered calls and the number of submitted calls. If a chosen class of commands has more entries than answered calls, every explaining order includes an unanswered call in that class.
:::

:::theorem "protected-invocation-history" (parent := "completion-contracts") (uses := "invocation-history, protected-authority-promotion-history") (lean := "Hydra.InvocationHistory.schedule_append, Hydra.InvocationHistory.agrees_append, Hydra.InvocationHistory.Explains.append, Hydra.InvocationHistory.Explains.served")
Keep the order explaining a protected prefix. Start the explanation of the suffix from the state obtained by replaying that prefix. The two sets of calls must have disjoint start positions, and no reply in the second set may precede a start in the first. The calls can overlap. Concatenating the orders then preserves precedence and every observed reply.

After any finite sequence of authority steps, a snapshot eligible to serve extends the original protected prefix. Under the same conditions, explaining just the extra commands suffices to extend the original explanation. The adapter must supply the calls available at each cut. A later retry cannot stand in for an invocation missing from the original explanation.
:::

:::theorem "invoked-grant-receipt" (parent := "completion-contracts") (uses := "protected-invocation-history, completion-journal-refinement, read-only-grant-receipt") (lean := "Hydra.InvocationHistory.completion, Hydra.InvocationHistory.receipt_invoked, Hydra.InvocationHistory.protected_receipt")
Replay an explained completion journal from the empty state. An exact recorded receipt implies that someone invoked a grant with that generation, operation, claimant, expected assignment and work descriptor. Several identical calls can match. If the receipt is in the protected prefix, an exact retry at any later serving snapshot returns that receipt and leaves the recovered authority unchanged. This includes refused comparisons and commitments whose replies were lost.
:::

:::theorem "uninvoked-promotion" (parent := "completion-contracts") (uses := "protected-invocation-history, invoked-grant-receipt") (lean := "Hydra.InvocationHistory.promotion_requires_invocation")
Protect a single answered reservation. A successor can preserve it and serve an extended journal containing a grant of assignment zero. An unanswered grant call expecting an unassigned generation explains that snapshot. Remove the call and the same promotion still satisfies the prefix rule, but the reservation alone cannot explain the served journal. Restoring the call with its expectation changed to assignment zero restores the count while leaving the grant unexplained. Only the reservation is protected in this example.
:::

## Which decisions survive failure?

:::definition "persistence-contract" (parent := "completion-contracts") (uses := "sequential-completion-history, invocation-history") (lean := "Hydra.Persistence.Trace, Hydra.Persistence.Linearizable, Hydra.Persistence.Call, Hydra.Persistence.Reply, Hydra.Persistence.step, Hydra.Persistence.Exposes, Hydra.Persistence.Retains, Hydra.Persistence.Durable")
Fix the operations that share one authority, their initial state and the atomic effect and reply of each sequential step. Supply the service's possible finite traces and the failure sequences it promises to cover. Each trace records the start of every call in scope, the position and value of each definitive reply, and the positions of failures and recoveries. The failure sequence determines whether the promise applies. A failure alone imposes no cutoff on the effect of an unanswered call.

Linearizability requires one legal order for each covered trace, spanning any intervening failures. The order includes every answered call and may include unanswered calls. Calls have distinct starts. A reply cannot precede its own call. A call answered strictly before another starts must come first if both are included. Executing the operations in that order must reproduce every observed reply. The order determines a {bpref "invocation-history"}[logical journal] of the included commands. It counts retries separately even when storage combines writes.

For the {bpref "sequential-completion-history"}[basic completion history], the same order covers reservations, resolutions and authoritative reads. A terminal read exposes a decision. A reply confirming a new or previously committed proposal also exposes that decision.

In each covered trace, consider an authoritative read of the same request generation that starts strictly after such a reply. Durability requires it to return that decision if it answers. A read already in progress can finish later without meeting this precedence condition. Durability alone places no requirement on how the first decision was reached.
:::

:::theorem "persistent-terminal-visibility" (parent := "completion-contracts") (uses := "persistence-contract, completion-preserves-decisions") (lean := "Hydra.Persistence.retains_of_explains, Hydra.Persistence.Linearizable.durable")
One legal order explaining the calls in a trace suffices to preserve each exposed decision in that trace. Thus linearizability for the completion operations implies durability. Even if the caller that proposed a decision lost its reply, a later authoritative read that returns the decision establishes the same guarantee for subsequent reads.
:::

:::theorem "unprotected-terminal-read" (parent := "completion-contracts") (uses := "persistent-terminal-visibility, protected-authority-promotion-history") (lean := "Hydra.Persistence.unprotected_read")
A caller reserves a generation and receives confirmation. A resolution records success but its reply is lost. An authoritative read returns success. If only the reservation is protected, a successor can serve a snapshot containing just that reservation. A read started after the first read returns can then report pending. The calls before promotion admit a legal order. The combined history loses an exposed decision and admits no legal order.
:::

:::theorem "protected-decision-recovery" (parent := "completion-contracts") (uses := "protected-authority-promotion-history, invoked-grant-receipt, recoverable-generation-runner") (lean := "Hydra.Controller.DecisionRecovery.origin, Hydra.Controller.DecisionRecovery.attributed, Hydra.Controller.DecisionRecovery.survives, Hydra.Controller.DecisionRecovery.replay, Hydra.Controller.DecisionRecovery.Returned, Hydra.Controller.DecisionRecovery.recovery, Hydra.Controller.DecisionRecovery.invented_suffix")
Suppose one order explains the protected completion journal from empty and its authoritative read is terminal. That prefix identifies a successful grant and a matching guarded proposal among the supplied invocations. The proposal either received a first-commit receipt or went unanswered. Identical retries can obscure which occurrence committed.

Each successfully interpreted successor read retains the outcome. Retrying under the same claimant and assignment confirms it or reports conflict for a different outcome. A fresh classified controller attempt with a successful dispatch poll ends there with no dispatch. That result alone does not establish a decision. The proof leaves poll side effects, outstanding work and availability open.

Each successful operation needs a serving cut extending the protected prefix. The provider must justify the original calls, protection of exposed decisions, fencing and port interpretations. A promoted suffix can invent a terminal decision for another generation while preserving the protected one. Its provenance requires separate evidence.
:::

A backend claiming linearizability must identify all the calls and authoritative replies in its scope, justify its initial state and establish the legal order for every possible trace under its declared crash and visibility assumptions. It must explain when a reply counts as an acknowledgement and how recovery preserves exposed decisions.

The {bpref "sql-completion-refinement"}[SQL] and {bpref "database-failover-refinement"}[failover] obligations remain open. For eventual {bpref "recover-committed-completion"}[recovery], justify response and connectivity guarantees, correlate delivered replies with the caller’s reads and provide polling opportunities even when no hints arrive.

[Herlihy and Wing, Linearizability](https://www.cs.cmu.edu/~wing/publications/HerlihyWing90.pdf)

## Recovering a proposal after a lost reply

The {bpref "reserved-grant-runtime-trace"}[grant caller] distinguishes a returned result from an I/O error. A prepared proposal lets a replacement caller ask about that exact comparison.

:::theorem "prepared-grant-recovery" (parent := "completion-contracts") (uses := "prepared-reserved-grant, reserved-grant-exchange, invoked-grant-receipt, current-dispatch-recovery") (lean := "Hydra.Controller.GrantRecoveryTrace.live, Hydra.Controller.GrantRecoveryTrace.uncertain_iff, Hydra.Controller.GrantRecoveryTrace.cut_iff, Hydra.Controller.GrantRecoveryTrace.Ordered.Covered, Hydra.Controller.GrantRecoveryTrace.Ordered.Covered.historical, Hydra.Controller.GrantRecoveryTrace.recover, Hydra.Controller.GrantRecoveryTrace.retry, Hydra.Controller.GrantRecoveryTrace.dispatch, Hydra.Controller.GrantRecoveryTrace.freshness_matters")
Live admission reserves the generation before calling grant. A prepared submission can report uncertainty when reserve or the subsequent grant returns an IO error. Suppose a common order includes the confirmed reserve, any intervening commands and the unanswered comparison under a fresh operation identity. The order must respect response precedence, occurrence counts and definitive replies. A serving history extending that prefix preserves the comparison, whether granted or rejected.

Suppose reserve succeeded and the grant reply was lost. Given matching port observations, recovery of the pending proposal by lookup attempts local settlement with that receipt. When reserve and grant return normally on retry with the same binding, the planner session recovers the receipt and leaves the modeled grant state unchanged. Recomputing a comparison after reusing the operation can give the wrong answer.

Given a current pending assignment and an explanation of the entire serving history, a dispatch read filtered by the hold at that cut returns the assignment exactly when held. Its grant comes from an invoked operation.

The provider must associate the runtime calls with the selected occurrences, authenticate the proposal, preserve the comparison and justify the served reads. Capacity refusal precedes comparison. Neither a cut nor a local journal entry alone establishes that the grant committed.
:::

## Open obligations for grants and terminal decisions

:::theorem "assignment-grant-recovery" (parent := "completion-contracts") (uses := "recoverable-completion-store, dispatch-obligation, persistence-contract") (tags := "open-obligation")
*Open obligation.* Once a grant call records a receipt, repeating the same request and operation identity as the same authenticated claimant must return the original result. This applies to receipts for successful grants and refused comparisons, including when authority has advanced. Recovering a historical receipt preserves current authority.

A dispatch query for a pending generation with a current held assignment recovers its current grant and the corresponding work descriptor. Without a current hold, the caller must withhold dispatch. Show that these observations survive concurrent calls and the covered failures.
:::

:::proof "assignment-grant-recovery" (uses := "grant-receipt-replay, current-dispatch-recovery, invoked-grant-receipt, uninvoked-promotion, prepared-grant-recovery")
For {bpref "prepared-grant-recovery"}[recovery after an uncertain call], identify the actual reserve and any comparison in the serving history. An error during reserve can leave no comparison to recover. Authenticate the pending proposal and justify the lookup and settlement effects. Explain current assignment and held capacity at one cut before dispatch. The {bpref "uninvoked-promotion"}[promotion counterexample] shows why the caller needs evidence for the commands added by a successor. Extend this interpretation to concurrent histories and the persistence failures in scope.
:::

:::theorem "guarded-outcome-refinement" (parent := "completion-contracts") (uses := "guarded-completion-store, request-policy-refinement, persistence-contract") (tags := "open-obligation")
*Open obligation.* For requests with revocable assignment authority, interpret authenticated worker reports under their generation and assignment. The controller proposes terminal decisions allowed by the request outcome policy. Validating the applicable authority and recording a decision must correspond to one legal transition. Show that overlapping replacement and resolution admit an order that preserves the sequential meanings, and relate the resulting receipts and decisions to authoritative observations across the covered failures.
:::

:::proof "guarded-outcome-refinement" (uses := "guarded-completion-preserves-decisions, worker-report-replay")
Relate committed histories, recorded assignment identities, and returned receipts to the guarded model. For {bpref "worker-report-replay"}[ordinary proposals] that return guard receipts, justify the order of the installed guard calls, their interpretation in one history, the issued dispatch and the decision policy. An I/O error can hide a committed decision. An interpretation of concurrent and recovered histories is still required.
:::

# Delivery and notifications
%%%
tag := "delivery-interfaces"
%%%

:::group "delivery-contracts"
Delivery and notifications
:::

:::definition "notification-contract" (parent := "delivery-contracts") (uses := "dispatch-obligation") (lean := "Hydra.Controller.Notifications.Store, Hydra.Controller.Notifications.Receiver")
A store records an identified occurrence, its destination and payload, and any exact acknowledgement. A receiver may return an acknowledgement for the identified effect. A wake-up tells the consumer to inspect authoritative state. A duplicate or missed wake-up leaves committed occurrences and acknowledgements unchanged. Recovery needs access to a complete pending inventory within the configured scope.
The {bpref "recoverable-dispatch"}[journal laws] specify the pending set and the coverage needed if hints are used to find it. The {bpref "exactly-once-recovery-counterexample"}[recovery counterexample] shows why the pending set alone cannot determine whether an external effect already occurred. A delivery service still needs to establish which records survive, how the destination acknowledges an effect, and which executions meet its delivery promise.
:::

:::theorem "notification-inventory-reconciliation" (parent := "delivery-contracts") (uses := "notification-contract, recoverable-dispatch") (lean := "Hydra.Controller.Notifications.State.mem_pending_iff, Hydra.Controller.Notifications.State.journal_acknowledge, Hydra.Controller.Notifications.State.acknowledge_replay, Hydra.Controller.Notifications.prioritize_perm, Hydra.Controller.Notifications.historical_hints_insufficient")
The typed pending inventory agrees with the delivery journal. An exact acknowledgement replay preserves the ledger. Hints can reorder the observed obligations while preserving their multiplicity. A union of past hints can cover the final pending set even when every earlier hint-based sweep missed an occurrence.
:::

# Backend conformance
%%%
tag := "backend-conformance"
%%%

:::group "backend-correctness"
Backend refinement and substitution
:::

For a replacement consumer, check which notifications remain pending and how to verify acknowledgement. For a replacement store, compare the histories visible to a caller using the same interface.

## Replaying notifications for each subscriber

:::theorem "notification-sweep-runtime" (parent := "backend-correctness") (uses := "notification-inventory-reconciliation") (lean := "Hydra.Controller.Notifications.Runtime.Walk, Hydra.Controller.Notifications.Runtime.reconcile_trace, Hydra.Controller.Notifications.Runtime.Walk.ids, Hydra.Controller.Notifications.Runtime.Walk.attempted, Hydra.Controller.Notifications.Runtime.complete_sweep, Hydra.Controller.Notifications.Runtime.acknowledgement_iff, Hydra.Controller.Notifications.Runtime.Walk.acknowledged")
A failed pending read returns its error before any attempt. Given a complete pending inventory with unique keys at a committed view, a returned sweep attempts each of those occurrences once. Hints can change the order. Missing, duplicate or unrelated hints leave the inventoried keys and their multiplicities unchanged. A row error appears alongside that key and the sweep continues. An attempt can stop before delivery if the binding has changed or already has a receipt.

An attempt returns an acknowledgement result, even a refusal, exactly when a fresh lookup finds the exact pending binding, delivery returns a receipt, verification succeeds and the journal returns that result for the receipt. Each acknowledgement in a returned sweep can be traced to these calls for an inventoried row with that key.
:::

:::theorem "notification-replacement-sweep" (parent := "backend-correctness") (uses := "notification-sweep-runtime") (lean := "Hydra.Controller.Notifications.Runtime.Update, Hydra.Controller.Notifications.Runtime.retained_receipt")
Suppose a receipt committed before its reply was lost. After any finite sequence of modeled records and acknowledgements in that scope, the journal retains the original binding and receipt. An exact acknowledgement retry returns `replayed` without changing the journal. A returned replacement sweep using a complete current pending inventory with unique keys omits that key. If delivery took effect but the occurrence is still pending, the next such sweep attempts it again.
:::

A caller can pass an empty list after a listener failure. A blocked listener can prevent the sweep from starting, and a blocked recipient can delay every later row. A hint cannot repair an omitted row. The store must preserve the modeled history and supply a complete view. The recipient must justify its receipt and deduplicate or reconcile retries if only one external effect is promised.

:::theorem "notification-inbox-replay" (parent := "backend-correctness") (uses := "notification-replacement-sweep, notification-sweep-runtime") (lean := "Hydra.Controller.Notifications.Inbox.receiver, Hydra.Controller.Notifications.Inbox.Accepts, Hydra.Controller.Notifications.Inbox.verified_iff, Hydra.Controller.Notifications.Inbox.attempt_iff, Hydra.Controller.Notifications.Inbox.interrupted, Hydra.Controller.Notifications.Inbox.present, Hydra.Controller.Notifications.Inbox.recover")
The inbox adapter returns the submitted occurrence as its receipt. A positive verification requires an independent inbox read matching the key, destination and payload. A later action such as sending mail requires its own evidence.

Suppose a fresh admission committed but its reply was lost. A replacement retries from the same pending sender entry. Given faithful recipient writes and reads across the modeled updates, the deposit replays without changing the inbox, even if the recipient already recorded a downstream acknowledgement. The read supports the typed reply.

When the sender write observes that binding pending or already acknowledged with the identical receipt, the attempt reports a recorded or replayed acknowledgement. After any further modeled sender updates, the exact receipt remains and the occurrence is absent from the pending inventory.

The two local executions alone cannot identify which operation caused the admission. The caller supplies the ordering of these calls, the lost write's actual commit, faithful operations and continuity of each history. Keep the two histories independent and scope occurrence identities across all senders sharing an inbox. Replacing the inbox with an empty one can admit the message twice. A shared sender and recipient ledger can make a sender's own record look like delivery.
:::

:::theorem "notification-subscriber-recovery" (parent := "backend-correctness") (uses := "notification-inbox-replay, notification-sweep-runtime") (lean := "Hydra.Controller.Notifications.Subscribers.occurrence, Hydra.Controller.Notifications.Subscribers.receiver, Hydra.Controller.Notifications.Subscribers.routed, Hydra.Controller.Notifications.Subscribers.acknowledged, Hydra.Controller.Notifications.Subscribers.after_cut")
One event can owe the same payload to two subscribers. Each has a distinct key. Every acknowledgement result in a returned sweep identifies an inventoried occurrence, its pending sender read, a deposit or replay at the selected inbox, a confirming read and the sender's reply to that exact receipt. The inbox evidence admits the typed exchange even when the sender refuses the acknowledgement.

Suppose both entries are pending and the sender commits one exact acknowledgement. After any modeled sender updates, a returned sweep of the complete current inventory with unique keys omits that subscriber's key for this event. It attempts the other key once if still pending, even with no hints. A changed sender lookup can end an attempt before any inbox contact.

The caller registers the intended subscriptions, keeps each inbox separate from the sender, preserves the logical routes and histories and runs another sweep. An event key alone cannot distinguish the two obligations. A fresh inbox can admit an already delivered occurrence again.
:::

:::theorem "notification-backend-refinement" (parent := "backend-correctness") (uses := "notification-replacement-sweep, notification-inbox-replay, notification-subscriber-recovery, notification-hint-journal-refinement") (tags := "open-obligation")
*Open obligation.* Show that an adapter preserves the scoped pending inventory and the first exact acknowledgement through replacement. Relate a recipient's repeatable effect or evidence read to the acknowledgement when the original reply is lost. State which accepted work remains discoverable during an outage and which delivery progress depends on the recipient.
:::

## Replacing a backend under a fixed client

:::theorem "backend-refinement" (parent := "backend-correctness") (tags := "open-obligation")
*Open obligation.* For a deterministic operation, interpreting its result after execution must agree with applying the specified operation to the interpreted arguments and state. For concurrent or failure-dependent operations, the interpretation must take each covered execution to an allowed observable history. State the failures, visibility, and progress assumptions used by the proof.
:::

:::theorem "finite-backend-substitution" (parent := "backend-correctness") (lean := "Hydra.BackendSubstitution.observes_iff_erases, Hydra.BackendSubstitution.observations_connect_eq, Hydra.BackendSubstitution.projected_observations_connect_mono, Hydra.BackendSubstitution.protected_completion_reads, Hydra.BackendSubstitution.changed_completion_read_distinguished")
For a finite synchronized client and backend, a visible client trace is possible exactly when its shared actions match a backend trace after erasing private steps. Inclusion of backend traces is preserved by composition with the client and further projection. Within a protected terminal-read scope, a covered completion promotion preserves every such read client's finite traces. One read can distinguish a changed in-scope outcome.
:::

## Comparing completion authorities

:::theorem "completion-context-substitution" (parent := "backend-correctness") (uses := "completion-store-interface, persistence-contract, finite-backend-substitution") (lean := "Hydra.BackendSubstitution.CompletionContext.Correct, Hydra.BackendSubstitution.CompletionContext.Legal, Hydra.BackendSubstitution.CompletionContext.protocol, Hydra.BackendSubstitution.CompletionContext.explains, Hydra.BackendSubstitution.CompletionContext.outcomes, Hydra.BackendSubstitution.CompletionContext.contextual, Hydra.BackendSubstitution.CompletionContext.writes_substitution, Hydra.BackendSubstitution.CompletionContext.Recorded, Hydra.BackendSubstitution.CompletionContext.projected, Hydra.BackendSubstitution.CompletionContext.answered_only, Hydra.BackendSubstitution.CompletionContext.retry_distinguishes")
Fix a set of request generations. Suppose two serial implementations of reserve, resolve and read agree initially on these generations. Restrict calls to this scope. Each operation has the specified reply and successor observations throughout that scope.

Then each log explaining the calls under one implementation also explains them under the other, including the same unanswered operations. The same log gives the same scoped observations. Under the same rule for unanswered effects, the two contracts admit identical finite traces with any synchronized client. This holds for a newest-first list of writes and a direct history when unanswered operations may take effect.

Allowing or excluding unanswered effects gives the same verdict when checking a fully answered history in isolation. Checking each prefix can distinguish the policies. A proposal for a pending generation can take effect without a reply. Its retry can report `alreadyCommitted`. Requiring a reply for every effect excludes that prefix.

Now consider a provider starting with an empty call history. Require it to record every start and reply, preserve that history through private steps and supply a covered, linearizable run for every visible prefix. Its client traces remain within the alternative contract allowing unanswered effects, even after projection to public events. Each prefix can have its own explaining order. This inclusion gives no guarantee that the provider realizes every allowed trace.
:::

:::theorem "scoped-completion-substitution" (parent := "backend-correctness") (uses := "finite-backend-substitution, recoverable-completion-store") (lean := "Hydra.BackendSubstitution.querySnapshot_observations_eq_iff, Hydra.Completion.ScopedObservations.lookup_agrees_of_record, Hydra.Completion.ScopedObservations.replace")
At a fixed authoritative cut, a client can read an exact generation entry or look up a particular first grant receipt. The scope check uses the query's generation. Two snapshots supply the same finite query language exactly when they offer the same queries and return the same answers. Equality in the promised scope preserves every connected read client's finite traces. A retained first record fixes both the exact replay answer and the classification of changed claimant or request parameters. An available query reporting an absent record is a distinct observation from an unavailable query.

The serving-availability premise applies to the covered queries at the cut. Excluding former writers and establishing progress through an outage are separate deployment obligations. Changing state after the cut requires a history refinement for the operations that change it.
:::

:::theorem "scoped-completion-ablations" (parent := "backend-correctness") (uses := "scoped-completion-substitution") (lean := "Hydra.Completion.ScopedObservations.compacted_journal_indistinguishable, Hydra.Completion.ScopedObservations.omitted_receipt_distinguished")
A shorter journal can consolidate an exact retry and reorder an unrelated reservation while giving every scoped read client the same observations. The original journal cannot be a prefix of that successor. In another history the successor preserves the exact terminal entry and omits one rejected first receipt. One query for that receipt distinguishes the snapshots.
:::

:::theorem "backend-substitution" (parent := "backend-correctness") (uses := "backend-refinement, completion-context-substitution, scoped-completion-substitution") (tags := "open-obligation")
*Open obligation.* Establish that deployed adapters and their asynchronous composition meet the modeled trace contract under the covered faults. The basic completion law omits grants, guards and evidence receipts. The fixed snapshot law does not cover later writes. Justify the histories and fault coverage for each deployed operation. Establish promised progress on admissible maximal executions under the same environmental assumptions.
:::
