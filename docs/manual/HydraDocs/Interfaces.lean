import HydraDirectoryApi.ExecutorDirectory
import HydraJobsetApi.Service
import HydraElasticityLaws.HostCapacity
import HydraWorker.NamedAuthority
import HydraAuthority.Discovery
import HydraCompletionApi.LaunchRecovery
import HydraCompletionApi.ManagedRetention
import HydraCompletionApi.Reserved
import HydraCompletionApi.Store
import HydraAdmission.GrantProposalJournal
import HydraRegistryApi.JobsetRunRegistry
import HydraNotifications.Notifications
import HydraNotificationsLaws.Notifications
import HydraSemantics.TwoStageLedger
import HydraNotificationsLaws.Notifications.Subscribers
import HydraRegistryRealizationApi.RealizationRegistration
import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import HydraWorkerLaws.GuardedOutcome
import HydraSystemLaws.Execution.DatabaseFailover
import HydraRegistryLaws.Protocol.ReportMaterialization
import HydraRegistryLaws.StandingEvaluation
import HydraWorker.WorkerDispatch
import HydraSemantics.BackendContract
import HydraAuthorityLaws.Execution.BackendSubstitution
import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import HydraCompletionLaws.Execution.CompletionContext
import HydraAuthorityLaws.Execution.GrantAuthorization
import HydraAuthorityLaws.Execution.ConcurrentGrants
import HydraAuthority.InvocationNamespace
import HydraAuthorityLaws.ExecutionAdmission
import HydraEvaluationLaws.Execution.JobPublication.Reads
import HydraCompletionLaws.Execution.Persistence
import HydraEvaluationApi.Backend
import HydraEvaluationApi.Journal
import HydraPlacement.Snapshot
import HydraStoreApi.Capabilities
import HydraStoreLaws.Capabilities
import HydraMetering.PhaseSampler
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Interfaces" =>
%%%
tag := "interfaces"
file := "Interfaces"
%%%

Each interface defines operations, observable results, and obligations after interruption. {ref "semantics"}[Request semantics] defines admissible answers; {ref "protocols"}[Protocols] constrain exchanges; {ref "implementations"}[Adapters] establish {ref "delivery-interfaces"}[conformance].

# Evaluation and discovery
%%%
tag := "evaluation-interface"
%%%

:::group "evaluation-contracts"
Evaluation interface
:::

:::definition "jobset-service-interface" (parent := "evaluation-contracts") (lean := "Hydra.Jobset.Service, Hydra.Jobset.Reads, Hydra.Jobset.ParityQuery.projection, Hydra.Jobset.Catalog, Hydra.Evaluator.Backend")
Jobset providers supply `list`, `read` and `trigger`. The read port also supports optional history, exact runs and operations. Parity queries select their own payload types; unsupported queries and missing observations are distinct. Other optional operations include steps, catalog pages (decreasing invocations with winning grant metadata), logs, trigger lookup and restart. Evaluator backends serialize `interpret` callbacks before returning or throwing, keeping coverage independent of reports.
:::

:::definition "scoped-jobset-registration" (parent := "evaluation-contracts") (lean := "Hydra.Controller.JobsetRunRegistry.Registry, Hydra.Controller.StandingEvaluation.Journal, Hydra.Evaluator.Journal.Store")
Scoped registries atomically bind triggers to submissions, candidates, and allocated invocations (`ensure` replays unchanged on retry and conflicts on changed requests; `page` returns committed rows in ascending order up to `pageCeiling`). Standing-trigger journals and durable evaluation journals (`Begin`, `Append`, `Read`, `Seal`) preserve exact attribution and distinguish unknown, ahead, and expired cursors.
:::

:::theorem "journal-invocation-namespace" (parent := "evaluation-contracts") (uses := "scoped-jobset-registration") (lean := "Hydra.Evaluation.InvocationNamespace.key_injective_iff, Hydra.Evaluation.InvocationNamespace.disjointIntervals_strictMono")
In a shared journal, each permitted invocation number identifies its allocator iff allocator ranges are pairwise disjoint; disjoint bounded intervals preserve each allocator’s local order.
:::

:::group "report-materialization-refinement"
Report materialization
:::

:::definition "report-materialization-contract" (parent := "report-materialization-refinement") (uses := "scoped-jobset-registration, selection-registration-interface") (lean := "Hydra.Controller.ReportMaterialization.acceptReports, Hydra.Controller.ReportMaterialization.Checkpoint, Hydra.Controller.ReportMaterialization.Recovery.Pass")
Checkpointing advances cursor and accepted table together only on matching encoded source, accepted page, and evidence securing every selected intent; ordered passes additionally wait for each receipt and callback before the next selection.
:::

:::theorem "ordered-registration-correspondence" (parent := "report-materialization-refinement") (uses := "report-materialization-contract, report-registration-checkpoint") (lean := "Hydra.Controller.ReportMaterialization.Recovery.advance_iff_ordered, Hydra.Controller.ReportMaterialization.Recovery.Pass.prefixes, Hydra.Controller.ReportMaterialization.Runtime.Rounds.retained, Hydra.Controller.ReportMaterialization.Runtime.interrupted")
In the ordered recovery model, advancement is equivalent to a successful session with recorded keys and report guard. Returned callbacks form a prefix of confirmed receipts, themselves a prefix of commits (`Pass.prefixes`). For sequential runtime passes satisfying `Reflects`, a failed notification leaves the prior checkpoint; a successful retry with the same rows and choices against retained bindings recovers the same registrations.
:::

# Store access and publication
%%%
tag := "realization-interface"
%%%

:::group "artifact-capabilities"
Realization and destination evidence
:::

:::definition "artifact-capability-interfaces" (parent := "artifact-capabilities") (uses := "realization-witness, reference-closure-certificate") (lean := "Hydra.Store.Capabilities.Realizer, Hydra.Store.Capabilities.DestinationReader, Hydra.Store.Capabilities.Failure")
`realize` returns a candidate interpretation for root derivation, chain, and selected names; `read` returns a certificate for one identified destination view, leaving effects unresolved on uncertainty or interruption.
:::

:::theorem "joint-artifact-capabilities" (parent := "artifact-capabilities") (uses := "artifact-capability-interfaces") (lean := "Hydra.Store.Capabilities.Request.select_eq_some_iff, Hydra.Store.Capabilities.CertifiedView.usable, Hydra.Store.Capabilities.selected_and_usable")
Chain resolution is required even for empty selections; given an admitted interpretation, successful selection, sound classifier, and closure certificate, the selected result is admissible and usable in that view.
:::

# Admission, placement, and worker control
%%%
tag := "admission-interface"
%%%

:::group "executor-directory-contracts"
Executor membership
:::

:::theorem "executor-directory" (parent := "executor-directory-contracts") (lean := "Hydra.Controller.ExecutorDirectory.Snapshot.apply_some_iff, Hydra.Controller.ExecutorDirectory.Snapshot.apply_stale, Hydra.Controller.ExecutorDirectory.Snapshot.lookup_apply")
Within one reservation history and activation, matching revisions permit registration, draining, or withdrawal (requiring an existing entry for the latter two), advancing that role’s revision while preserving other roles and rejecting old comparisons even after a route returns.
:::

:::group "registration-contracts"
Realization registration
:::

:::definition "selection-registration-interface" (parent := "registration-contracts") (uses := "realization-registration-replay") (lean := "Hydra.Controller.RealizationHandoff.Registry, Hydra.Controller.HostCapacity.Intent, Hydra.Controller.HostCapacity.State")
Realization registries atomically bind `(attempt, job name, selection)` and canonical evidence to a completion-generation key (`ensure` replays on retry even at exhaustion; `observe` snapshots the scope). Host capacity intents bind pool history, target, and revision to guard membership attestations.
:::

:::group "placement-contracts"
Placement contracts
:::

:::definition "placement-snapshot-interface" (parent := "placement-contracts") (uses := "scoped-capacity-composition") (lean := "Hydra.Scheduler.Snapshot, Hydra.Scheduler.Snapshot.validate, Hydra.Usage.PhaseSampler.Source")
Placement snapshots pair ordered requests, eligible offers, capacities, and counted charges (checked against held plus selected demands). Phase samplers attach to one execution and stop finite prefixes on source loss or incarnation change.
:::

:::group "dispatch-contracts"
Worker dispatch interfaces
:::

:::definition "worker-control-port" (parent := "dispatch-contracts") (uses := "worker-control-session") (lean := "Hydra.Controller.WorkerDispatch.Client, Hydra.Agent.NamedAuthority.Command, Hydra.Agent.NamedAuthority.Response, Hydra.Agent.NamedAuthority.Call")
Controller-to-worker dispatch submits commands for an exact held dispatch and checks echoed scope; the worker’s command determines the type of the authority’s reply. A verification return cannot be a resolution receipt. Shared payload types still require checking the command, history, scope and invocation.
:::

# Completion history and authority
%%%
tag := "completion-interfaces"
%%%

:::group "completion-contracts"
Completion history and authority
:::

:::definition "completion-store-interface" (parent := "completion-contracts") (uses := "completion-preserves-decisions") (lean := "Hydra.Completion.Store, Hydra.Completion.GuardedStore, Hydra.Completion.RecoverableStore")
Completion stores expose reservation, guarded assignment and resolution, historical reads, grant-receipt replay, and scoped dispatch discovery (`DispatchDiscovery`), extended by unit-slot (`ReservedStore`), evidence-bearing (`RecoverableStore` with `Evidenced.Decision`), launch-recovery (`ManagedJournal`), proposal-journal (`GrantProposalJournal`), and managed-retention (`ManagedRetention.Authority`) ports.
:::

:::definition "persistence-contract" (parent := "completion-contracts") (uses := "completion-store-interface") (lean := "Hydra.Persistence.Linearizable, Hydra.Persistence.Retains, Hydra.Persistence.Durable")
Covered traces linearize answered calls (plus any subset of unanswered effects) in reply-before-start order matching sequential semantics; durability requires every post-exposure authoritative read to return the exposed decision.
:::

:::theorem "persistent-terminal-visibility" (parent := "completion-contracts") (uses := "persistence-contract, protected-authority-promotion-history") (lean := "Hydra.InvocationHistory.Explains.admits, Hydra.Persistence.Linearizable.durable, Hydra.Persistence.unprotected_read")
Answered calls ≤ journal entries ≤ submitted calls across explained histories; linearizability implies durability for basic completion, and protecting a terminal read fixes it across promotion (unprotected reads can revert to pending).
:::

:::theorem "assignment-grant-recovery" (parent := "completion-contracts") (uses := "completion-store-interface, persistence-contract, grant-receipt-replay") (lean := "Hydra.GrantAuthorization.Recovery.replay_iff, Hydra.GrantAuthorization.Recovery.dispatch_iff, Hydra.GrantAuthorization.Recovery.current_iff")
In the unit-pool model, submitting a call returns a recorded receipt and the identical state iff the lookup already classifies that call with that receipt. For a pool reached by replaying the command log, dispatch returns exactly the current pending work whose own assignment is held. A terminal assignment can still be charged without being dispatchable. These are observations at a cut, not an entitlement to a successor writer.
:::

:::theorem "guarded-outcome-refinement" (parent := "completion-contracts") (uses := "assignment-grant-recovery, request-evidence-guard, worker-control-exchange") (lean := "Hydra.Completion.GuardedOutcome.atomic_resolve_refines, Hydra.Completion.GuardedOutcome.overlapping_replacement_history, Hydra.Completion.GrantRecovery.postgres_resolve_refines")
Authority validation and commitment form one legal transition (`atomic_resolve_refines`, `postgres_resolve_refines`), and overlapping replacements and resolutions linearize to preserve sequential meaning, receipts, and decisions across covered failures.
:::

# Delivery and backend conformance
%%%
tag := "delivery-interfaces"
%%%

:::group "delivery-contracts"
Delivery and notifications
:::

:::theorem "notification-inventory-reconciliation" (parent := "delivery-contracts") (uses := "recoverable-dispatch") (lean := "Hydra.Semantics.TwoStageLedger.Keyed.State.mem_pending_iff, Hydra.Controller.Notifications.historical_hints_insufficient, Hydra.Controller.Notifications.Subscribers.after_cut")
Typed pending entries match the delivery journal while exact acknowledgement replay preserves state; each subscriber keeps a distinct key across replacement sweeps so acknowledging one skips it and attempts pending peers without relying on historical hints.
:::

:::group "backend-correctness"
Backend refinement and substitution
:::

:::theorem "backend-substitution" (parent := "backend-correctness") (uses := "service-backend, completion-store-interface, persistence-contract") (lean := "Hydra.BackendSubstitution.Refinement.Match.service, Hydra.BackendSubstitution.connect_safe_iff, Hydra.BackendSubstitution.contract_greatest, Hydra.BackendSubstitution.CompletionContext.contextual")
From related initial states, `Match.service` explains every finite public trace. All configured client contexts satisfy their finite trace requirements exactly when the backend observations belong to the intersection of their greatest prefix-closed contracts. For two correct completion adapters with a common policy and initially equal scoped observations, `CompletionContext.contextual` gives equal finite client traces. Applying this to deployed stores requires their correspondence to these adapters.
:::

:::theorem "backend-response" (parent := "backend-correctness") (uses := "backend-substitution, trace-equivalence-allows-deadlock") (lean := "Hydra.BackendSubstitution.Refinement.Match.omega, Hydra.BackendSubstitution.Refinement.Match.terminal, Hydra.BackendSubstitution.Refinement.Match.recurring, Hydra.BackendSubstitution.Refinement.Match.maximal")
`Match.omega` matches an infinite execution step for step, even one with only private steps. For an initially pending obligation, the separate response hypotheses exclude a terminal implementation state while waiting and require misses to preserve the obligation without increasing its rank. A terminating maximal execution must answer. `Match.recurring` supplies a matching infinite execution and an answer on the same labels if misses at opportunities strictly decrease rank and those opportunities recur in the absence of an answer. To transfer terminality itself to the specification, `Match.maximal` requires terminal reflection.
:::

:::theorem "observation-key-substitution" (parent := "backend-correctness") (uses := "backend-substitution") (lean := "Hydra.BackendSubstitution.refinesBy_sound_iff, Hydra.JobPublication.covering_reads_iff")
A key is sufficient for every implementation language exactly when every trace allowed by any input with that key is legal at the original input. For publication reads at a fixed source, checking inclusion for one order covering all names suffices for every finite query list, including repetitions and partial replies.
:::
