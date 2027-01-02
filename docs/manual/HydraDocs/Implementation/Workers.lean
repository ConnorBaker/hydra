import HydraNixExecutionLaws.NixExecutionBoundary.JointFence
import HydraWorkerRpcLaws.Grpc.Routes
import HydraWorkerRpcLaws.NamedAuthority.Resolve
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraNixExecution.ExecutionAuthority
import HydraWorker.ExecutionAuthority.Core
import HydraWorkerLaws.ExecutionAuthority.Launch
import HydraWorkerLaws.ExecutionAuthority.Settlement
import HydraElasticityPostgresLaws.Managed.Registration
import HydraElasticityPostgresLaws.Managed.RosterExpansion
import HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup
import HydraElasticity.WarmPool.BlockingReason
import HydraCompletionApi.BlockingReason
import HydraNixExecutionLaws.RealizationTelemetry
import HydraWorkerLaws.WorkerDispatch.Observation
import HydraWorkerLaws.WorkerDispatch.Retirement
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import HydraNixExecutionLaws.InputRetention
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.Grpc
import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import HydraNixExecution.LaunchScope.Preparation
import HydraNixExecutionRecovery.Boundary
import HydraManagedBuild.NixExecutionBoundary.Build
import HydraNixExecutionLaws.NixExecutionBoundary.Service
import HydraWorkerLaws.ExecutionAuthority.CompletionSession
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecovery.Recovery.Core
import HydraWorkerLaws.RemoteExecution
import HydraWorkerLaws.SupervisedExecution
import HydraCompletionSQLite.ResourceReserved
import HydraAdmission.AdmissionLoop
import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Pins
import HydraAdmission.RetiringAdmission
import HydraQueueSQLite.DurableQueue.Capacity
import HydraQueueSQLiteLaws.DurableQueue.RegistrationService
import HydraQueueSQLite.DurableQueue.Cursor
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
import HydraAdmission.LiveAdmission
import HydraQueueSQLite.NamedRealizationConsumer
import HydraSystemLaws.Placement.Pause
import HydraSystemLaws.Queue.NamedRealizationConsumer.Dispatch
import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
import HydraElasticityLaws.WarmPool.Contraction
import HydraElasticityLaws.HostCapacity
import HydraElasticityKubernetesLaws.WarmPool.Readiness
import HydraElasticitySystemdLaws.WarmPool
import HydraElasticityFilesLaws.Elasticity.Planning.Baseline.Relay.Publication
import HydraAdmission.SweepWake
import HydraElasticity.WarmPool
import HydraElasticityKubernetes.WarmPool
import HydraSystemLaws.WarmPool.Kubernetes.Readmission
import HydraElasticityLaws.WarmPool.Pressure
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Intake
import HydraWorkerRecovery.Recovery.Admission
import HydraElasticityLaws.Protocol.WarmPool
import HydraWorker.WorkerDispatch
import HydraQueueRpcLaws.WorkerDispatch.Retirement
import HydraPlacementRpc.Grpc
import HydraQueueNixLaws.DurableQueue.RealizationEligibility
import VersoBlueprint
import VersoManual
import HydraWorkerLaws.ExecutionAuthority.Observation
import HydraWorkerServerLaws.Grpc
import HydraAdmissionLaws.LiveAdmission
import HydraQueueLaws.DurableQueue.RegistrationAdmission
import HydraQueuePostgresLaws.Enrollment
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedRealizationConsumer

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Queue and worker execution" =>

A grant can survive controller loss. The {ref "worker-control-protocol"}[worker protocol] separates completion from release.

# Queue admission and execution
%%%
tag := "queue-admission-adapters"
%%%

:::group "queue-admission-implementation"
Queue admission and execution
:::

:::definition "durable-queue-admission" (parent := "queue-admission-implementation") (uses := "validated-placement-candidates, queue-recording-forecast, postgres-named-capacity-ledger, grpc-snapshot-planner") (lean := "Hydra.Controller.AdmissionLoop.reconcile, Hydra.Controller.DurableQueue.run, Hydra.Scheduler.Grpc.planRemoteBefore")
Recovers pending journal preparations before planning fresh batches across interleaved evaluation and realization registrations, supporting inline or bounded remote gRPC planning (`planRemoteBefore`), named capacity vectors, and file-backed wake hints (`SweepWake.Gate`).
:::

:::definition "named-retirement-adapter" (parent := "queue-admission-implementation") (uses := "prepared-offer-recovery") (lean := "Hydra.Controller.DurableQueue.Pins.runFile, Hydra.Controller.DurableQueue.Capacity.Mode.Withdrawals, Hydra.Controller.DurableQueue.checkPrepared, Hydra.Completion.ResourceReservedSQLite.openRetirement, Hydra.Controller.RetiringAdmission.run")
The configuration's capacity mode selects a unit array or a named policy with history and activation. A selected proposal is an observation of the caller journal only. In one protected SQLite history the authority retains the exact retirement or the original grant comparison. Only a confirmed retirement removes a pending call from the sweep's view and excludes its operation from fresh offers. It neither deletes the preparation nor creates a grant receipt. Submission still uses live capacity, enrollment, routes and eligibility. This assumes stable bindings, canonical supported descriptors, intact tables and triggers and a single fenced writer history through commit. A writable copy with identical pins breaks the assumption.
:::

:::theorem "named-retirement-preflight" (parent := "queue-admission-implementation") (uses := "named-retirement-adapter") (lean := "Hydra.Controller.DurableQueue.ReportGrant.checked_withdrawals")
For each row of a successful `checkPrepared` traversal, the caller lookup returned that exact preparation, possibly since settled, and the subsequent enrollment check returned true for that call. This proves coverage of the configured calls, not a joint snapshot, the truth of either provider, or permission to retire.
:::

:::theorem "fresh-admission-after-error" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, sqlite-report-admission") (lean := "Hydra.Controller.AdmissionLoop.recoverPending_covers, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.allows_iff, Hydra.Controller.NamedEvaluationMaterialization.Postgres.accepted")
A completed, uninterrupted `recoverPending` observes recovery for every call in its supplied inventory. Under retirement this is the projected inventory. For a realization, `allows_iff` requires successful selection for that call and a successful response from its configured resolver. If PostgreSQL `accept` with a supplied prior position returns successfully, preflight succeeded, the exact range and citation produced the statement and the writer callback answered `accepted`. This includes exact ticket replay after replacement; it does not establish current producer authority, locking, stream sealing or durability.
:::

:::definition "headless-named-realization-consumer" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, postgres-named-capacity-ledger, named-authority-exchange, grpc-method-lookup") (lean := "Hydra.Semantics.KeysetScan.readRound, Hydra.Completion.ResourceReservedSQLite.heldRound, Hydra.Controller.NamedRealizationConsumer.runFile, Hydra.Agent.ExecutionAuthority.openManagedWorkerAt")
SQLite and PostgreSQL try the saved suffix at its original cut. Only a successful empty suffix permits reopening at a new high mark; an empty page issues no marker. The consumer pages through held grants with pinned lineage and active scopes, dispatches matching claimants to direct or managed worker authorities, checks observed outputs before proposing completion, and retires unused or stale grants while keeping consumed permissions charged until verified quiescence.
:::

:::theorem "sqlite-held-service" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer, scheduler-progress, worker-control-exchange") (lean := "Hydra.Controller.DurableQueue.HeldRound.run_ok, Hydra.Completion.ResourceReservedSQLite.Scan.Window.visit, Hydra.Controller.NamedRealizationConsumer.poll_ok_iff, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.eligibility_correspondence")
The supplied verification callback succeeds after consideration and before any cursor comparison, including a lost comparison (`run_ok`). SQLite evaluation supplies `pure ()`; that callback alone proves no binding check. With faithful markers, ordered bounded snapshots, authentic receipts, and revision headroom, `Window.visit` finds the exact held grant within its page budget. Given an issued grant, opened clients and a ready row whose dispatch is still current, `eligibility_correspondence` preserves the winning grant and identifies the dispatch attempt. It does not validate the upstream registration or report. Completion and retirement require post-commit dispatch readback superseding the pending assignment (`poll_ok_iff`).
:::

# Live worker control

:::group "worker-control-implementation"
Live worker authority and transport
:::

:::theorem "joint-worker-command" (parent := "worker-control-implementation") (uses := "nix-static-terminal, nix-retention-registry, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.Joint.accepted_iff, Hydra.Agent.Grpc.Joint.Installed.accepted, Hydra.Agent.Grpc.Joint.Aliases.fenced")
Static joint commitments succeed iff claimant, expected selection, and command validation match (`accepted_iff`, `Installed.accepted`); sharing one terminal history across listener aliases fences new permission insertions once the terminal decision is read (`Aliases.fenced`).
:::

:::definition "grpc-worker-control" (parent := "worker-control-implementation") (uses := "worker-control-port, worker-control-session, nix-exact-publication-selection") (lean := "Hydra.Agent.ExecutionAuthority.openNix, Hydra.Agent.Grpc.registerControl, Hydra.Controller.WorkerDispatch.Client.advance")
Checks pinned lineage, active scope, claimant, and launch descriptor/scope before maintaining a per-worker cache over Bind/Observe/Start/Complete/Revoke/ConfirmQuiescence/Settle and pairing controller sends with canonical gRPC echoes.
:::

:::theorem "worker-authority-replies" (parent := "worker-control-implementation") (uses := "grpc-worker-control, named-authority-exchange") (lean := "Hydra.Agent.NamedAuthority.Grpc.decodeReplyFor_encodeReply, Hydra.Agent.NamedAuthority.Managed.decodeReplyFor_exact, Hydra.Agent.NamedAuthority.Grpc.Paired.resolve")
Direct replies that fit the 32,784-byte limit round-trip against the submitted bytes and command. An accepted managed reply passes the command’s value checks and is the canonical encoding with that echo. A different cursor, claimant or grant can matter even for a well-typed result. Given a paired successful resolution call and callback, both roles observe the delivered receipt. These checks do not establish pairing or exclude replay of an entire invocation.
:::

:::theorem "managed-placement-observation" (parent := "worker-control-implementation") (uses := "postgres-named-capacity-ledger, current-grant-record") (lean := "Hydra.Completion.ResourceReservedPostgres.Decision.parse_shared, Hydra.Completion.ResourceReservedPostgres.Decision.original_hold, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.observedGroup, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.Observation.unique")
With the original fleet, successful grouped observation checks the registration and classifies one reply for all comparisons. The winner, if any, belongs to exactly one registered operation. For a granted comparison its reported hold bit is decoded from that comparison’s original grant field, even if a different operation won. Given a checked generation header, the same key and the same four projected fields, decoding a comparison has the point decoder’s result. This does not prove that PostgreSQL supplied one faithful snapshot. The earlier registration lookup and any later receipt read are separate observations.
:::

:::theorem "shared-generation-comparisons" (parent := "worker-control-implementation") (uses := "managed-placement-observation") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.Observation.coherent, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.granted")
The projections share one generation entry and one winner. Each is consistent with its own registered comparison. The `PlacementSetObservationPostgres` fixture keeps a superseded hold charged after releasing the new winner. A cached offer is not authorization: even with lane metadata, a normal return from the guarded grant requires the corresponding registration check and live eligibility test before the underlying grant call.
:::

:::theorem "worker-cache-binding" (parent := "worker-control-implementation") (uses := "grpc-worker-control, named-authority-exchange") (lean := "Hydra.Agent.ExecutionAuthority.Worker.bind_attachment")
A successful Bind recovers the exact dispatch or writes it at the prior row count and establishes the matching lookup. The worker keeps settled rows. The `WorkerRecovery` fixture checks insertion order and neighboring slots; this theorem does not establish a dense slot numbering invariant.
:::

:::theorem "worker-cache-start" (parent := "worker-control-implementation") (uses := "worker-cache-binding, grpc-worker-control, named-authority-exchange, nix-realization-agent") (lean := "Hydra.Agent.ExecutionAuthority.Worker.ManagedLaunch.start, Hydra.Agent.ExecutionAuthority.Worker.Handoff.checked, Hydra.Agent.Grpc.interpreted_completion, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_paired")
Fresh managed starts acquire a claim for the posted action (`ManagedLaunch.start`). With a prelaunch check, two pending reads surround it (`Handoff.checked`). For a positive evidenced completion, `interpreted_completion` identifies either the exact receipt read on replay or a fresh capture and guarded resolution call with the encoded receipt. The latter can replay a concurrent decision; a returned status alone does not prove durable storage. After Bind, Revoke and quiescence confirmation, a paired `settled` reply witnesses a release call or an existing tombstone (`retire_paired`).
:::

:::theorem "controller-worker-trace-refinement" (parent := "worker-control-implementation") (uses := "sqlite-held-service, worker-cache-start, managed-worker-recovery-traces, worker-control-exchange") (lean := "Hydra.Controller.WorkerDispatch.advance_observed_iff, Hydra.Controller.WorkerDispatch.Client.NamedControl.Paired.start, Hydra.Controller.WorkerDispatch.Client.NamedControl.Paired.observe")
A positive controller trace identifies the checked exchanges. Given the corresponding Start or Observe paired with an installed listener on the active scope, use that same handle and result at the worker. A journaled started reply includes acquisition and handoff. Client success alone does not establish pairing.
:::

:::theorem "retirement-exchanges" (parent := "worker-control-implementation") (uses := "controller-worker-trace-refinement") (lean := "Hydra.Controller.WorkerDispatch.GrpcHistory.retire_sent, Hydra.Agent.ExecutionAuthority.Worker.confirm_pending_quiescent, Hydra.Controller.WorkerDispatch.Client.NamedControl.Paired.settle")
A retirement returning a settlement reply sent Bind, Revoke, ConfirmQuiescence and Settle. When a pending worker confirms quiescence, carry the managed route and quiet observation through the same dispatch into the paired Settle exchange. A settlement attempt is not a release receipt.
:::

:::theorem "supervised-drain-evidence" (parent := "worker-control-implementation") (uses := "retirement-exchanges") (lean := "Hydra.Agent.SupervisedExecution.Executor.confirmed, Hydra.Agent.SupervisedExecution.checked_quiet_at_effect, Hydra.Agent.RemoteExecution.History.quiet, Hydra.Agent.RemoteExecution.Launch.before_start")
On the matching managed route, confirmation supplies a quiet read or supervisor evidence. With the same binding, accepted fence and join, no new outstanding work and a drained inventory, it stays empty at later settlement cuts. A remote drain requires coverage of all closed routes. In a history of checked launch moves starting with no outstanding work, each new physical action follows an issue and checks authority again at Start.
:::

:::theorem "managed-watchdog-spend" (parent := "worker-control-implementation") (uses := "worker-settlement-quiescence") (lean := "Hydra.Agent.RealizationTelemetry.Target.openAdmitted_exact, Hydra.Agent.RealizationTelemetry.Pin.collect_exact, Hydra.Usage.Pause.Watchdog.Spent.unique, Hydra.Usage.Pause.Watchdog.Spent.resume")
Match the watchdog occurrence to the opened target and its invocation to the collected pin. Opening checks unjoined admission and collection checks the attachment epoch and launch observations. One serialized registration history determines the spend. Under the stated progress, timing, physical response and inventory assumptions, past the deadline plus lag the occurrence is gone or unpaused with its hold intact and no second Start.
:::

:::theorem "completion-publication-gate" (parent := "worker-control-implementation") (uses := "worker-cache-start") (lean := "Hydra.Agent.Grpc.Completion.classified, Hydra.Agent.Grpc.interpreted_completion")
A successful fresh classification uses the captured closure, exact echo and receipt, and requires the configured publication callback to return on those values. A matching prior success skips fresh work. Another writer may commit during capture, so an already-committed response does not prove that publication was skipped. A failed history is distinct from a cancelled one; cancellation alone is not a successful receipt.
:::

:::definition "managed-worker-recovery" (parent := "worker-control-implementation") (uses := "grpc-worker-control, worker-settlement-quiescence, completion-store-interface, postgres-named-capacity-ledger") (lean := "Hydra.Agent.ExecutionAuthority.ManagedExecution, Hydra.Agent.Recovery.ManagedJournal, Hydra.Agent.NixExecutionBoundary.execute, Hydra.Agent.Recovery.openNamedSQLite")
Atomically binds each consumed launch permission to a unique occurrence, runs sandboxed `nix` helpers inside transient `systemd` build cgroups (or local subreaping managers) guarded by exclusive hard-link fences, persists immutable version-2 terminal transcripts after whole-group exit, and sweeps unsettled rows at startup. Before returning a new acquisition the named SQLite adapter checks the pending held winner, charges and exact managed occurrence. Acquisition does not prove a physical start.
:::

:::theorem "unentered-claim-recovery" (parent := "worker-control-implementation") (uses := "managed-placement-observation, supervised-drain-evidence") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.unentered_confirmed, Hydra.Agent.NixExecutionBoundary.observed_prevention, Hydra.Agent.NixExecutionBoundary.Observed.fences")
A successful operator recovery checks the original actor and assignment, calls the prevention port on that claim, and confirms the same occurrence’s evidence and original uncharged comparison. The file implementation requires a matching pre-entry decision, not a joined result. With the protected occupancy and exclusive-link premises of `DecisionFence`, a delayed handoff is refused or fails before acting. These are separate observations, not an uninterrupted admission interval, proof of a particular debit or evidence of logical completion. See the {ref "queue-recovery-deployment"}[operator procedure].
:::

:::theorem "managed-nix-lifetime" (parent := "worker-control-implementation") (uses := "worker-cache-start, managed-worker-recovery, worker-settlement-quiescence, supervised-drain-evidence, managed-watchdog-spend") (lean := "Hydra.Agent.NixExecutionBoundary.completed_admission, Hydra.Agent.NixExecutionBoundary.Observed.fences, Hydra.Agent.LaunchScope.Preparation.InputRetention.retainsLocalInputs_of_localStore")
For the local `execute` entry point, a completed reply witnesses a claimed join and a successful systemd manager report. Its default reader cannot attest a `.remoteNamed` claim. A different reader or manager needs its own correspondence to the common join path. With a retained exclusive decision fence, a delayed handoff is refused or fails before acting. The retention theorem checks that local-store configurations request input pins, not that the operating system keeps them. Actual drainage and watchdog response require their own evidence.
:::

# Scaling a pool of named workers
%%%
tag := "pool-scaling-adapters"
%%%

:::group "warm-pool-implementation"
Worker pool scaling
:::

:::definition "warm-pool-controller" (parent := "warm-pool-implementation") (uses := "headless-named-realization-consumer, postgres-named-capacity-ledger, warm-pool-fleet-turn, destination-publication-authority") (lean := "Hydra.Controller.WarmPool.reconcile, Hydra.Controller.WarmPool.Postgres.Managed.openLedger, Hydra.Controller.WarmPool.Kubernetes.provider")
Reconciles desired worker replicas per claimant from baseline policy, held charges, and pressure signals under epoch-fenced launch gates, Kubernetes UID/resourceVersion preconditions, or locked systemd actuator journals (`ScopedPool.openWorker`).
:::

:::theorem "warm-pool-turns" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, warm-pool-fleet-turn, worker-settlement-quiescence, named-authority-exchange") (lean := "Hydra.Controller.WarmPool.Contraction.submitted, Hydra.Controller.WarmPool.Kubernetes.readmission, Hydra.Controller.WarmPool.Kubernetes.ReissuedAt.separated, Hydra.Controller.WarmPool.Contraction.Closing.fenced")
A successful scale-down observes an elapsed idle grace period, closes at the sampled generation and requests a conditional replica change. For a charged worker with a different serving Pod and the stated cache and ledger premises, successful readmission witnesses a reissue, a fresh eligible Pod and a guarded reopening. Excluding a delayed scale-down requires ordered versions of the same Deployment, no reuse after a change and enforcement of the write precondition. Seeing two different versions alone does not exclude a return to the first.
:::

:::theorem "host-group-opening" (parent := "warm-pool-implementation") (uses := "warm-pool-controller") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.close_reopen_advances_seq_and_invalidates_token, Hydra.Controller.SchedulerPostgresHost.Group.activateFresh_isSome_iff, Hydra.Controller.SchedulerPostgresHost.Group.replayActivated_after_generation_advance, Hydra.Controller.SchedulerPostgresHost.Group.activateGroupMemberOutcome_refines")
In the gate model, closing and reopening increments `openingSeq`, clears activation and rules out tokens minted for earlier openings of the same claimant and actor. Fresh activation checks that opening’s actor and token, the inactive flag, generation and directory revision. It does not advance the sequence. An exact readback can survive a generation advance at the same revision. The PostgreSQL theorem checks the successful call’s configuration and returned binding, not the database transition itself.
:::

:::theorem "roster-and-diagnostics" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, reservation-capacity") (lean := "Hydra.Controller.WarmPool.Postgres.expandClaimants_rejects_overlap, Hydra.Controller.WarmPool.Postgres.expandClaimants_nodup, Hydra.Controller.SchedulerPostgresHost.Group.held_never_closed, Hydra.Reservation.State.diagnose_isEmpty_iff_admissible")
Roster expansion rejects overlap and a successful result contains no duplicates. Member reconciliation does not select idle closure for a held claimant. An empty list of blocking reasons characterizes admissibility when the supplied resource list covers every dimension. Omitting an overloaded dimension can hide the reason for refusal.
:::
