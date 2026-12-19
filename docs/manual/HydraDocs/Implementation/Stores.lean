import HydraStore.NamedReceipt.Handoff
import HydraNixExecution.Agent
import HydraNixExecution.NixExecutionBoundary.Result
import HydraNixExecutionLaws.NixExecutionBoundary.Result
import HydraNixLaws.Direct
import HydraNixLaws.NixActivities
import HydraStoreLaws.AdmissibleRealization
import HydraNixExecution.NixExecutionBoundary.OutputRoot
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLiteLaws.Runtime.ManagedRetention
import HydraDeliveryNix.ManagedPublication
import HydraSystemLaws.Delivery.ManagedPublication.Reclaim
import HydraDelivery.NamedDelivery
import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliveryPostgres.NamedDelivery.Journal
import HydraDeliveryFiles.NamedDelivery.Publication
import HydraDelivery.NamedDelivery.Direct
import HydraDeliveryFiles.NamedDelivery.Direct.Command
import HydraDeliverySQLite.NamedDelivery.Direct
import HydraDeliveryApi.NamedDelivery.Core
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraDeliveryRpcLaws.NamedDelivery.Grpc
import HydraDeliveryRpcLaws.NamedDelivery.Archive
import HydraSystemLaws.Delivery.NamedDelivery.Grpc
import HydraSystemLaws.Delivery.NamedDelivery.Sender
import HydraDeliveryFiles.NamedDelivery.Issuance
import HydraDelivery.NamedDelivery.Issue
import HydraSystemLaws.Delivery.NamedDelivery.Issue.Delivery
import HydraSystemLaws.Delivery.NamedDelivery.Journal
import HydraDeliveryNixLaws.NamedDelivery.Listener
import HydraSystemLaws.Delivery.NamedDelivery.Journal.Group
import HydraSystemLaws.Delivery.NamedDelivery.Journal.Interval
import HydraSystemLaws.Delivery.NamedDelivery.Publication
import HydraSystemLaws.Delivery.NamedDelivery.Publication.Subscriber
import HydraDeliverySQLite.NamedDelivery.Registration
import HydraQueueSQLite.DurableQueue.Selection
import HydraRegistrySQLite.JobsetRunRegistry
import HydraDeliverySQLite.NamedDelivery.Worker
import HydraDeliveryNix.NamedRetention
import HydraDelivery.RetainedPublication
import HydraDeliveryNix.RetainedPublication.Nix
import HydraEvaluationLaws.Execution.JobPublication.Retained
import HydraSystemLaws.Store.DestinationReader
import HydraStore.DerivationFootprint
import HydraStore.DerivationReplica
import HydraStoreNixLaws.DerivationReplica
import HydraStoreNixLaws.DerivationReplica.Advertised
import HydraStore.DurablePublication
import HydraStoreNixLaws.DurablePublication
import HydraStoreReplicaSQLite.Registry
import HydraStore.NamedReceipt
import HydraStoreNixLaws.NamedReceipt
import HydraStoreNixLaws.Runtime.NamedReceipt.Handoff
import HydraStore.NamedReceipt.Probe
import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraSystemLaws.Store.NamedReceipt.Guard
import HydraSystemLaws.Delivery.NamedReceipt.Cache
import HydraSystemLaws.Delivery.NamedReceipt.Receiver
import HydraSystemLaws.Store.NamedReceipt.Recovery
import HydraSystemLaws.Delivery.NamedRetention
import HydraStoreApi.NamedReceipt.Report
import HydraNix.Nix
import HydraStore.PublicationEvidence
import HydraStoreNixLaws.PublicationEvidence
import HydraStoreNixLaws.PublicationEvidence.Capture
import HydraSystemLaws.Store.PublicationRecovery
import HydraSystemLaws.Store.PublicationRefinement
import HydraSystemLaws.Store.PublicationRefinement.Joint
import HydraSystemLaws.Store.PublicationRefinement.Joint.Projection
import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
import HydraSystemLaws.Store.PublicationRefinement.Joint.Interval
import HydraSystemLaws.Store.PublicationTransfer
import HydraNix.Realization
import HydraNixLaws.Realization
import HydraStoreNixLaws.RealizationRefinement
import HydraStoreNixLaws.RealizationRefinement.Invocation
import HydraStoreNixLaws.RealizationRefinement.GeneratedInvocation
import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import HydraNixExecutionLaws.NixExecutionBoundary.NamedDemand
import HydraStore.Retention
import HydraStoreNixLaws.Retention
import HydraStore.ArtifactTransfer
import HydraStoreNixLaws.ArtifactTransfer
import HydraStore.VerifiedTransfer
import HydraStoreNixLaws.VerifiedTransfer
import VersoBlueprint
import VersoManual
import HydraDeliveryFilesLaws.NamedDelivery.Command
import HydraDeliveryPostgresLaws.NamedDelivery.Journal
import HydraDeliverySQLiteLaws.NamedDelivery.Worker
import HydraStoreNixLaws.NamedReceipt.Probe

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Nix builds and artifact stores" =>

A build report identifies outputs in one store. Publication requires evidence at the destination. Continued availability requires a retention guarantee.

:::table +header
* * Operation
  * Implementation
  * Limit
* * Realize an output
  * {bpref "nix-realization-agent"}[Nix agent]
  * One build store
* * Stage a derivation
  * {bpref "nix-verified-derivation-replica"}[Verified replica]
  * Requires an origin witness
* * Copy an output
  * {bpref "nix-verified-output-transfer"}[Verified transfer]
  * Requires coherent captures
* * Protect a result
  * {bpref "named-output-handover"}[Worker GC roots]
  * Local protection
* * Issue an order
  * {bpref "named-delivery-issuance"}[SQLite issuer]
  * One scheduled selection
* * Deliver
  * {bpref "named-delivery-command"}[Sender] and {bpref "named-receiver-probe"}[receiver]
  * Retry the same order
* * {ref "joint-observation-protocol"}[Verify a set]
  * {bpref "joint-capture-transfer"}[Joint capture]
  * Requires a coherent view
:::

# Nix realization adapter
%%%
tag := "nix-realization-adapter"
%%%

The {ref "realization-interface"}[realization agent] requests one named output. For dynamic builds, `observeGeneratedBuild` checks one generated step. The {bpref "nix-generated-path-coherence"}[chain checker] takes an existing bundle and a list of reports supplied by the caller.

:::group "nix-realization-backend"
Nix realization
:::

:::definition "nix-realization-observations" (parent := "nix-realization-backend") (uses := "derivation-json-observations, dynamic-output-lookup") (lean := "Hydra.Store.Realization.observeBuild, Hydra.Store.Realization.Bundle.interpretation, Hydra.Store.Realization.Bundle.generatedDerivation?, Hydra.Store.Realization.observeGeneratedBuild")
A successful single-derivation report must match the selected store’s document on derivation path, declared output names and known paths. Reported paths give a partial interpretation. A generated step also checks the producer path, selected output and child path against the previous bundle and the child’s document.
:::

:::definition "nix-realization-agent" (parent := "nix-realization-backend") (uses := "nix-realization-observations") (lean := "Hydra.Agent.realize")
The agent reads the derivation and builds in the selected store. The result must include the requested output and agree with paths known from the report or document. The bundle identifies the build store. Availability requires a separate query.
:::

:::theorem "nix-generated-build-identity" (parent := "nix-realization-backend") (uses := "nix-realization-observations") (lean := "Hydra.Store.Realization.observeGeneratedBuild_sound")
On success, the child derivation path equals the producer output identified as a derivation in the supplied document. The child inherits the producer’s client and store directory. Provenance and admissibility remain assumptions.
:::

:::theorem "nix-generated-path-coherence" (parent := "nix-realization-backend") (uses := "nix-generated-build-identity, compose-output-lookups") (lean := "Hydra.Store.Realization.Bundle.selectOutput_sound, Hydra.Store.Realization.Observations.accept_output_iff, Hydra.Store.Realization.observeGeneratedChain, Hydra.Store.Realization.observeGeneratedChain_sound, Hydra.Store.Realization.observeGeneratedChain_output")
Accepted bindings extend one partial interpretation without conflicts. Output selection on the generated chain agrees with lookup there. Path coherence leaves provenance, admissibility, bytes and destination unchecked.
:::

:::theorem "nix-selected-path-agreement" (parent := "nix-realization-backend") (uses := "nix-realization-agent") (lean := "Hydra.Agent.interpretRealization_sound, Hydra.Agent.NixExecutionBoundary.Result.Payload.check_selection, Hydra.Agent.NixExecutionBoundary.Result.Payload.shared_iff, Hydra.Agent.NixExecutionBoundary.Result.Payload.literal_shared")
A successful worker payload check recovers the requested derivation, target store and one selected output. Two successful checks for the same selection share a path interpretation of that output iff their returned paths agree. A literal path in the admitted job forces agreement.

With no literal in either the job or a floating declaration, separate reports can pass the checker with different paths. Combining them would assign two paths to one name. Agreement on the selection says nothing about unselected siblings or artifact bytes.
:::

:::theorem "nix-realization-acceptance" (parent := "nix-realization-backend") (uses := "nix-selected-path-agreement, nix-generated-path-coherence, accepted-realization-substitution") (lean := "Hydra.Store.Realization.Bundle.accepted_output_iff, Hydra.Store.Realization.observeGeneratedChain_accepted_iff")
Consider one evidence record carrying the checked interpretation. For a selected path, or for a checked generated chain with all requested outputs read from its terminal report, the answer belongs to the results of this record alone iff the record matches the input and root and satisfies validity, trust and freshness. The generated case uses the chain’s own partial conversion of paths to derivations.
:::

:::theorem "nix-worker-invocation" (parent := "nix-realization-backend") (uses := "nix-realization-agent, named-staged-task, nix-selected-path-agreement") (lean := "Hydra.Agent.NixInvocation.command, Hydra.Agent.NixInvocation.arguments, Hydra.Agent.NixInvocation.invoke, Hydra.Agent.NixInvocation.Staged, Hydra.Agent.NixInvocation.Prepared, Hydra.Agent.NixInvocation.Built, Hydra.Agent.NixInvocation.realized, Hydra.Agent.NixInvocation.Built.selection, Hydra.Agent.NixInvocation.Failed, Hydra.Agent.NixInvocation.QueryFailed, Hydra.Agent.NixInvocation.Rejected, Hydra.Agent.NixInvocation.rejected, Hydra.Protocol.NamedAuthority.Submitted.invocation, Hydra.Protocol.NamedAuthority.Submitted.observed")
Given a return from the direct named worker’s submitted action, trace the actual `realizeFrom` call. On success, different origin and target selectors required a completed derivation copy. The target derivation query and the target build of exactly the requested name both exited zero. A distinct origin was the build’s evaluation store. Both commands used the configured Nix executable. The client’s separate `nix-store` path remains a label for later queries.

The two stdout observations from these calls pass the replay check for the same bundle. The selection carries one path at the requested target and directory even if the job supplied only a name. With activity capture, the successful action reads its own buffer and passes any observed rows, including an empty array, to the observer with the handle and bundle.

Failure can occur at request selection, staging, target query, command execution or interpretation. A command can fail to return its output, exit nonzero, or exit zero with an unacceptable report. An error from realization propagates through the action without publishing a successful bundle. Earlier effects may persist.
:::

:::theorem "nix-build-transcript" (parent := "nix-realization-backend") (uses := "nix-realization-agent") (lean := "Hydra.Agent.NixActivities.Target, Hydra.Agent.NixActivities.Transcript, Hydra.Agent.NixActivities.Transcript.read?, Hydra.Agent.NixActivities.Transcript.read_iff, Hydra.Agent.NixActivities.Record, Hydra.Agent.NixActivities.output")
A retained transcript returns its text exactly when the caller matches the invocation, derivation path, requested output, Nix activity ID and trace ordinal. The caller must supply a fresh invocation identity.

The optional direct sink accepts normalized type-101 lines from one closed matching build, up to 64 KiB including newlines. Repeated matching starts or no matching lines yield no transcript. Completeness relies on the trusted Nix stream. A missing intermediate line can go undetected. Text can concern the whole derivation. The sink owns retention and receives the process exit separately.
:::

:::theorem "nix-worker-output-agreement" (parent := "nix-realization-backend") (uses := "nix-worker-invocation, nix-generated-path-coherence") (lean := "Hydra.Agent.NixInvocation.Built.accept_iff")
The observation table accepts that worker selection exactly when its client and directory match and every prior binding for the requested derivation and name agrees with the new path. This criterion includes previously unresolved outputs. It applies when the caller actually checks the singleton projection against one table.
:::

:::proof "nix-worker-output-agreement"
Apply the table’s exact lookup law to the single selected output. A prior lookup and a new entry must have the same value. Conversely the insertion succeeds on absence or agreement.

In `ManagedNixHandover.lean`, evaluate a two-output floating derivation in an isolated origin. Stage it, build `dev` and observe the selected path at the target. A conflicting admitted path and a wrapper forwarding genuine stdout before exiting 19 both fail. Neither publishes another worker callback or recording.

A separate registry shares the target’s directory but reports that path invalid. Replaying the original document and report under its selector still succeeds. The actual worker call at that registry fails. Command attribution requires the {bpref "nix-worker-invocation"}[invocation], and the provider must still honor its store selector.
:::

:::theorem "nix-coordinated-demand" (parent := "nix-realization-backend") (uses := "nix-worker-output-agreement, nix-generated-path-coherence, nix-exact-publication-selection") (lean := "Hydra.Store.Realization.observeBuild_outputs, Hydra.Store.Realization.Bundle.selectOutput_report, Hydra.Agent.NixInvocation.Built.report, Hydra.Agent.NixInvocation.Built.distinct, Hydra.Store.Realization.Bundle.checkDemand, Hydra.Store.Realization.Bundle.checkDemand_iff, Hydra.Agent.NixInvocation.coordinated, Hydra.Store.PublicationRefinement.Selected.coordinated")
Starting from an empty observation table at the target, two successful direct worker calls on different output names of one job always fit. A worker selects one name but keeps the full list of paths decoded from its own successful build command.

The store laws specify a future adapter that receives separate results, an independently supplied demand and one terminal build report. The installed jobset gateway checks overlapping paths from winning dispatches and optional origin attachments against a joint receiving capture. It has no terminal build report for that group. Its historical decisions remain independent of that receiving check.

For the adapter contract, compare every worker result with the supplied terminal report. The check requires the same client, store directory and terminal derivation. Every requested name must have a worker selection and every selection must be requested. Each selected path and every reported path for a demanded sibling must match the terminal report. A sibling observation alone cannot fill a missing selection.

Given successful direct calls for the terminal job and a checked generated chain, a passing check gives a staged worker invocation at the resolved path for each demanded name. If the names are those of the {bpref "nix-exact-publication-selection"}[joint selection], the union of worker selections gives exactly its paths. Artifact identities still come from the origin capture. This comparison neither proves a common physical execution nor grants authority over any sibling.

In `ManagedNixHandover.lean` a deliberately impure floating builder reads a changing file. Replace the private store and registry behind one selector between runs. The observation table accepts the first `dev` and second `out` together. It then rejects both complete build reports. The adapter check rejects the mixed pair against either report. A third report keeps the first `dev` but changes `out`. Its projection passes for `dev` alone. Combining that projection with the first `out` fails because the third report contradicts the demanded sibling.
:::

:::theorem "nix-generated-invocation" (parent := "nix-realization-backend") (uses := "nix-worker-invocation, nix-generated-path-coherence, nix-realization-acceptance") (lean := "Hydra.Store.Realization.GeneratedResult, Hydra.Store.Realization.checkAdditionalOutputs, Hydra.Store.Realization.realizeGenerated, Hydra.Agent.NixInvocation.Generated, Hydra.Agent.NixInvocation.generated, Hydra.Agent.NixInvocation.Generated.nested, Hydra.Agent.NixInvocation.Generated.lookup, Hydra.Agent.NixInvocation.Generated.accepted_iff, Hydra.Agent.NixInvocation.Generated.joint_accepted_iff")
The caller supplies a producer job, one producer output and one or more distinct terminal names. Enable content-addressed and dynamic derivations. A successful call stages and realizes the selected producer output, queries that path as a derivation at the target and checks each requested name against the same document. One nested build command requests the complete list. Its single report identifies the producer, its selected name and the child path. Every requested path comes from that report.

For one evidence record carrying the joint interpretation, the complete named answer is admissible exactly when the record matches the input and producer and passes validity, trust and freshness checks. The child query supplies no additional admission. The producer may have finished before terminal validation fails. The provider still has to honor the executable and store selections.
:::

:::proof "nix-generated-invocation"
Trace the producer call and both subsequent zero-status commands in order. Decode the target query, replay the one-step chain and read each demanded name from its terminal bundle. Apply {bpref "nix-realization-acceptance"}[acceptance] to that entire answer.

In `nixos-tests/IetsReports.lean`, `producer^out^out,dev` returns two floating outputs with distinct paths. Swapping the paths preserves the set of roots and passes a fresh replay. The original observation table rejects the swap. Dropping `dev` leaves a consistent partial report, but {bpref "nix-exact-publication-selection"}[joint selection] fails even with both NAR identities at origin. Changing just the producer output name or repeating the terminal row fails during replay.

This fixture checks one invocation. Nix may reuse existing outputs. Production workers do not invoke this generated step.
:::

:::theorem "nix-generated-trace" (parent := "nix-realization-backend") (uses := "nix-generated-invocation, nix-exact-publication-selection, nix-realization-acceptance") (lean := "Hydra.Store.PublicationRefinement.TraceRow, Hydra.Store.PublicationRefinement.readTrace, Hydra.Store.PublicationRefinement.Selected.traceRows, Hydra.Store.PublicationRefinement.Selected.checkTrace, Hydra.Store.PublicationRefinement.traceCommand, Hydra.Store.PublicationRefinement.auditGenerated, Hydra.Store.PublicationRefinement.auditGenerated_calls, Hydra.Store.PublicationRefinement.auditGenerated_bindings, Hydra.Store.PublicationRefinement.auditGenerated_accepted_iff")
For a successful one-step generated invocation, compare the caller’s independent request and exact origin selection with a separate build-trace query at the target. Success identifies the original root, generated step and entire set of terminal names. The decoded response matches one producer binding, every selected terminal binding and the distinct opaque paths, up to order. Each named path resolves to its exact artifact in the supplied origin table.

Take a realization record agreeing with the origin identities on just those named rows. Require the provider’s classifier to identify the generated artifact as the terminal derivation. The joint answer belongs to the results of this record alone iff the record passes the policy for the input and root. Other outputs and generated classifications may differ.
:::

:::proof "nix-generated-trace"
Retain the ordered output names passed to the nested command. Query both installables together with `nix store build-trace info`, requesting offline operation with zero local jobs, no builders and substitution disabled. Check the decoded rows as a permutation. Use the producer lookup to recover the intermediate identity, then use the exact selection to resolve each terminal path. Apply the single-record acceptance criterion.

In `IetsReports.lean`, both floating paths pass the original and swapped selections at the same origin. The trace accepts only the original mapping. Missing, repeated and opaque-only rows fail. Selecting just `out` still succeeds as a projection, but cannot represent the submitted `out,dev` demand.

This optional check requires the trace keys to name the producer and generated derivation directly. Nix can instead report a resolved key after building dependencies. Such keys fail this check. A store can retain matching traces after collection or import them from a different builder. A later trace establishes neither the source of an earlier command nor current availability. Even identical path reports from rebuilt input-addressed outputs can describe different bytes.
:::

:::theorem "nix-static-terminal" (parent := "nix-realization-backend") (uses := "nix-exact-publication-selection, nix-coordinated-demand, worker-guarded-completion") (lean := "Hydra.Agent.NixExecutionBoundary.NamedDemand.Work.request, Hydra.Agent.NixExecutionBoundary.NamedDemand.encode, Hydra.Agent.NixExecutionBoundary.NamedDemand.decode, Hydra.Agent.NixExecutionBoundary.NamedDemand.Work.interpret, Hydra.Agent.NixExecutionBoundary.NamedDemand.Confirmed, Hydra.Agent.NixExecutionBoundary.NamedDemand.confirm, Hydra.Store.PublicationEvidence.capturePaths, Hydra.Agent.NixExecutionBoundary.NamedDemand.openSession, Hydra.Agent.NixExecutionBoundary.NamedDemand.opened, Hydra.Agent.NixExecutionBoundary.NamedDemand.Built, Hydra.Agent.NixExecutionBoundary.NamedDemand.built, Hydra.Agent.NixExecutionBoundary.NamedDemand.Joined, Hydra.Agent.NixExecutionBoundary.NamedDemand.retained_joined, Hydra.Agent.NixExecutionBoundary.NamedDemand.Session.complete, Hydra.Agent.NixExecutionBoundary.NamedDemand.completed")
The opt-in local worker takes a version-two descriptor for a prepared derivation and a sorted, nonempty set of distinct names with optional path constraints. Both stores are local in the standard namespace. One managed build requests those names together. On successful return its terminal rows come from one zero-status manager report and one joint NAR capture.

The worker uses the same ledger for the guard and the terminal read. Successful completion reads the protected admission and managed claim for the original dispatch and occurrence. It checks an independent capture of the same named paths, NAR hashes and lengths, submits the original rows through the {bpref "worker-guarded-completion"}[worker guard] and reads back those exact bytes from the ledger. The guard must report a commit or an existing decision. Historical replay consults the protected record and ledger independently of current availability.
:::

:::proof "nix-static-terminal"
Check each name against the same derivation document, require exactly the submitted names in the terminal report and verify every selected indirect root. Resolve the names in order against one captured table. On recovery compare the ledger, boundary and full dispatch before accepting the retained rows. Invert the worker proposal and compare both decodings of the guarded reference. Equal root sets alone would miss an exchange of names.

The `ManagedNixEvidence.lean` fixture requests `dev,out` from a three-output derivation. It checks omissions, duplicates, another operation at the same numeric occurrence, swaps and changes to an individual hash or length. A second case removes the fixture’s roots and rebuilds the input-addressed derivation. A changed NAR with the same path and size leaves the request pending.

This adapter leaves the scalar service and its original wire format unchanged. The deployment must authenticate the journal writer, connect the manager response to the command and supply a coherent store from the build through capture. The roots cover ordinary garbage collection. Nix can reuse existing artifacts. The completion retains terminal identities only. The {bpref "joint-worker-command"}[dedicated listener] handles local retention. Automated scheduling and generated chains remain separate work.
:::

:::theorem "nix-realization-refinement" (parent := "nix-realization-backend") (uses := "nix-static-terminal, nix-generated-trace, nix-generated-build-identity, realization-witness, nix-realization-acceptance, nix-coordinated-demand, nix-exact-publication-selection") (tags := "open-obligation")
*Open obligation.* Establish provenance and admissibility of each build bundle. For the {bpref "nix-generated-trace"}[audited step], justify the provider’s classification of the generated NAR and agreement on the named trace rows at one origin observation. More general chains and resolved keys still require a provider interpretation. Establish agreement across calls for one demand where paths remain unknown, or check them together and reject conflicts. The {bpref "nix-exact-publication-selection"}[selector] checks the chain and uses one terminal report for all requested outputs.

For the {bpref "nix-static-terminal"}[local named demand], connect the writer’s manager response and joint capture to the protected record across restarts. Pair returned actions with their actual submissions. Justify the demanded origin and target throughout staging, query and build. Show that callers combining separate outputs actually apply the {bpref "nix-coordinated-demand"}[joint comparison] or provide equivalent evidence. Bind the complete demand and its terminal report to the same authorized input and store history.
:::

# Nix artifact store adapter
%%%
tag := "nix-store-adapter"
%%%

The {ref "artifact-store-interface"}[store client] takes explicit store selectors for queries and both transfer endpoints.

:::group "nix-store-backend"
Nix store queries and transfer
:::

:::definition "nix-store-queries" (parent := "nix-store-backend") (lean := "Hydra.Store.Nix.Client, Hydra.Store.Nix.Client.references, Hydra.Store.Nix.Client.requisites, Hydra.Store.Realization.Bundle.requisitesAt")
Nix returns immediate references or transitive requisites. Named queries use the bundle’s output path and the supplied client. An empty reference set is valid. Process failure raises a query error.
:::

:::definition "nix-output-transfer" (parent := "nix-store-backend") (uses := "nix-realization-observations") (lean := "Hydra.Store.Nix.Client.copyTo, Hydra.Store.Realization.Bundle.copyTo")
The adapter asks Nix to copy a named output and its closure from the build store under configured signing and trust rules. Destination availability requires an independent observation.
:::

:::definition "nix-derivation-handoff" (parent := "nix-store-backend") (uses := "nix-realization-agent") (lean := "Hydra.Store.Nix.Client.copyDerivationTo, Hydra.Agent.realizeFrom")
Evaluation and build stores must share a path namespace. For distinct selectors, the agent first copies the admitted derivation and closure under Nix trust policy. It reads the derivation and checks the named build result at the worker. Failed copies can leave registrations. Publication requires a separate destination check.
:::

The {ref "verification"}[registration fixture] runs `nix copy --derivation` from the evaluator daemon to a signed `file://` cache. The worker imports over HTTP with stock Nix. {ref "candidate-nix-backends"}[Nix gRPC store plugins] are optional.

## What does the destination check establish?

:::definition "nix-publication-capture" (parent := "nix-store-backend") (uses := "nix-store-queries, reference-closure-certificate") (lean := "Hydra.Store.PublicationEvidence.capture, Hydra.Store.PublicationEvidence.captureWithVerifyOptions, Hydra.Store.DurablePublication.verifyTrustOptions, Hydra.Store.DurablePublication.recover, Hydra.Store.PublicationEvidence.checkClosure_sound, Hydra.Store.PublicationEvidence.sameMetadata_lookup, Hydra.Store.PublicationEvidence.Receipt.usable")
Capture checks exact roots, resolves every reference, verifies NAR contents and trust, then rereads metadata for drift. An optional origin table constrains resolved identities throughout. A coherent capture satisfying the interpretation premises establishes usability at that observation. Continued availability requires retention. Durable cache recovery (`Hydra.Store.DurablePublication.recover`) and `hydra-managed-warm-issuer-postgres --recover-published-from-cache` use `verifyTrustOptions` and `captureWithVerifyOptions` so `nix store verify --stdin` enforces the pinned `trustedPublicKey` directly without ambient `NIX_CONFIG`.
:::

:::theorem "publication-capture-calls" (parent := "nix-store-backend") (uses := "nix-publication-capture") (lean := "Hydra.Store.PublicationEvidence.Command, Hydra.Store.PublicationEvidence.Query, Hydra.Store.PublicationEvidence.Metadata.normalized_eq_iff, Hydra.Store.PublicationEvidence.sameObservation_iff, Hydra.Store.PublicationEvidence.capture_calls, Hydra.Store.PublicationEvidence.capture_result")
Success preserves scope, store selector and root order including duplicates. Two recursive `path-info` reads agree on every address, NAR hash, size and direct reference set. An expected table must agree on those observations, and its original representation is retained in the receipt. Between the reads, one `store verify --stdin` receives every address and exits zero.

Stable metadata permits a provider to remove the first object before verifying the second. Simultaneous availability needs independent evidence.
:::

:::theorem "nix-path-info-rows" (parent := "nix-store-backend") (uses := "publication-capture-calls") (lean := "Hydra.Store.PublicationEvidence.Reported, Hydra.Store.PublicationEvidence.Decoded, Hydra.Store.PublicationEvidence.readMetadata_rows, Hydra.Store.PublicationEvidence.capture_rows")
Fix any address. After a successful capture, inspect the parsed `info` object of either recursive `path-info` response. If no key expands to the address under the configured directory, the receipt has no row there. Otherwise the receipt reports the NAR hash and size of the last matching row in the decoder’s traversal. The row declares format version two and the configured directory. A direct reference belongs to the receipt row iff the response row lists a basename that expands to it. Repeated references and their order do not affect membership.
:::

:::proof "nix-path-info-rows"
Follow the decoder’s insertion loop at one arbitrary address. The remaining rows either supply the last matching insertion or leave the current lookup unchanged. Starting with an empty table gives the absence case. The decoder projects the two NAR fields and converts the reference array to a set. Transfer those observations to the receipt by the normalized comparisons before and after verification.

In `StoreRetention.lean`, replace the reference array of a stock Nix response by the same references with one repeated. The decoder returns the same table. Change the declared directory, version or array type and decoding fails. Omit a redundant direct edge instead and decoding succeeds with exactly that omission. Even though every reachable set stays the same, capture against the actual store rejects the shortened table. Establishing what the store declared still requires fidelity of the process output.
:::

## Estimating and staging build inputs

:::theorem "derivation-footprint-estimate" (parent := "nix-store-backend") (uses := "nix-publication-capture") (lean := "Hydra.Store.DerivationFootprint.missing, Hydra.Store.DerivationFootprint.missing_eq_some_iff, Hydra.Store.DerivationFootprint.missing_zero_iff, Hydra.Store.DerivationFootprint.estimate, Hydra.Store.DerivationFootprint.estimateGroup")
The estimate exists exactly when each destination registration at a required path agrees on NAR hash, size and direct references. Sum the uncompressed NAR sizes of missing rows, counting repetitions. For positive source sizes, zero means every row matches.

The worker traverses direct references from all distinct derivations in batches. It expands each path once and queries the destination once for the union. Shared paths count once, distinct paths with equal hashes separately. Only explicit JSON null means absent. Failures, omissions, conflicts, missing local references or UInt64 overflow invalidate the estimate.

A registration can outlive its file. The observer reads metadata without staging or verifying archives. A warm launch may still fetch every archive for verification. The score excludes compression, retries, verification traffic and products outside the closure. Operators establish common origin, target identity and freshness.
:::

:::theorem "nix-verified-derivation-replica" (parent := "nix-store-backend") (uses := "nix-derivation-handoff, nix-publication-capture, iets-derivation-correspondence") (lean := "Hydra.Store.DerivationReplica.Origin, Hydra.Store.DerivationReplica.observe, Hydra.Store.DerivationReplica.stage, Hydra.Store.DerivationReplica.Receipt.confirms, Hydra.Store.DerivationReplica.Receipt.metadata_eq, Hydra.Agent.realizeFromReplicas")
An exact evaluation-origin witness supports staging after origin loss. The worker checks configured replicas against recorded NAR identities and references, reports failed attempts, copies and verifies locally. The receiving table agrees with the origin at every registered address. A coherent receiving view establishes usability for local realization. Deployment supplies attribution, durable evidence, replicas and availability through use. Callers control placement and retries after launch.
:::

:::definition "advertised-derivation-staging" (parent := "nix-store-backend") (uses := "nix-verified-derivation-replica") (lean := "Hydra.Store.PublicationEvidence.advertiseAt, Hydra.Store.DerivationReplica.AdvertisedReceipt, Hydra.Store.DerivationReplica.stageAdvertised")
Direct staging uses a provisioned cache’s recursive advertisement. Only the receiver certifies contents. Operators bind publisher, cache and namespace. Metadata may be cached. Nix may trust an unsigned content address.
:::

:::theorem "nix-advertised-staging-trace" (parent := "nix-store-backend") (uses := "advertised-derivation-staging, nix-publication-capture") (lean := "Hydra.Store.DerivationReplica.stage_trace, Hydra.Store.DerivationReplica.Observed, Hydra.Store.DerivationReplica.stage_checks, Hydra.Store.DerivationReplica.AdvertisedReceipt.metadata_eq")
Success requires a common store directory and the reported derivation at the source. The source check precedes the copy request and independent receiving capture. Each endpoint runs Nix verification on all paths between matching metadata reads. The source uses `--no-contents`. The receiver checks even preexisting bytes. Hashes, sizes and direct references agree at every address.
:::

The call identifies the source client and arguments. Registration data alone cannot. Metadata can survive archive loss or change. Nix may reuse local bytes. Copy success gives no byte count.

:::theorem "nix-advertised-staging-closure" (parent := "nix-store-backend") (uses := "nix-advertised-staging-trace, derivation-footprint-estimate") (lean := "Hydra.Store.DerivationReplica.stage_confirms, Hydra.Store.DerivationReplica.AdvertisedReceipt.none_missing, Hydra.Store.DerivationReplica.AdvertisedReceipt.missing_body")
In a coherent receiving view, the derivation resolves to the advertised artifact and its closure is usable without further source access. Comparing these tables yields a zero estimate for missing bytes.

Remove one accepted dependency without changing tables or resolution. The estimate stays zero and usability fails. Deployment must establish evaluator attribution and preserve the closure through use.
:::

:::definition "nix-durable-derivation-origin" (parent := "nix-store-backend") (uses := "nix-verified-derivation-replica") (lean := "Hydra.Store.DerivationReplica.SQLite.openRegistry, Hydra.Store.DerivationReplica.SQLite.Registry.record, Hydra.Store.DerivationReplica.SQLite.Registry.load")
SQLite binds a primary and store namespace. First recording checks the primary and saves the canonical admission, attribution, output selection and verified closure. Replay uses the first committed witness and rejects changed attribution. Recovery checks binding and closure before consulting sources. Preserve the database, primary identity at capture and worker closure through use.
:::

`hydra-run agent record-origin NIX NIX-STORE ORIGIN STORE-DIR SQLITE DATABASE KEY` reads an admission from `hydra-run schedule`. Supply it again to `hydra-run agent from-replicas NIX NIX-STORE WORKER STORE-DIR SQLITE DATABASE KEY ORIGIN [REPLICA ...]`. Sources are tried in order. Without replicas the primary supplies the closure. Otherwise it identifies the binding and may be offline. Managed gateway workers retain their launch and settlement authorities.

## Transferring selected outputs

:::theorem "nix-verified-artifact-transfer" (parent := "nix-store-backend") (uses := "nix-publication-capture") (lean := "Hydra.Store.VerifiedTransfer.copyArtifact, Hydra.Store.VerifiedTransfer.ArtifactReceipt, Hydra.Store.VerifiedTransfer.ArtifactReceipt.metadata_eq, Hydra.Store.VerifiedTransfer.ArtifactReceipt.usable")
Given one independently identified root, capture its origin closure, request the copy and verify the receiving closure. A receipt establishes matching metadata by address and usability in a coherent receiving observation. Evaluator input staging uses this operation. Continued availability requires retention.
:::

:::theorem "nix-artifact-copy-trace" (parent := "nix-store-backend") (uses := "nix-verified-artifact-transfer") (lean := "Hydra.Store.PublicationEvidence.closureSha256, Hydra.Store.PublicationEvidence.closureSha256_eq, Hydra.Store.VerifiedTransfer.copyArtifact_changed_closure, Hydra.Store.VerifiedTransfer.copyArtifact_trace, Hydra.Store.VerifiedTransfer.copyArtifact_checks, Hydra.Store.VerifiedTransfer.copyArtifact_copy_error")
A successful `copyArtifact` call binds its receipt to the source and receiving selectors and caller-supplied scopes. The source capture precedes the copy command for that root. If the caller supplies a closure digest and the captured digest differs, the operation returns an error in the final state of the source capture, before requesting a copy. The receiving capture checks the table from that same source capture. A copy error propagates in the state it leaves.

The version 2 digest covers the compact UTF-8 JSON array of pairs in ascending path order. Each pair contains the absolute path and a metadata object with `narHash`, `narSize` and `references`. Each reference array lists distinct absolute paths in ascending order. Reordering or repeating an edge preserves the digest. Inferring equal normalized tables from a match requires faithful canonical encoding and absence of a SHA-256 collision between the compared inputs. This binds all returned rows. Coherence and completeness of the recursive store answers remain deployment obligations.

Two source selectors can expose identical tables. A warm receiver can satisfy the capture with zero bytes moved. Command failure can leave copied data.
:::

:::theorem "nix-verified-output-transfer" (parent := "nix-store-backend") (uses := "nix-output-transfer, nix-verified-artifact-transfer") (lean := "Hydra.Store.VerifiedTransfer.copy, Hydra.Store.VerifiedTransfer.Receipt.confirms, Hydra.Store.VerifiedTransfer.Receipt.metadata_eq")
Given the expected NAR identity, the adapter checks the bundle, captures the verified origin closure, copies via Nix and verifies the receiver against that table. The receipt preserves the selected binding and per-address metadata. Coherent captures establish destination usability at capture. A path alone cannot supply the expected identity.
:::

:::definition "nix-exact-publication-selection" (parent := "nix-store-backend") (uses := "nix-generated-path-coherence, nix-publication-capture") (lean := "Hydra.Store.PublicationRefinement.exactView, Hydra.Store.PublicationRefinement.exactView_output, Hydra.Store.PublicationRefinement.select, Hydra.Store.PublicationRefinement.Selected.output_origin, Hydra.Store.PublicationRefinement.checkDestination, Hydra.Store.PublicationRefinement.agreesOnRows_lookup")
One origin table resolves build paths to exact NAR identities. Generated steps require that identity and a checked derivation. One terminal report must name all selections. The receiver must match scope, selector and exact selected roots. Every receiving row must match origin metadata and references. Intermediate derivations may stay at the origin.
:::

:::theorem "nix-cited-publication-bridge" (parent := "end-to-end") (uses := "nix-exact-publication-selection, attributed-job-publication") (lean := "Hydra.Store.PublicationRefinement.checkDestination_usable, Hydra.Store.PublicationRefinement.checkDestination_scope, Hydra.Store.PublicationRefinement.Selected.cited_realization, Hydra.Store.PublicationRefinement.Selected.cited_publication")
Given a historical job requesting the root, a policy admitting the origin view and generated derivations, and a coherent matching receiving capture, the checked selection yields one joint realization and closed certificate for the same artifacts. Usability holds at capture.
:::

## Retaining and releasing GC roots

:::group "retained-publication-implementation"
Retained publication
:::

:::definition "nix-retention-registry" (parent := "retained-publication-implementation") (uses := "nix-publication-capture") (lean := "Hydra.Store.Retention.openLocal, Hydra.Store.Retention.Retained.usable")
The registry binds a verified closure to an immutable operation, installs GC roots and rechecks registration and closure. Restart resumes preserved preparations. Collection before installation requires exact rematerialization. Tombstones prevent reuse and reserved root names fence delayed installers. Preserve the registry, tombstones, exclusive root namespace, store and trust settings. Power or storage loss needs additional durability.
:::

:::theorem "nix-publication-recovery" (parent := "retained-publication-implementation") (uses := "nix-exact-publication-selection, nix-retention-registry, artifact-publication, completion-without-publication, store-retention-release") (lean := "Hydra.Store.PublicationRecovery.checkRecovery, Hydra.Store.PublicationRecovery.checkRecovery_destination, Hydra.Store.PublicationRecovery.usable_after_collection_iff, Hydra.Store.PublicationRecovery.endpoint_checks_allow_gap")
After a lost reply, preserve the receiving capture, key and reference under one stable authority. Recovery matches key, reference, destination, namespace, selector, requested tag, ordered roots and metadata. The new observation passes the original destination check with that tag even with the origin offline.

Under fixed declarations and resolutions in a coherent view, removal preserves usability exactly when it misses the joint transitive closure. Identical observations can surround an empty accepted set. Timing and source release need independent justification.
:::

:::definition "nix-retained-publication-composition" (parent := "retained-publication-implementation") (uses := "retained-publication-runner, nix-retention-registry, sqlite-evidenced-completion") (lean := "Hydra.Controller.RetainedPublication.nixRetention")
Local Nix retention and SQLite completion recover the exact reference after process restart if both states survive. Delay release through outstanding guarded completion and the promised retention period.
:::

:::definition "sqlite-retention-authority" (parent := "retained-publication-implementation") (uses := "managed-publication-retention, sqlite-evidenced-completion") (lean := "Hydra.Completion.SQLiteManagedRetention.Identity, Hydra.Completion.SQLiteManagedRetention.openPinned, Hydra.Completion.SQLiteManagedRetention.openStore")
One SQLite authority records completion and reference lifetime. New success requires the winning grant’s exact open reference and confirmed live retention. Retirement waits while the staging grant can resolve, including pending confirmation. After settlement or supersession it closes admission to new holds and reports readiness only once all holds end. Preserve history, hold endings and close records for recovery and exact historical reads.
:::

:::theorem "sqlite-retention-reopen" (parent := "retained-publication-implementation") (uses := "sqlite-retention-authority") (lean := "Hydra.Completion.SQLiteManagedRetention.reopenStore, Hydra.Completion.SQLiteManagedRetention.executeAt, Hydra.Completion.SQLiteManagedRetention.commands, Hydra.Completion.SQLiteManagedRetention.reopenStore_commands")
Save the identity from `openPinned` for each roster member. If `reopenStore` succeeds, its identity check returned `1` at the resolved database path. The returned authority uses that same executor for reservation, grant, dispatch, resolution, observation, staging, confirmation, acquisition, ending use and retirement.
:::

The SQLite adapter checks the identity within each transaction and requires a completion marker after commit. Use `reopenStore` for recovery. Both `openStore` and `openPinned` can initialize a new history. Trust the path during first enrollment and retain the roster independently. Copies sharing an identity still require a single writable history.

In `ManagedRetention.lean`, two histories have the same owner and reference. A pending completion blocks release. After the databases move, all ten commands refuse the other history at the old path. Reopening the moved history with its saved identity preserves the active hold. After that use ends, retrying a lost release reply preserves both terminal references and the ended use.

:::definition "managed-nix-publication" (parent := "retained-publication-implementation") (uses := "sqlite-retention-authority, nix-retention-registry, recoverable-generation-runner") (lean := "Hydra.Controller.ManagedPublication.Preparation, Hydra.Controller.ManagedPublication.run, Hydra.Store.Retention.Registry.reserve, Hydra.Controller.ManagedPublication.nixPreparation, Hydra.Controller.ManagedPublication.nixReleaser, Hydra.Controller.ManagedPublication.Owned, Hydra.Controller.ManagedPublication.checkOwner")
The controller records the immutable reference and stages it with the completion authority. It keeps the dispatch through installation and observation before resolving. Both operations check the namespace, request, generation, operation and canonical reference. Without that check, a preparer could install another namespace’s pending root. An interruption can leave an unrooted manifest. The reclaimer matches the acknowledged owner to the Nix namespace and fences delayed installation. Uncertain release can retry the same retirement and effect. Independent roots can still protect shared dependencies.

{bpref "retention-release-authority-refinement"}[Correspondence] requires actual transactions and Nix root arbitration. Preserve both authorities, exclusive namespaces per scope and a precise hold policy. Ordinary reads give point observations. Interval guarantees require holds.
:::

:::theorem "managed-release-acknowledgment" (parent := "retained-publication-implementation") (uses := "managed-nix-publication, managed-publication-retention") (lean := "Hydra.Completion.ManagedRetention.reclaim_ready_iff, Hydra.Completion.ManagedRetention.reclaim_blocked, Hydra.Controller.ManagedPublication.checkOwner_iff, Hydra.Controller.ManagedPublication.nix_reclaim_iff, Hydra.Controller.ManagedPublication.nix_reclaim_distinct_namespace")
A declined retirement passes through unchanged. Reclamation returns `ready` for an owner exactly when retirement names it and the backend then acknowledges release of its exact reference. The Nix check accepts exactly a handle with the supplied bytes and the expected namespace, owner key and operation. Adding a space can preserve the decoded handle while changing the reference. Reclamation also requires a positive release decision.

Fix a request, generation and operation. Given a reference checked for one namespace, successful reclamation under another uses different reference bytes and records release under a different registry key. The proof compares the actual decimal namespace in the key. The filesystem must preserve distinct names.
:::

Physical collection and other consumers’ safety remain separate obligations.

:::theorem "managed-use-drain" (parent := "retained-publication-implementation") (uses := "managed-release-acknowledgment, sqlite-retention-authority") (lean := "Hydra.Completion.ManagedRetention.drain_iff_injOn, Hydra.Completion.ManagedRetention.reclaim_drained_iff")
Fix one reference and a roster of possible uses, including uncertain acquisitions that can receive an end marker. Each use names a consumer and operation. Subtract the ended names from the admitted names. Emptiness agrees with every admitted use having ended for every pair of subsets of this roster iff distinct uses have distinct names.

Suppose retirement accounts for exactly those active names at its effect and reports the exact owner ready iff the authority has fenced new uses and fresh commitments and no name remains active. With distinct names, reclamation returns that owner ready iff the fence holds, every admitted use has ended and the backend then acknowledges release. The caller must establish actual end of use. Withdrawing build demand alone cannot establish it.
:::

The SQLite fixture in `ManagedRetention.lean` admits two consumers of one reference. Ending the first use and replaying its end after restart leaves the second held. If the callers instead reuse one hold identifier, both see `held` and the first end permits retirement while the second caller still needs the reference. This negative case stops before physical release.

:::theorem "managed-nix-use" (parent := "retained-publication-implementation") (uses := "managed-nix-publication, managed-use-drain, retention-lock-calls, nix-store-replay") (lean := "Hydra.Controller.ManagedPublication.withNixUse, Hydra.Controller.ManagedPublication.withNixUse_checked")
A successful `withNixUse` checked the namespace, request, generation and operation against the canonical handle. It read that exact reference as the terminal success for the requested generation, acquired or recovered the named durable hold and observed the retained closure. The {bpref "retention-lock-calls"}[use guard] rechecked the binding and registered roots before running the callback under the shared lock for that key.

Preserve the original staging history that binds the operation to the winner. Use a distinct hold ID per independent use. A retry can repeat the callback. The caller must end the durable hold explicitly once all use stops, including after an error or lost reply. The shared lock covers the synchronous callback only. Keep the physical store and lock files stable and require every releaser to honor the lock.

In `ManagedRetention.lean`, a failed callback leaves its hold active. After retirement closes admission, a new ID fails and the original ID retries. Injecting a premature end during that retry makes SQLite report ready. Physical release still fails as busy. Private Nix collection preserves the output and both transitive dependencies during use. Retrying release after the callback allows collection of all three.

A replacement binding for the same owner cannot satisfy the earlier reference. When an omitted history still reports a held reference after physical release, a second pin keeps the path available. The callback cannot start on the released binding.
:::

:::theorem "managed-release-delay" (parent := "retained-publication-implementation") (uses := "managed-use-drain, fenced-retention") (lean := "Hydra.Completion.ManagedRetention.Ledger, Hydra.Completion.ManagedRetention.Ledger.Step, Hydra.Completion.ManagedRetention.Ledger.retire, Hydra.Completion.ManagedRetention.Ledger.ended_persists, Hydra.Completion.ManagedRetention.Ledger.after_close, Hydra.Completion.ManagedRetention.Ledger.ready_at_effect, Hydra.Completion.ManagedRetention.reclaim_at_effect, Hydra.RetentionRelease.kept_after_ready")
Project one history onto an immutable staged binding. The pending winner blocks retirement even before confirmation. Once settled or superseded, retirement closes admission even with active consumers. An inactive use with an end marker stays inactive through any finite sequence of steps. Given disjoint active and ended names at closure, the remaining active names are exactly those active at closure minus all names ended by the later observation.

Suppose reclamation returns ready and its actual retirement reply agrees with this decision for the selected history. Require modeled readiness separately in every other history that can use this binding. From those possibly different retirement points, supply each history’s finite sequence of steps up to the same release effect. The backend acknowledged the selected owner and reference. Every covered history is still closed and drained with no pending winner and unchanged acceptance.

At each affected observation, project the histories through that observation and require any use relying on the retired binding to have a pending winner or active hold somewhere among them. Readiness then excludes such reliance. Cover every promised use on an allowed route. At every observation require each other binding’s assigned selection to be jointly usable with its closure disjoint from the loss. Require the same of the retiring binding outside affected observations. Under those conditions the promises survive collection.
:::

The projection allows any open pending success, even before confirmation. It ignores unchanged retries and reads. Applying the result requires durable histories, faithful projection through the effect, and evidence that every modeled retirement actually took place before that effect. Exclude new aliases. Independent roots and promises still require separate accounting at collection.

:::theorem "managed-release-roster" (parent := "retained-publication-implementation") (uses := "managed-release-delay, managed-release-acknowledgment") (lean := "Hydra.Completion.ManagedRetention.reclaimTogether, Hydra.Completion.ManagedRetention.ReadyCalls, Hydra.Completion.ManagedRetention.reclaimTogether_ready_iff, Hydra.Completion.ManagedRetention.reclaimTogether_error_of_ready, Hydra.Completion.ManagedRetention.reclaimTogether_at_effect")
For a nonempty roster sharing one binding, coordinated reclamation returns ready iff every retirement in order reports the expected owner for that reference and the backend then acknowledges that exact release. The returned owner is the expected owner. Once all retirements agree, a call ends in error exactly when the backend returns that error in the same final state.

Cover every history capable of committing or admitting use with a roster entry. Match each retirement reply after its preceding calls to the corresponding ledger decision. Supply each ledger’s steps through the common release effect. An acknowledged release then leaves every covered history closed and drained at that effect, with no pending winner and unchanged acceptance since its retirement.
:::

Callers must authorize retirement in each history and prevent new aliases through release. An unknown reference, a pending commitment or an active hold stops the sequence. A different owner raises an error. Earlier fences can persist in each case. A lost reply can also follow physical release. Retry the same roster and binding.

:::theorem "sqlite-retention-release-plan" (parent := "retained-publication-implementation") (uses := "sqlite-retention-reopen, managed-release-roster") (lean := "Hydra.Completion.SQLiteManagedRetention.ReleasePlan, Hydra.Completion.SQLiteManagedRetention.ReleasePlan.canonical, Hydra.Completion.SQLiteManagedRetention.ReleasePlan.capture, Hydra.Completion.SQLiteManagedRetention.ReleasePlan.capture_exact, Hydra.Completion.SQLiteManagedRetention.ReleasePlan.Reopened, Hydra.Completion.SQLiteManagedRetention.ReleasePlan.reclaim, Hydra.Completion.SQLiteManagedRetention.ReleasePlan.reclaim_calls, Hydra.Completion.SQLiteManagedRetention.ReleasePlan.reclaim_after_reopen")
Successful capture preserves the exact owner, reference bytes and ordered nonempty list of distinct canonical history identities. Each returned retirement result comes from reopening the entire list in order and then calling coordinated reclamation on those authorities. Once the roster has reopened, the outcome and final state agree with that call even on error. In particular, a ready result requires every listed retirement to agree before the backend acknowledges release.
:::

Retain the plan independently across retries. Routes may change if each still leads to the corresponding enrolled history. Preserve the physical release capability and store, exclude writable copies and cover every history that can admit a use or complete the binding. The plan cannot establish that initial coverage or prevent an operator from supplying a different plan.

In `ManagedRetention.lean`, a missing or mismatched final route leaves the first history open to new holds. The local Nix fixture then uses three histories. A pending completion in the middle stops retirement after the first history closes. The last history can still admit another use. After completion, that use blocks release even after the original hold ends. Once both uses end, the fixture loses the physical release reply and retries with the saved plan. All three histories retain their terminal reference and refuse fresh holds. Another namespace still guards the path through Nix collection.

The negative control captures a valid plan omitting two of three independent SQLite histories sharing one registry binding and namespace. The listed history releases its last hold and reclaims the binding. After Nix collects the path, a second history still reports its hold and a third commits the collected reference using a confirmation obtained before release. Matching owner and reference bytes cannot establish agreement on retirement.

:::theorem "managed-release-retry" (parent := "retained-publication-implementation") (uses := "managed-release-acknowledgment, retention-lock-calls") (lean := "Hydra.Controller.ManagedPublication.MarkerCall, Hydra.Controller.ManagedPublication.nix_reclaim_retain")
Successful acknowledgement of reclamation and successful reinstall with the same reference bytes imply a successful marker operation and a missing-file observation at that exact release marker pathname. To exclude later reinstallation, order the observations across recovery and protect that pathname on the same filesystem, including through the receiving callback. Holder coordination and physical collection need separate evidence.
:::

In `ManagedRetention.lean`, a second hold protects a different root after the first reference is marked ready for release. That root reaches the first object through an intermediate path. Nix reports all three paths live after releasing the original and duplicate direct pins. Collection removes all three after the second hold ends and preserves both terminal references. The fixture covers one ordering in a local store. {bpref "retention-release-authority-refinement"}[The deployment obligation] quantifies over other holders and collection orders.

The fixture then replaces the drained registry and opens an independent SQLite history. The directory, destination, namespace, dispatch and artifact match, but the new binding has a distinct identity. The old history still reports readiness. Its delayed release fails against the new binding, which survives collection under its own hold.

:::theorem "managed-release-peer-guard" (parent := "retained-publication-implementation") (uses := "managed-release-acknowledgment, retention-lock-calls, retention-release-selector") (lean := "Hydra.Controller.ManagedPublication.RootReport, Hydra.Controller.ManagedPublication.nix_reclaim_guard")
Open one local registry and release capability. Fix the same request, generation and operation in two different namespaces. Suppose managed reclamation returns ready in the first namespace and the next call successfully guards one output under the second namespace’s checked reference.

The first retirement and recorded release concern different reference bytes and a different key from the guarded binding. Under the registry lock, the second guard checks the binding and its release marker. The guard observes a symlink at that binding’s first root name. The configured store’s `--query --roots` command succeeds and reports that exact link pointing to the selected path. The callback runs from the resulting state before unlock.

To infer protection during collection, require faithful root reports and collection, stable store and link identities, and exclusion of conflicting changes through the callback. The caller still needs permission to end the first hold and coordination across all histories sharing its binding.
:::

In `ManagedRetention.lean`, two SQLite histories hold the same artifact in namespaces `10` and `11`. After the first hold ends, namespace `11` cannot release the reference for `10`. Reclamation through `10` succeeds. The guard for `11` runs Nix GC and checks the path remains valid. The original guard refuses its callback despite that live path. Nix collects the artifact after the second pin is released.

## Handing a named result to another store
%%%
tag := "named-result-handoff"
%%%

After {ref "named-retention-deployment"}[worker retention], operators can arrange {ref "named-receipt-deployment"}[manual import] or provision one order at both endpoints for {ref "named-delivery-deployment"}[automated transfer]. The {ref "scheduled-niks3-checks"}[niks3 fixture] exercises both {ref "named-result-handoff"}[handoff] routes and {ref "scheduled-receiver-checks"}[receiver checks].

:::theorem "named-retired-recovery" (parent := "retained-publication-implementation") (uses := "headless-named-realization-consumer, managed-nix-result-recovery") (lean := "Hydra.Controller.NamedRetention.Target, Hydra.Controller.NamedRetention.Target.handle, Hydra.Controller.NamedRetention.Retired, Hydra.Controller.NamedRetention.readRetired, Hydra.Controller.NamedRetention.readRetired_source, Hydra.Controller.NamedRetention.Checked, Hydra.Controller.NamedRetention.checkRetired, Hydra.Controller.NamedRetention.checkRetired_iff, Hydra.Controller.NamedRetention.selection, Hydra.Controller.NamedRetention.selection_recovery")
Before retention or order issuance, a successful selection reads the terminal assignment, exact grant receipt, retired launch and managed drain record. The local reader obtains the assignment from the terminal decision and checks it against the grant. It pins the execution ledger before recovering the result for that exact handle and occurrence.

Given an independent target, the executor check compares reservation family, history, worker scope, proposal, assignment and the boundary's execution identity. The proposal includes the expected predecessor. Changing just that field preserves the execution handle. `NamedRetention.lean` challenges the check after reopening the boundary and also rejects a replay with retirement missing.

The ledger and launch journal must preserve one protected history across these reads. The public record carries the drain evidence unchanged. The equality check cannot authenticate those bytes. A remote deployment still needs an authenticated authority read bound to the request, a protected executor and a way to preserve the original retention binding. The direct {bpref "named-authority-exchange"}[authority exchange] does not serve managed claims.
:::

:::definition "named-worker-retention" (parent := "retained-publication-implementation") (uses := "named-retired-recovery, nix-retention-registry") (lean := "Hydra.Completion.ResourceReservedSQLite.recordedGrant, Hydra.Controller.NamedRetention.retain")
`--retain-named` checks the winning SQLite grant, successful assignment and retired, quiescent claim. The original trusted boundary recovers the joined result. The worker checks the selection and live closure, then binds an indirect root to history, request and generation. Retry may pin the reference.

By default, GC may run before retention. Local retention leaves charges, web status and remote stores unchanged.
:::

:::definition "named-output-handover" (parent := "retained-publication-implementation") (uses := "named-worker-retention, managed-local-nix-execution") (lean := "Hydra.Agent.NixExecutionBoundary.OutputRoot.reserve, Hydra.Agent.NixExecutionBoundary.OutputRoot.check, Hydra.Agent.NixExecutionBoundary.OutputRoot.present, Hydra.Agent.NixExecutionBoundary.OutputRoot.release, Hydra.Store.Retention.Registry.withRetained, Hydra.Store.Retention.Registry.observeReference, Hydra.Controller.NamedRetention.retain")
Set `managedNix.retentionDirectory` to the absolute registry path. After admission and derivation inspection, the executor reserves a fresh directory per occurrence under the execution boundary. Success requires Nix to register the selected `--out-link` for the learned path. Recovery must match the recorded protection mode.

Protection starts at provisional registration. Keep one controlled registry history and store per boundary. Preserve ledger, boundary, directories and exclusive links. Nix must honor roots. Uncertain builds may leave links. A later first NAR check cannot detect earlier replacement. Storage loss remains possible.
:::

:::theorem "named-output-handover-calls" (parent := "retained-publication-implementation") (uses := "named-output-handover, nix-publication-capture, retention-lock-calls") (lean := "Hydra.Controller.NamedRetention.retain_handover")
A successful protected `--retain-named` call captures the selected output and checks its provisional root. If the root is present, the worker installs or resumes retention. Under the registry lock it checks the binding and registered roots, verifies the ledger and requests release for that occurrence, output name and path. Concurrent removal can make release a no-op.

If the provisional link is absent, the worker must observe an active binding that matches the captured root and any supplied reference. A manifest alone is insufficient. Both paths verify the ledger again before returning. Interruption can leave both roots in place.
:::

:::theorem "named-original-handover" (parent := "retained-publication-implementation") (uses := "named-output-handover-calls") (lean := "Hydra.Controller.NamedRetention.Handover, Hydra.Controller.NamedRetention.OriginalSelection, Hydra.Controller.NamedRetention.OriginalCapture, Hydra.Controller.NamedRetention.retainOriginal_handover, Hydra.Controller.NamedRetention.retainOriginal_capture_error, Hydra.Controller.NamedRetention.retainOriginal_mismatch, Hydra.Controller.NamedRetention.retainOriginal_unprotected")
Supply the authenticated retired occurrence, winning proposal and terminal artifact. The reader must check the original ledger and execution identity. After looking up the reference, the issuer requests that identity and dispatch, checks the single selected output against the descriptor and registry, and captures it at the worker store. An unavailable capture returns its error. A different path, NAR hash or size fails at the end of capture. These failures precede the ledger recheck, retention installation and provisional release. The lookup and capture can themselves perform I/O.

With the provisional root present, the worker ensures retention or resumes the matching reference before requesting provisional release under the registry guard. With it absent, an empty second lookup fails. Success then requires a live retained observation matching the root and any reference seen initially. Both routes check the ledger again before returning. A later error can follow removal. These calls require a continuous protected store and registry, effective exclusion and faithful Nix root handling.
:::

:::definition "named-receipt-recovery" (parent := "retained-publication-implementation") (uses := "named-worker-retention, nix-retention-registry, nix-publication-capture") (lean := "Hydra.Store.PublicationEvidence.checkAdvertisement, Hydra.Store.NamedReceipt.encode, Hydra.Store.NamedReceipt.decode, Hydra.Store.NamedReceipt.Claim.key, Hydra.Store.NamedReceipt.Claim.destination, Hydra.Store.NamedReceipt.receive, Hydra.Store.NamedReceipt.observe")
Authenticate the full worker receipt and pin its reference to ledger, request and generation. The reference alone conveys no authenticity. The receiver checks reference, selected artifact and closure. Its key derives from the worker key and its destination from the worker reference.

* *New or pending binding.* `--receive-named` checks cache metadata against the receipt and Nix trust without reading archives. After copying, it verifies local trust, bytes and direct references before retention. Local reuse can mask a missing archive. Failure may leave unrooted paths.
* *Active binding.* A matching retry can recover offline from the same registry and store.
* *Missing root.* Another receive can repair a pending binding. Release or disappearance between lookup and observation fails the call.

`--observe-received` checks active local retention using the receiving reference and original evidence. It never contacts the cache or repairs roots. Both commands preserve job completion and worker protection.
:::

:::theorem "named-receipt-handoff" (parent := "retained-publication-implementation") (uses := "receipt-handoff-session, named-receipt-recovery") (lean := "Hydra.Store.NamedReceipt.Handoff.request, Hydra.Store.NamedReceipt.Handoff.answer, Hydra.Store.NamedReceipt.Handoff.Corresponds, Hydra.Store.NamedReceipt.Handoff.receive_returns, Hydra.Store.NamedReceipt.Handoff.observe_returns, Hydra.Store.NamedReceipt.Handoff.other_source")
Successful receive and observe calls admit a projected acknowledgment and legal caller trace. The subject fixes source operation, worker reference, receiving directory, roots and closure lookups. A different worker reference fails even for identical content. Observe requires byte equality of the receiving reference.

Authenticate the receipt and select the receiver independently. Hosts can share a directory name. History, request and generation identify neither output name, assignment nor delivery attempt. {bpref "receipt-handoff-retry"}[Retry] assumes binding persistence. Physical delivery, freshness and future availability remain open.
:::

:::theorem "saved-receipt-recheck" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff") (lean := "Hydra.Store.NamedReceipt.Handoff.matchesReport, Hydra.Store.NamedReceipt.Handoff.Saved, Hydra.Store.NamedReceipt.Handoff.checkSaved, Hydra.Store.NamedReceipt.Handoff.Saved.ack, Hydra.Store.NamedReceipt.Handoff.Saved.corresponds, Hydra.Store.NamedReceipt.Handoff.recheck, Hydra.Store.NamedReceipt.Handoff.recheck_returns")
`hydra-worker --recheck-received DIRECTORY RECEIPT.json SOURCE_REFERENCE SAVED.json` checks the saved closure and canonical receiving reference against trusted evidence, then observes locally. Success admits both exchanges with one receiving reference. The live reply carries its own tag.

Replacing a registry at the same directory can preserve the saved check while breaking observation. Changing a nonempty tag can preserve the binding. Callers establish prior occurrence and provenance, choose receiver and transfer source, transport evidence and persist reports.
:::

:::theorem "named-receipt-active-retry" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff, publication-capture-calls") (lean := "Hydra.Store.NamedReceipt.Handoff.Tagged, Hydra.Store.NamedReceipt.Handoff.active_capture, Hydra.Store.NamedReceipt.Handoff.observe_active, Hydra.Store.NamedReceipt.Handoff.receive_retry, Hydra.Store.NamedReceipt.Handoff.receive_released, Hydra.Store.NamedReceipt.Handoff.observe_inactive")
After a lost receive reply, retry the same authenticated claim and registry. If the reference decodes to its handle and retry generates a tag, finds the reference and observes exact active retention, it returns that reference and retry tag for any transfer source. The reply fits the projection and caller session.

Successful observe matches history and reads active retention with its own tag. Both operations capture against the recorded table. Tags can repeat. Deployment establishes coherence and call correlation.

Lookup and observation lock separately. Observed release ends either call with an inactive error before transfer. Observe also rejects pending or missing bindings. A pending receive may copy before installation detects release. An earlier success can arrive after release.
:::

:::theorem "named-recheck-recovery" (parent := "retained-publication-implementation") (uses := "saved-receipt-recheck, named-receipt-active-retry, nix-publication-recovery") (lean := "Hydra.Store.NamedReceipt.Handoff.recheck_recovery_iff")
A successful local recheck matches the binding, generates the reply tag and reads active retention with that tag. Compare an earlier confirmation for the same worker claim. The recovery check at the new tag passes exactly when the saved reference matches the earlier one and the registry matches the earlier logical destination, store directory and store selector. The two confirmations already agree on the selected root and closure metadata.
:::

Changing only the earlier capture’s store selector leaves the saved report unchanged but can invalidate recovery. Preserve the original receiving scope independently. With an earlier destination check, {bpref "nix-publication-recovery"}[recovery] restores that check at the new tag.

Authenticate the earlier exchange and receiver. A local return cannot establish delivery. Tags can repeat and give no clock bound. Establish capture coherence for use at that observation and continuous protection for any promised interval.

:::theorem "named-recheck-source-release" (parent := "retained-publication-implementation") (uses := "saved-receipt-recheck, named-receipt-active-retry, retention-lock-calls") (lean := "Hydra.Store.Retention.GuardedBy, Hydra.Store.NamedReceipt.Handoff.recheck_release")
Recheck the saved acknowledgement against the supplied claim. Then guard the receiving reference while asking the source authority to release that claim’s source reference. Success gives one exact receiving reference, its verified capture, and a successful source release call within the receiving guard. The successful release can be a replay.

Authenticate the entire worker report. Combining a genuine source reference for A with B’s closure can confirm B and release A. The authentic A report rejects the mismatched acknowledgement. Replacement must preserve authority, and source release requires the consent of any other holders. Later use requires continuing receiver protection.
:::

## Delivering one retained output

:::definition "named-delivery-controller" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff") (lean := "Hydra.Controller.NamedDelivery.Order, Hydra.Controller.NamedDelivery.Order.check, Hydra.Controller.NamedDelivery.prepare, Hydra.Controller.NamedDelivery.perform, Hydra.Controller.NamedDelivery.Request.accept, Hydra.Controller.NamedDelivery.Session.send, Hydra.Controller.NamedDelivery.Session.run, Hydra.Controller.NamedDelivery.deliver")
The issuer must authenticate the link from worker report to job, output and winning assignment. Identical contents can serve two outputs. A worker key fixes only history, request and generation. The controller checks the source reference and any known path. Floating outputs require issuer evidence.

Without a reference, only a matching probe reply requesting publication permits upload. Installation follows successful publication. With a reference, observe only. Refusal ends the attempt. Lost replies leave effects uncertain. Retry the original order and report.
:::

:::definition "named-delivery-handler" (parent := "retained-publication-implementation") (uses := "named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.Grpc.handler, Hydra.Controller.NamedDelivery.Grpc.handle, Hydra.Controller.NamedDelivery.Grpc.client")
The `HydraDeliveryRpc.NamedDelivery.Grpc` adapter implements the `Call` interface from `control/delivery/api`. The receiver checks the request before invoking the callback. If the reply exceeds the limit, the handler returns `resourceExhausted`. The caller still needs to check whether installation took effect.
:::

:::theorem "named-delivery-echo" (parent := "retained-publication-implementation") (uses := "named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.Grpc.decodeReply_exact")
Decoder acceptance implies canonical answer bytes and a successful controller check against the exact request. Two assignments can share an artifact and a reused nonce. The full echo rejects a changed descriptor even then.

Replay against the original request passes under the same byte limit. A peer can echo a new challenge with an old report. Deployment must supply a fresh challenge, a trusted channel and independent evidence of the receiver’s observation.
:::

:::definition "named-delivery-registration" (parent := "retained-publication-implementation") (uses := "web-named-queue, named-report-checkpoint, named-queue-pin-observation") (lean := "Hydra.Controller.NamedDelivery.SQLite.Registration.read, Hydra.Controller.DurableQueue.SQLiteSelection.Selection, Hydra.Controller.DurableQueue.SQLiteSelection.read, Hydra.Controller.SQLiteJobsetRunRegistry.lookupExisting")
The SQLite issuer reads a checked selection from the queue adapter. The adapter resolves the existing project, jobset and trigger without provisioning registry state. It checks the invocation and selects one intent by job segments and output. It requires a pinned source, matching history, worker scope and limits, and one evaluation grant matching an enrolled alternative. The producer must use the registered attempt.

The first checkpointed answer for that name must be positive at the cited ordinal with exactly one selected output entry. Reconstructed evidence from grant, answer and retained policy must match the registration bytewise, including worker offers. Later reports cannot substitute. Retry early registrations after checkpoint advancement. No evaluator seal is required.

Separate reads assume protected, unforked histories and faithful checkpoints. Offers still need a winning result.
:::

:::theorem "named-delivery-worker-read" (parent := "retained-publication-implementation") (uses := "named-worker-retention, named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.SQLite.Worker.read_winner")
Ledger checks bracket a scoped terminal dispatch lookup, managed selection for the exact original proposal and winning assignment, and live observation of the supplied reference. Success gives the selected path under its history, request and generation. The hold may have ended.

Another generation’s live reference fails even for identical bytes. Replacement grants can support retention. Scheduled issuance requires an original offer without a predecessor.

Assume faithful SQLite, launch and registry histories, trusted transcript interpretation and a coherent store. Authenticating the original receipt, checking its citation and preserving protection require separate evidence.
:::

:::theorem "named-delivery-attribution" (parent := "retained-publication-implementation") (uses := "named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.Issue.Offer, Hydra.Controller.NamedDelivery.Issue.Citation, Hydra.Controller.NamedDelivery.Issue.Winner, Hydra.Controller.NamedDelivery.Issue.Target, Hydra.Controller.NamedDelivery.Issue.assemble, Hydra.Controller.NamedDelivery.Issue.attributed")
Assembly requires the cited segments and output. Citation and winner agree on history, scope, request and generation. One registered offer contains the winning operation, claimant and entire descriptor. Launch and joined result match the cited derivation, output and any known path. The actual path matches the retained root.

For floating `out`, the {bpref "named-delivery-controller"}[order check] can accept a `dev` descriptor. Assembly rejects it even if both offer and winner agree. The order preserves target and original report. Live evidence matches reference, root and all closure entries. Tags may differ.

Readers must establish run provenance, successful dispatch and worker observation. Only the winner supplies the assignment. Protect inputs and issuance record.
:::

:::theorem "direct-named-delivery" (parent := "retained-publication-implementation") (uses := "build-ingress-local-representation, named-delivery-attribution, named-delivery-session") (lean := "Hydra.Controller.NamedDelivery.Direct.Selection, Hydra.Controller.NamedDelivery.Direct.Matches, Hydra.Controller.NamedDelivery.Direct.issue, Hydra.Controller.NamedDelivery.Direct.issue_matches, Hydra.Controller.NamedDelivery.Direct.Entry, Hydra.Controller.NamedDelivery.Direct.observe")
Direct issuance checks the saved registration identity, key, build and expected path against the frozen offers, winning assignment and original worker receipt. A caller can construct the expectation record, so its provenance requires separate evidence. Observation checks a retained first confirmation and the pinned authority and directory before checking current availability. The caller binds the call to that authenticated receiver. The worker’s `--issue-direct` command rereads the protected registration and checks the winning assignment and managed worker receipt before exporting a named delivery order. Its saved event supports retry after a lost export. The `--deliver-named` command performs delivery. The opt-in Niks3 VM passed at `64e03784`. It submits a fresh approval over gRPC, stages signed inputs, and publishes the selected output to a cold receiver. It recovers the first confirmation with the worker and both caches stopped. The receiver retains the closure after controller shutdown and collection. The worker runs on the controller’s guest in this fixture. That result covers colocated execution only.
:::

:::definition "direct-named-delivery-issuance" (parent := "retained-publication-implementation") (uses := "direct-named-delivery") (lean := "Hydra.Controller.NamedDelivery.Direct.Request, Hydra.Controller.NamedDelivery.Direct.Readers, Hydra.Controller.NamedDelivery.Direct.run, Hydra.Controller.NamedDelivery.SQLite.Direct.registration")
Configured readers supply the protected registration and winning worker result. Issuance checks the scope, operation and assignment. It saves the registration evidence and original worker observation before writing the order. Retry rereads both sources and checks agreement with the saved order before repairing an absent export. A lock protects the output path against simultaneous scheduled and direct issuance by cooperating writers.

The SQLite reader requires a currently approved target and retrieves its frozen offers. The workflow’s readers are an interface. The protected evidence, atomic file operations and live source retention remain premises of the installed command.
:::

:::theorem "direct-sender-publication" (parent := "retained-publication-implementation") (uses := "direct-named-delivery-issuance, named-sender-delivery, named-delivery-attribution, nix-store-replay, artifact-publication") (lean := "Hydra.Controller.NamedDelivery.Direct.Saved, Hydra.Controller.NamedDelivery.Direct.Export, Hydra.Controller.NamedDelivery.Direct.first_export, Hydra.Controller.NamedDelivery.Direct.Export.assembled, Hydra.Controller.NamedDelivery.Issue.Confirmation.first_reference, Hydra.Controller.NamedDelivery.direct_sender")
Consider the original successful `--issue-direct` call that found no `ORDER.direct`. The registration read for the scoped token and key precedes the worker read. The winning offer belongs to the frozen set. Its operation, the winning assignment and the output path match the approved registration. The issuer saves the request, registration evidence, winner and order together before exporting the order. A retry that finds an existing binding still needs this original history.

Authenticate both readers and the approved build. Protect that writer’s files and the ACK history and identify the sender’s actual read with this export, including after repair. Require the same resolved order path and order, with no scheduled issuance selected. A successful `--deliver-named` then checks the returned report against the first receiving reference. An unconfirmed delivery saves its first report. A confirmed one uses Observe.

Pair the confirming request and reply bytes with the authorized handler for that order at the same payload limit. The {bpref "named-sender-delivery"}[sender check] identifies the decoded request even if the worker receipt’s JSON object tree changes shape. The receiving capture at the requested directory and checked destination agrees with the worker’s root and full table. Interpret the final recursive query and verification together. At that observation, direct publication holds exactly when an allowed realization supplies that root for the approved derivation and output.

In `NamedDeliveryGrpc.lean`, two synthetic registrations change only the token. Their direct bindings differ but their exported orders and initial ACKs are byte-identical. The second registration cannot repair the first order. Repeating delivery after repair observes the original reference without changing the ACK. The sender reads no direct binding and creates no scheduled publication companion in this test.
:::

:::definition "remote-direct-retention" (parent := "retained-publication-implementation") (uses := "direct-named-delivery-issuance, managed-authority-execution, named-worker-retention") (lean := "Hydra.Controller.NamedRetention.retainRemote, Hydra.Controller.NamedDelivery.SQLite.Direct.approvedBuild")
The {ref "remote-managed-headless"}[remote worker] checks the winning grant against its own execution identity, pins the ledger, recovers the protected joined output and hands the provisional root to the local registry. The trusted authority supplies the successful original grant and recorded quiescence. It checks the caller’s original build against the current approval and frozen registration, including eligible offers. Decoding a saved build alone confers no approval.

The operator pins the receiver and directory on both hosts. A different request for identical bytes has a different retention key. Replaying that reference cannot establish protection for the selected grant. Receipt and registration provenance, route authentication, continuity of the executor journal and durable receiving protection remain deployment obligations. A successful ingress decision says nothing about present availability.
:::

:::definition "named-delivery-issuance" (parent := "retained-publication-implementation") (uses := "named-delivery-attribution, named-delivery-registration, named-delivery-worker-read") (lean := "Hydra.Controller.NamedDelivery.Issuance.Selection, Hydra.Controller.NamedDelivery.Issuance.Request, Hydra.Controller.NamedDelivery.Issuance.Record, Hydra.Controller.NamedDelivery.Issuance.Stored, Hydra.Controller.NamedDelivery.Issuance.Readers, Hydra.Controller.NamedDelivery.Issuance.run")
Under a local lock, `hydra-worker --issue-named` checks registration and worker evidence and saves the request, citation, report reference and assembled order in `ORDER.issuance` before export. New records include the complete registered launch JSON and the winning dispatch with the actual worker observation. A retry checks the saved launch when present and preserves the original observation.

`hydra-worker --resume-named CONFIG REGISTRY ORDER` reads the original request and receipt from that record. Both commands recheck registration, winning assignment and live retention. A fresh tag may validate the original receipt. An agreeing retry restores a missing export.

Preserve protected histories, exclusive paths, cooperating writers, atomic rename and the first record. Operator authentication and delivery remain separate.
:::

:::theorem "named-delivery-issuance-replay" (parent := "retained-publication-implementation") (uses := "named-delivery-issuance") (lean := "Hydra.Controller.NamedDelivery.Issuance.replay, Hydra.Controller.NamedDelivery.Issuance.replay_iff")
The replay check returns the saved order exactly when the full request agrees and comparisons of citation, evidence and order pass. A different invocation fails even with identical bytes. The {bpref "issued-delivery-report"}[same order] can represent distinct segmented names.
:::

:::theorem "issued-delivery-report" (parent := "retained-publication-implementation") (uses := "named-delivery-attribution, named-delivery-confirmation, named-delivery-session") (lean := "Hydra.Controller.NamedDelivery.Issue.delivered_report, Hydra.Controller.NamedDelivery.Issue.pinned_retry, Hydra.Controller.NamedDelivery.Issue.substitute_job")
For an assembled order, a successful {bpref "named-delivery-session"}[delivery] returns a report matching the worker’s observation at issuance on the resolved path and every closure entry. The path agrees with any cited path. The order accepts the receiving reference.

A successful retry pinned to that reference matches the same reference and closure even if the tag changes. Without a pin another reference may pass. A trusted receiver must establish current possession because a matching reply can contain an old report.

Replacing `a.b` in both job fields by segments `a`, `b` leaves the assembled order unchanged. The protected citation distinguishes them.
:::

:::theorem "named-receiver-probe" (parent := "retained-publication-implementation") (uses := "named-receipt-active-retry, saved-receipt-recheck") (lean := "Hydra.Store.NamedReceipt.Handoff.Bound, Hydra.Store.NamedReceipt.Handoff.checkBound, Hydra.Store.NamedReceipt.Receiver.checkReport, Hydra.Store.NamedReceipt.Receiver.probe, Hydra.Store.NamedReceipt.Receiver.probe_returns, Hydra.Store.NamedReceipt.Receiver.openCall, Hydra.Store.NamedReceipt.Receiver.openCallWith_probe_record")
A successful probe can request publication only without a supplied reference. Every positive report encodes a local observation honoring any pin. If the reference matches a historical record but the root is missing, observation fails. This failure cannot authorize upload. Failure or refusal proves neither absence nor release.

For a provisioned receiver, a probe returning a request for upload or a confirmation read the delivery record for the checked key. Its text matches the encoding of the provisioned order and parsed report. Requesting upload requires the report to pass the JSON null test. When the saved report fails the JSON null test, the only successful answer is a confirmation. The saved and returned reports validate the same receiving reference. The receiver observes that reference and captures the selected root and retained closure again.

Consider replacing a registry at the same directory after reply loss. Restoring the delivery record alone pins the old reference even if the replacement holds identical output bytes under a new reference. Ignoring that pin could authorize another upload or confirm the wrong binding. Recovery depends on protecting the order record and registry together. This check neither authorizes source release nor ensures availability after capture.
:::

:::theorem "named-receiver-observe" (parent := "retained-publication-implementation") (uses := "named-receiver-probe, named-receipt-handoff") (lean := "Hydra.Store.NamedReceipt.Receiver.openCallWith_observe, Hydra.Store.NamedReceipt.Receiver.openCall_observe")
A provisioned receiver confirming an Observe for a pinned reference checks the exact provisioned order and emits the fresh, recursively captured closure for that reference. An existing saved confirmation still requires this capture. Release and collection can occur after capture and before the caller receives the reply.
:::

:::theorem "named-delivery-unary-observation" (parent := "retained-publication-implementation") (uses := "named-delivery-handler, named-delivery-echo, named-receiver-observe, managed-retained-read") (lean := "Hydra.Controller.NamedDelivery.Grpc.handle_observe")
Suppose the {bpref "named-delivery-handler"}[unary handler] uses the callback opened for one order and registry. It decodes an Observe request with a pinned reference. The client decodes the successful response as a confirmation under the same byte limit. Its copy of the order can represent JSON objects with a different tree shape.

The handler called the provisioned receiver, which compared the order and observed that reference. The response bytes encode both the accepted confirmation and the actual callback answer. The two reports pass the JSON comparison. The callback encoded a {bpref "managed-retained-read"}[verified read] with the selected root and matching metadata at every address. This holds for any provisioned transfer action.

A caller must still pair the request and response with that handler invocation over an authenticated channel. Re-encoding a saved report with a fresh challenge can pass the decoder alone. Preserve the order history and registry identity and justify store acceptance at the observed view. Protection after the read is a separate obligation.
:::

:::theorem "named-receiver-source" (parent := "retained-publication-implementation") (uses := "named-receiver-observe, issued-delivery-report, named-delivery-issuance-replay, named-delivery-unary-observation, scheduled-worker-result, reserved-display-capture") (lean := "Hydra.Store.NamedReceipt.Receiver.openCallWith_same_source")
This receiver adapter names its registry destination by prefixing the canonical worker reference with `received:`. Two orders opened against the same registry must therefore have the same source reference, even with different transfer implementations. One host can serve several registry destinations. Separate confirmations there cannot by themselves supply the common observation required by a {bpref "reserved-display-capture"}[reserved display].

The {bpref "scheduled-worker-result"}[scheduled reader] can show a worker path with no publication. Linking it to a delivery requires a protected record of the original issuance for that trigger, invocation, segmented job and output, the cited report and the winning dispatch. The {bpref "issued-delivery-report"}[job substitution] leaves the order unchanged. A current publication read would also need the pinned receiving reference and a fresh {bpref "named-delivery-unary-observation"}[authenticated observation] at the intended receiver.
:::

:::theorem "retention-lock-calls" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff, nix-retention-registry") (lean := "Hydra.Store.Retention.Registry.withRetained_guarded, Hydra.Store.Retention.Registry.withUse, Hydra.Store.Retention.UsedBy, Hydra.Store.Retention.Registry.withUse_checked, Hydra.Store.Retention.UsedBy.map, Hydra.Store.Retention.Idle, Hydra.Store.Retention.RecordedRelease, Hydra.Store.Retention.ReleaseAuthority.release_recorded")
A successful retained handoff acquires the registry lock, checks the exact binding, release marker and roots, runs the callback and unlocks. A release returning true first matches the handle, store selector and logical store directory against the binding read under lock. It obtains and releases an exclusive lock on the key’s use file without waiting, then reads or writes its marker and visits the registered names before unlocking the registry.

A successful `withUse` acquires a shared lock on that file inside the exact handoff. It unlocks the registry before invoking the action, then releases the shared lock. Other keys can progress during the action. Every retirement path checks for exclusive access under the registry lock, which continues to exclude new uses through retirement. An active use blocks retirement before any marker write. Ordinary release raises an error and opportunistic cleanup reports busy.

This requires advisory locks that conflict across independent opens, including in one process. Protect the directory and preserve each lock file at the same inode without aliases. Give senders and releasers access to create and open the per-key `.use` files. Drain old publishers and replace all older releasers before relying on this protocol.
:::

:::theorem "retention-derivation-input" (parent := "retained-publication-implementation") (uses := "retention-lock-calls") (lean := "Hydra.Store.Retention.Registry.rootCommand, Hydra.Store.Retention.Registry.derivation_command, Hydra.Store.Retention.ReleaseAuthority.releaseAttached, Hydra.Store.Retention.AttachedAtRelease, Hydra.Store.Retention.ReleaseAuthority.releaseAttached_recorded, Hydra.Store.Retention.ReleaseAuthority.tryReleaseAttached, Hydra.Store.Retention.RegistryBusy, Hydra.Store.Retention.ReleaseAuthority.tryReleaseAttached_busy, Hydra.Store.Retention.AttachedCleanup, Hydra.Store.Retention.ReleaseAuthority.tryReleaseAttached_recorded")
For a captured `.drv` path the root command selects the bare store path in the configured store, with substitution and builders disabled. The stock Nix interpretation of that path matters. Asking `nix-store --realise` for a derivation would request its outputs before launch authorization. In the isolated store test an unbuildable derivation and its input survive collection while the output remains absent. Both disappear after release and collection.

A positive attached release requires the exact attachment at the locked binding read and the usual release trace. For a protected key that is never reassigned in a stable registry directory, the authority can try cleanup by key and attachment under one exclusive lock. A failed lock attempt returns busy before the binding read. A successful cleanup has checked the stored selector and attachment, retired the roots and unlocked. Explicit release by handle still waits for the lock. The authority holder must establish when that use has ended and guard access to unrestricted release.
:::

:::theorem "retention-release-selector" (parent := "retained-publication-implementation") (uses := "retention-lock-calls") (lean := "Hydra.Store.Retention.ReleaseAuthority.Provisioned, Hydra.Store.Retention.openLocal_release, Hydra.Store.Retention.SelectorConflict, Hydra.Store.Retention.ReleaseAuthority.release_conflict")
Opening a local registry provisions the release authority with that registry’s client and namespace. Suppose the handle check and lock acquisition succeed, the binding and any attachment decode, and the stored selector differs from the client’s selector. With successful unlock immediately after the read, release raises a registry conflict before checking the marker or retiring roots. Other mismatches can raise the same error.

Selectors compare as strings. Preserving the physical store and protecting the binding file remain deployment obligations.
:::

:::theorem "retention-release-replay" (parent := "retained-publication-implementation") (uses := "retention-lock-calls") (lean := "Hydra.Store.Retention.ReleaseAuthority.release_true_iff, Hydra.Store.Retention.ReadReleased, Hydra.Store.Retention.Registry.observeReference_released, Hydra.Store.Retention.Registry.resumeReference_released")
Release returns true exactly for the {bpref "retention-lock-calls"}[locked release trace]. After matching the binding and confirming exclusive access to its use file, it either writes a new marker or finds an existing one. Both branches must complete retirement of every root name and unlock. A marker may survive an interruption before retirement finishes.

For a fresh observation or resume, suppose the reference decodes, the handle check and lock acquisition succeed, the exact binding and marker are found and the lock is released immediately after the marker read. Both operations return `released`, regardless of the observation tag or expected roots. The calls skip the root check and installation. The deployment must preserve the registry and its marker between calls.
:::

:::theorem "unmatched-retention-release" (parent := "retained-publication-implementation") (uses := "retention-lock-calls") (lean := "Hydra.Store.Retention.UnmatchedRelease, Hydra.Store.Retention.ReleaseAuthority.release_false_iff")
Release returns false exactly when the handle check and lock acquisition succeed, the binding read finds no entry or a different handle, and unlock succeeds immediately after that read. This branch skips both the release marker and root retirement. Matching content cannot substitute for the binding identity. IO errors remain separate.
:::

`lean-tests/storage/StoreRetention.lean` compares two source handoffs in one private store. With a stable registry, a second exclusive lock fails during handoff. The receiver protects the path through collection after source release.

During the next handoff a concurrent task moves the registry directory and opens another at the same path. The new registry binds the same key and closure, refuses the displaced handle for release and handoff, then releases its own binding while the old lock remains held. The source is still live. The original callback releases it and returns successfully, but the displaced handle is missing and collection invalidates the path. Keep the lock and root namespace stable across the handoff and maintain protection through the promised lifetime.

`--serve-named-receiver` binds one order per receiving key before serving. Existing bindings require the corresponding order record. Saving the first confirmation before reply lets a later probe observe the same reference after reply loss.

:::theorem "named-receiver-verified-transfer" (parent := "retained-publication-implementation") (uses := "named-receiver-probe, named-receipt-handoff, retention-lock-calls") (lean := "Hydra.Store.NamedReceipt.Transfer, Hydra.Store.NamedReceipt.cacheTransfer, Hydra.Store.NamedReceipt.Receiver.cacheTransfer_iff, Hydra.Store.NamedReceipt.Receiver.openCallWith_install, Hydra.Store.NamedReceipt.Receiver.openCallWith_difference")
On an installation miss, the receiver calls the provisioned transfer action with the checked root and expected closure. After a successful transfer, it verifies the receiving store, including paths already present, before checking order, reference and retention. An existing live receipt can supply confirmation without transfer. The cache implementation verifies the advertisement before copying.

Hold the order, registry, request and input IO world fixed. Changing the route can affect a result, including an error, only for a checked installation after a local miss. Both transfer actions then take the same worker reference, tag, store directory, root and metadata.

The action has no registry or release capability in its arguments. It is trusted adapter IO. Continued availability after the receiver’s observation requires retention through the caller’s use.
:::

:::theorem "named-cache-installation" (parent := "retained-publication-implementation") (uses := "named-receiver-graph, retained-selection-transfer, publication-capture-calls") (lean := "Hydra.Store.PublicationEvidence.checkAdvertisement_calls, Hydra.Store.NamedReceipt.Receiver.CacheInstallation, Hydra.Store.NamedReceipt.Receiver.openCall_install, Hydra.Store.NamedReceipt.Receiver.openCall_graph")
A confirmed installation through the configured cache receiver follows one of two paths.

* A local hit supplies a {bpref "named-receiver-confirmation"}[receiving confirmation] directly.
* After a miss the cache client reads the recursive advertisement and submits every advertised path to `store verify --no-contents --stdin`. It requests a copy of the selected root. At the receiver two recursive queries bracket `store verify --stdin` over all paths in the worker claim. The advertisement and both queries describe the same NAR identities and direct reference sets as that claim. These calls establish a staged candidate. A concurrent installer can supply the eventual pin.

In both cases the returned report encodes a confirmation with its own receiving capture. Interpret its final registrations and acceptance of the verified addresses together in one receiving view. The receiver then reaches exactly the recorded closure. Each reachable artifact resolves at its own path and has exactly the recorded direct reference addresses. This comparison with the claim needs no live worker. A coherent authenticated worker claim additionally gives {bpref "named-receipt-transfer"}[transfer] for its root. The two traces do not require a common instant or continued protection. Nix trust on the advertisement alone identifies neither a signer nor readable source archives.
:::

:::theorem "named-receiver-confirmation" (parent := "retained-publication-implementation") (uses := "named-receiver-verified-transfer, named-receipt-active-retry, publication-capture-calls") (lean := "Hydra.Store.NamedReceipt.Handoff.ensure_capture, Hydra.Store.NamedReceipt.Receiver.openCallWith_confirmed, Hydra.Store.NamedReceipt.Receiver.openCallWith_agree")
Every positive reply from the configured receiver encodes the confirmation from a live registry observation or a successful pin. A receiving Nix capture checks the selected root and metadata against the retained binding at the returned observation tag.

Across separate runs, two confirmations of the same order and request agree on the receiving key, destination, directory and roots. Both the recorded and newly observed metadata agree at every address. Separate registries can issue different references and observation tags.

A concurrent installer can win before the receiver rechecks. The tag can then differ from the transfer’s observation and the first saved receipt. A release can intervene before the reply reaches the caller. Authentication of the provisioned order and attribution of the network reply require separate evidence.
:::

:::theorem "named-delivery-client-agreement" (parent := "retained-publication-implementation") (uses := "named-delivery-handler, named-delivery-echo, named-receiver-confirmation") (lean := "Hydra.Controller.NamedDelivery.Grpc.Received, Hydra.Controller.NamedDelivery.Grpc.client_received, Hydra.Controller.NamedDelivery.Grpc.Decoded, Hydra.Controller.NamedDelivery.Grpc.client_decoded, Hydra.Controller.NamedDelivery.Grpc.client_confirmed_agree")
A successful native client call has a local IO equation for `Reconcile` at the configured endpoint. The request is the caller’s encoding and the returned payload decodes to the client’s reply, including the original request. Before sending, the client decoded the request bytes and checked the order by comparison. The decoded request has the same challenge and action, including the reference for an observation. It encodes to exactly the bytes sent.

Compare a direct cache receiver and a served cache receiver opened for the same order. Suppose the direct call and the client both confirm the same request. At a common codec limit, require the handler to decode that exact typed request and return the client’s bytes successfully. The bytes then encode the served callback’s actual confirmation. The client’s decoded report compares equal to the callback’s report under Lean’s JSON comparison. The two {bpref "named-receiver-confirmation"}[receiving confirmations] agree on the subject and on both metadata tables at every address. Their references and observation tags may differ.

The caller must authenticate the peer and attribute the bytes to that invocation. The local IO equation alone cannot rule out replay. In `NamedDeliveryGrpc.lean`, the decoded worker receipt has a different key at the root of its JSON object tree. The orders compare equal and the requests encode identically. The client’s Boolean check alone therefore cannot supply the typed decoding premise of this comparison. Success on one route does not imply success on the other.
:::

:::theorem "named-receiver-graph" (parent := "retained-publication-implementation") (uses := "named-receiver-confirmation, named-receipt-transfer, managed-retained-read, publication-capture-calls") (lean := "Hydra.Store.NamedReceipt.Receiver.VerifiedGraph, Hydra.Store.NamedReceipt.Receiver.openCallWith_graph")
The receiver checks the same graph regardless of the provisioned transfer. For a confirmed probe, installation or observation, interpret the final registrations and acceptance of the verified addresses together in one receiving view. The receiver reaches exactly the closure recorded for the selected worker root. Each reachable artifact resolves at its own path with the recorded direct references.

With resolution and references fixed, removing accepted artifacts preserves usability exactly when the loss misses that recorded closure. A changed graph requires fresh evidence. Protection throughout handoff remains a separate obligation.
:::

Without a known reference, the receiver can request upload only for an absent binding or matching preparation without a managed link. Release, conflict and read errors block it. Copy runs outside local locks. Installation rechecks order and registry. Concurrent calls can duplicate copies. Release can strand unrooted bytes.

The {bpref "named-delivery-session"}[sender] probes before upload and publishes before installation. The receiver checks provisioned order and local state per call without requiring a probe transcript.

:::theorem "issued-delivery-reads" (parent := "retained-publication-implementation") (uses := "named-delivery-worker-read, issued-delivery-report, named-receiver-confirmation, managed-retained-read") (lean := "Hydra.Controller.NamedDelivery.Issue.delivered_reads")
Suppose the {bpref "named-delivery-worker-read"}[SQLite worker reader] succeeds for the cited key, assembly succeeds for the selected job and output, and delivery succeeds using the callback opened by the {bpref "named-receiver-confirmation"}[provisioned receiver] for that order. The order carries the successful dispatch’s operation, assignment, claimant and descriptor. The worker checked the selected output at that assignment under the same history and scope.

Both endpoints made {bpref "managed-retained-read"}[verified reads]. The worker encoded its observation under the supplied reference. The receiver encoded its own result in the requested directory with the decoded worker root and matching metadata at every address. A previously installed root can satisfy the call without another transfer.

The caller supplies the citation and trusted histories. The theorem places no time order on the two observations. Continuous protection and the identity of a network peer require separate evidence.
:::

:::definition "named-delivery-command" (parent := "retained-publication-implementation") (uses := "named-delivery-confirmation, named-receiver-probe") (lean := "Hydra.Controller.NamedDelivery.Command.sender, Hydra.Controller.NamedDelivery.Command.listener, Hydra.Controller.NamedDelivery.Command.Listener.transfer, Hydra.Controller.NamedDelivery.Command.DirectRoute, Hydra.Controller.NamedDelivery.Command.validSocket, Hydra.Controller.NamedDelivery.Command.publishFrom, Hydra.Controller.NamedDelivery.Command.publish, Hydra.Controller.NamedDelivery.Command.run")
* `--deliver-named` saves the order before probing. Only requested publication triggers live source root, reference and closure checks followed by a cache push or direct daemon copy. Confirmation requires a checked receiver report. The sender preserves the first confirmation and returns the current report.
* `--check-named-delivery` observes the saved reference without worker store or cache access.

Preserve sender file, receiver order, registry and release markers. Lost history can conceal release. Control store identities, transfer routes, per-key locks and atomic replacement. Protect the source through confirmation. Neither command releases roots.
:::

:::theorem "named-receiver-resume-only" (parent := "retained-publication-implementation") (uses := "named-delivery-command, named-receiver-probe") (lean := "Hydra.Controller.NamedDelivery.Command.route_agreement, Hydra.Store.NamedReceipt.Receiver.resumeOnly, Hydra.Store.NamedReceipt.Receiver.resumeOnly_confirmed")
For matching protected orders the sender and listener configurations name the same logical receiver. The listener also checks the receiving directory. A confirmation in recovery-only mode requires a saved receiving report at startup and another read of that same record on this request. Both checks observe the same retention reference. The reply encodes the new observation of the root and complete closure.
:::

:::proof "named-receiver-resume-only"
Run `hydra-realization-worker --serve-named-receiver CONFIG ORDER.json` with `resumeOnly` set to `true`. Omit both `cache` and `preStaged`. Supply the original receiver name, canonical directory and protected order. This mode requires a completed receiving record even when the sender lost the reply. It accepts only Probe and Observe at the saved reference. It refuses Install and cannot request an upload.

Preserve the authenticated endpoint, directory, registry lock, store and immutable order record across restart. The marker must be published by atomic rename. The listener checks the file contents and live retention at each confirmation. These checks cannot distinguish a copied or rolled back history from its original, and the capture does not guarantee later retention.

The grouped fixture drops a reply after installation and takes both sender files offline. A fresh listener refuses crossed receiver settings, a missing or empty volume and a detached root. Resetting the report or replacing its tag after startup prevents confirmation. Restoring the protected state permits a new issuer process to confirm the original reference. A subsequent observation with the listener offline fails.
:::

:::theorem "named-delivery-push" (parent := "retained-publication-implementation") (uses := "named-delivery-command, named-delivery-session, retention-lock-calls, named-receiver-verified-transfer") (lean := "Hydra.Controller.NamedDelivery.Command.PublicationExit, Hydra.Controller.NamedDelivery.Command.publishAttempt, Hydra.Controller.NamedDelivery.Command.Attempted, Hydra.Controller.NamedDelivery.Command.publishAttempt_checked, Hydra.Controller.NamedDelivery.Command.cache_failure, Hydra.Controller.NamedDelivery.Command.delivery_cache_failure, Hydra.Controller.NamedDelivery.Command.Pushed, Hydra.Controller.NamedDelivery.Command.publish_checked, Hydra.Controller.NamedDelivery.Command.delivered_with_push")
Consider the worker’s {bpref "named-delivery-session"}[delivery session] without a saved reference, with its two tool lookups supplied as actions. A returned report comes from a confirming probe or a confirming installation. On the installation branch the probe requested publication before the worker resolved either tool.

A successful {bpref "named-delivery-command"}[publisher call] checked the local store descriptor and observed the exact source reference in the configured registry. Its sole root matched the selected path, NAR hash and size. The observed metadata matched the order at every address. The sender also compared the order’s receiver with its configured receiver.

* With a cache, the sender rechecked the exact retained source and held its shared use lock across the publisher call. The sender released the registry lock before the call. The configured publisher ran with `push` and that path, setting `NIX_REMOTE` to `local` and `PATH` to the Nix executable’s parent directory. The process returned exit code zero.
* With a direct socket, the {bpref "retention-lock-calls"}[guard] rechecked the source binding and ran the selected root’s stock Nix copy under the registry lock. The destination selector consists of `unix://` and the validated socket path. The pre-staged receiving callback performs no import. The {bpref "named-receiver-verified-transfer"}[receiving checks] still require a local capture on an installation miss.

A cache process that returns a nonzero status after the same checks also ran under the shared use lock. Given the completed attempt, including a successful unlock, the publisher reports an error. After a probe requesting publication and successful tool lookups, delivery returns that error at the same point, before sending an installation request. The error alone does not establish which checks ran or which bytes reached the cache.

In the local trial of `DeliveryRoutes.py`, the configured publisher starts a second process that tries to release the exact worker handle. Release reports the key in use. The publisher runs garbage collection, copies the closure to a file cache and exits with status 42. The sender observes only the probe and has no confirmed acknowledgement. The fixture then retries release, collects both source paths and imports both into an empty store from the cache.

A no-op executable can return zero with those arguments. Installation still needs a checked reply. The shared lock covers the synchronous callback only. It cannot protect a detached subprocess after a crash or authorize retirement. Keep the source protected through confirmation, authenticate the receiver and establish the identities behind the source store, cache or daemon socket. A different daemon behind the same socket can receive the bytes while the intended store stays cold. A warm receiver can confirm independently of how it acquired the bytes.
:::

:::theorem "named-delivery-restart" (parent := "retained-publication-implementation") (uses := "named-delivery-command, named-delivery-session") (lean := "Hydra.Controller.NamedDelivery.Issue.ReadConfirmation, Hydra.Controller.NamedDelivery.Issue.restart_pinned")
On a successful observation-only restart the sender read a state file whose order and optional direct route compared equal to the requested values. It checked the saved report and passed that exact reference to {bpref "named-delivery-session"}[delivery]. An unconfirmed state cannot start an unpinned transfer on this path.
:::

:::theorem "named-delivery-restart-reads" (parent := "retained-publication-implementation") (uses := "named-delivery-worker-read, named-delivery-attribution, named-delivery-restart, named-delivery-client-agreement, named-delivery-unary-observation") (lean := "Hydra.Controller.NamedDelivery.Grpc.restart_reads")
Suppose the SQLite worker reader returned the winner used to assemble an order. On a successful observation-only {bpref "named-delivery-restart"}[restart] with the gRPC client, the order in the actual request carries the successful dispatch’s assignment, operation, claimant and descriptor. The request pins the receiving reference accepted for both the saved report and the returned report.

Pair that request and its reply bytes with the {bpref "named-delivery-unary-observation"}[handler] opened for the same order at the designated receiver. At the same byte limit the handler decodes the request identified by the {bpref "named-delivery-client-agreement"}[client check], with the original challenge and Observe reference. The receiving read used exactly the pinned handle reference. Its root and every closure entry agree with the worker’s decoded observation at issuance. The two reads need not overlap.

In `NamedDeliveryGrpc.lean`, the Observe callback receives a worker receipt with a different JSON tree. The client accepts the confirmation and rejects those same bytes for a different challenge or pinned reference. Another assignment with the same worker receipt succeeds with its own ACK. Restart with the first ACK rejects that assignment before calling the peer. A synthetic peer can still echo the new challenge with the saved report without reading a store. Deployment must protect the issuance and ACK history, identify the listener and pair the calls. The four-guest `nixos-ha-routed-retained` check at `13c6ead0` exercises native PostgreSQL publication and signed cache reads. It does not establish this named exchange.
:::

:::theorem "named-sender-publication" (parent := "retained-publication-implementation") (uses := "named-delivery-restart-reads, named-publication-read, named-publication-at-capture, artifact-publication") (lean := "Hydra.Controller.NamedDelivery.configured, Hydra.Controller.NamedDelivery.checked_sender")
Consider one successful `--check-named-delivery` call through `runSender` with the worker’s configured gRPC client. Independently supply the {bpref "named-publication-read"}[matching issuance] for the loaded order and the successful worker read behind it. The client asks to observe the saved reference. If the protected ACK contains that issuance’s first report, this reference is the one bound to the issuance.

Pair that request and reply with the {bpref "named-delivery-restart-reads"}[provisioned receiving handler]. The verified read at the issued directory and checked destination identifies the winning output path. In a coherent view of that capture, the singleton answer is a direct publication exactly when an allowed realization supplies that root for the cited derivation and selected output. This gives no later availability or joint view across requests.

In `NamedDeliveryGrpc.lean`, two occurrences export identical orders. With the second order’s issuance file removed, the standalone check still succeeds against the first ACK when its publication record is missing or belongs to the second occurrence. The indexed reader reports missing or conflict respectively. Protect the association of files to occurrences and authenticate the peer independently.
:::

:::theorem "named-sender-delivery" (parent := "retained-publication-implementation") (uses := "named-publication-index, named-publication-read, issued-delivery-report, named-delivery-client-agreement, named-delivery-unary-observation, named-publication-at-capture, nix-store-replay, artifact-publication") (lean := "Hydra.Controller.NamedDelivery.Issue.LoadedIssuance, Hydra.Controller.NamedDelivery.Issue.LoadedIssuance.entry, Hydra.Controller.NamedDelivery.Issue.Companion, Hydra.Controller.NamedDelivery.Issue.Confirmation, Hydra.Controller.NamedDelivery.Issue.Confirmation.reference, Hydra.Controller.NamedDelivery.Issue.sent, Hydra.Controller.NamedDelivery.Issue.confirmed_call, Hydra.Controller.NamedDelivery.Grpc.handled, Hydra.Controller.NamedDelivery.delivered_sender")
A successful `--deliver-named` call can lack an issuance or load a legacy file with neither a winner nor a registration. When the sender selects an event, it reads the issuance beside the order and checks the publication companion by JSON comparison or saves it under the ACK lock. A first confirmation saves the returned report after Probe or Install. A saved confirmation pins Observe to the original reference. The new report can differ.

Protect the files, their association with this occurrence and the worker read behind the issuance. Match the {bpref "named-publication-read"}[publication query] to the resulting entry and winning path. The worker read recovers the successful dispatch. The first and returned reports check against the same reference.

Pair the configured client’s confirming request and reply bytes with the authorized receiver for that order at the same payload limit. The handler runs the request recovered by the {bpref "named-delivery-client-agreement"}[client’s decoding check]. The client and handler decode the same outcome from the reply even when their JSON trees for the worker receipt differ. The receiver’s report passes the codec comparison and its verified capture agrees with the worker’s root and full table at the issued directory and checked destination. Under the {bpref "nix-store-replay"}[final query and acceptance assumptions], that root is a direct publication at this capture exactly when an allowed realization supplies it for the cited derivation and output. A later use requires separate protection.

In `NamedDeliveryGrpc.lean`, the synthetic receiver requests installation once. A repeated delivery observes the first reference without staging again or changing either saved file. An order without an issuance can obtain the same confirmation as an indexed order. It creates no publication companion and cannot acquire one retroactively.
:::

:::theorem "named-delivery-source-handoff" (parent := "retained-publication-implementation") (uses := "named-delivery-restart, issued-delivery-report, named-recheck-source-release, managed-retained-read, retention-release-selector") (lean := "Hydra.Controller.NamedDelivery.Issue.restart_release")
Start with a successfully assembled order and its checked claim. Consider a caller authorized to release that one source. After {bpref "named-delivery-restart"}[observing the saved reference], it opens the source authority at the claim’s directory, {bpref "named-recheck-source-release"}[rechecks the answer locally] and requests release inside the receiving guard.

Success ties the saved report, returned report and live receiving handle to one reference. The {bpref "managed-retained-read"}[verified receiving read] matches the worker’s decoded root and metadata at every address. The release call addresses exactly the source reference used at issuance. Its {bpref "retention-release-selector"}[provisioned selector] and logical store directory match the source binding under lock, including on a successful retry.

This composition requires access to both registries. The caller protects the issuance and sender files, authenticates the worker observation, preserves independent registry and store identities, and obtains release consent from other holders. The guard covers the local handoff. It gives no guarantee of later use or eventual collection.
:::

:::definition "named-publication-index" (parent := "retained-publication-implementation") (uses := "named-delivery-issuance, named-delivery-command") (lean := "Hydra.Controller.NamedDelivery.Command.runSender, Hydra.Controller.NamedDelivery.Command.checkAckPaths, Hydra.Controller.NamedDelivery.Publication.loadAck")
For a new {bpref "named-delivery-issuance"}[issuance], `--deliver-named` saves its event in `ACK.publication` under the ACK lock before creating a pending ACK. A retry between renames must supply the same event. Existing ACKs without an event cannot acquire one by presenting an equal order. Standalone orders and older issuances remain usable for ordinary delivery.

Preserve one protected ACK history per occurrence and receiver. Keep the lock, both records and staging paths disjoint from other files, even through aliases. Correctness across process exits requires cooperating writers and atomic rename. Durability across storage loss or rollback remains external.
:::

:::theorem "named-publication-index-read" (parent := "retained-publication-implementation") (uses := "named-publication-index, named-delivery-confirmation") (lean := "Hydra.Controller.NamedDelivery.Publication.ReadAck, Hydra.Controller.NamedDelivery.Publication.loadAck_read")
A successful lookup reads the event and the ACK under one shared lock. The event supplies the issued occurrence, registered launch and worker observation. The ACK supplies the report. Their orders compare equal and the event’s order checks that report. The lock is released before any receiving call. This observation of protected files relies on preservation of the first confirmation.
:::

:::theorem "named-publication-postgres" (parent := "retained-publication-implementation") (uses := "named-publication-read, named-delivery-issuance, named-delivery-command") (lean := "Hydra.Controller.NamedDelivery.Postgres.Journal.provision, Hydra.Controller.NamedDelivery.Postgres.Journal.reserve, Hydra.Controller.NamedDelivery.Postgres.Journal.load, Hydra.Controller.NamedDelivery.Postgres.Journal.State.bound, Hydra.Controller.NamedDelivery.Postgres.Journal.retry_confirmed, Hydra.Controller.NamedDelivery.Postgres.Journal.lookup")
For attempt zero, supply the original protected issue, an independently authenticated query with the complete registration and winning path, the receiving directory and the terminal artifact. Reserve the issue in one provisioned PostgreSQL history before sending. Keep its identity outside the sender. The occurrence and logical receiver select the slot. Repeating the reservation requires the same canonical issue bytes.

A loaded reservation matches the occurrence, receiver, directory, dispatch, path and checked root. The citation, evidence, registration and recorded winner pass their executable comparisons. A newly confirmed retry read a pending reservation, delivered its order and completed the conditional write and readback for the returned report. Another sender may have committed first. With faithful transactions on one fenced history, the first report remains fixed and a competing write must agree on its receiving reference. Protect the issuer, writers, database schema and history against substitution and rollback.

Pass the journal lookup to the {bpref "named-publication-read"}[publication reader] for a fresh observation. A historical skip makes no receiving call. The file sender and archive still use their own protected paths. A managed gateway can opt into a read-only journal lookup. Peer authentication and signed cache deployment remain open.
:::

`NamedPublicationJournal.lean` interleaves PostgreSQL clients with a synthetic receiver. It loses an installation reply and a commit reply, accepts a later tag for the first reference and rejects a different reference. A canonical local ACK cannot resolve another selection. After deleting sender files, the reader recovers the first report, challenges its receiver and honors a fresh refusal.

:::theorem "managed-group-journal-observation" (parent := "retained-publication-implementation") (uses := "managed-group-publication-scope, named-publication-postgres, named-publication-read, named-delivery-unary-observation") (lean := "Hydra.Controller.NamedDelivery.Postgres.Journal.pending, Hydra.Controller.NamedDelivery.Postgres.Journal.observed, Hydra.Controller.NamedDelivery.Postgres.Journal.observed_group, Hydra.Controller.NamedDelivery.Postgres.Journal.observed_client")
After the {bpref "managed-group-publication-scope"}[grouped command recovers its scope], a positive journal read checks the complete ordered citation and registration with the publication codec. It binds the winning dispatch and the terminal artifact. The reader loads a confirmed issue and challenges its exact stored order at the first receiving reference. An issue still awaiting confirmation returns missing before any receiver request.

Pair the issuing client’s Observe exchange with its authenticated receiver handler. The receiver then verified a retained observation at that reference with the same root and every closure entry from the issued worker report.
:::

:::proof "managed-group-journal-observation"
Follow the protected trigger and child reads into the selected result. Invert the journal lookup and entry checks. Reassembly copies the receipt itself, so comparing the remaining string fields recovers the exact stored order without assuming equality of JSON object trees. The new challenge uses the reference from the first report. Match the handler’s encoded response to the client exchange to identify the receiving capture. Its observation tag can differ from the first report’s tag.

This argument covers the reader and unary client used by `--observe-publication`. Preserve the fenced histories and authenticate the endpoints across restarts. A successful retry can skip delivery, and a lost reply can leave the journal pending after installation. Neither establishes current availability. The verified capture supplies no guarantee of later retention.
:::

:::theorem "managed-publication-journal" (parent := "retained-publication-implementation") (uses := "named-publication-postgres, managed-warm-assigned-issuer, managed-warm-successor-observation, named-cache-installation") (lean := "Hydra.Controller.NamedDelivery.Postgres.Journal.scheduled, Hydra.Controller.NamedDelivery.Postgres.Journal.scheduled_read, Hydra.Controller.NamedDelivery.Postgres.Journal.reserveFile")
The managed recovery command derives its {bpref "named-publication-postgres"}[journal query] from the protected trigger registration, its associated child and the child's recorded terminal result. The {bpref "managed-warm-successor-observation"}[producer check] distinguishes the original evaluator from a delivered replacement. The logical occurrence and child's assignment zero remain fixed. The recovered query uses that same registration and receipt, including the full terminal artifact.
:::

Run `hydra-managed-warm-issuer-postgres` with one of these argument lists.

* `--provision-publication SERVICE` creates a fresh journal and prints its identity. Supply a JSON service target with `service` and absolute `serviceFile`. Keep the identity outside the sender.
* `--reserve-publication PROFILE TRIGGER ORDER` reads the {bpref "managed-warm-assigned-issuer"}[issued order] and its protected companion under the issuer lock. Reserve before delivery. Loss before this step may still require the original issuer.
* `--resume-publication PROFILE TRIGGER` skips a saved confirmation or probes an already installed receiver and records its confirmation. If the receiver needs an upload, this remote command leaves the reservation pending.
* Run `--recover-publication-from-cache PROFILE TRIGGER` on the receiving host when the uploader disappeared after copying to a binary cache. For a pending issue, the {bpref "named-cache-installation"}[cache-aware receiver] probes the local store and can install from the configured cache on a miss. It uses the order from the journal. Missing archives can leave a partial copy without confirmation. A saved confirmation skips receiver and cache access.
* `--observe-publication PROFILE TRIGGER` prints the root path, NAR hash and size as JSON only after a fresh observation at the first confirmed reference.

The JSON profile contains `postgres` (the service target), `identity`, `project`, `jobset`, the issuer's `managedWarmQueue` with read access to both scheduled histories, and the authorized receiver's `receiver` and `directory`. For reservation, remote resume and observation include `host`, `port`, `maxBytes` and `deadlineMs`. For local recovery supply `cache` instead, a file, HTTP or HTTPS binary cache URL without query or fragment. Keep the mapping, original issue, cache origin and Nix trust policy protected. Provision the canonical registry directory on the same durable receiver volume and keep the local Nix store fixed. A path check alone cannot identify a volume. After reservation these commands require no worker configuration, order or ACK path. They neither release pins nor recreate missing source bytes.

The managed HTTP fixture uses the original evaluator. A changed producer citation fails reservation. Before upload the recovery command sends only a probe. After installation, the fixture deletes sender files and worker configuration, then starts separate processes for confirmation, historical replay and observation. A different journal identity fails before contacting the receiver. Receiver outage withholds the current result.

For another receiver the fixture signs a file cache, removes the signing key and takes the source store offline. An absent registry, a changed directory and a missing root archive each leave the reservation pending. Restoring the archive permits recovery into the cold store. With the cache offline, the fixture collects garbage and checks the exact recorded receipt. A historical retry with the registry offline skips without recreating it.
A separate reservation exercises the same recovery command against a single-node Garage cache. Stock Nix writes the two-path closure through the S3 API. The fixture retrieves the root narinfo through that API, deletes the uploader key and independently verifies the Ed25519 signature over the root fingerprint. The publisher then exits with status 42 before receiver installation. The caller still sees a pending order.

With sender files removed and the source store offline, a cold receiver reads both distinct NARs through Garage’s anonymous HTTP website. After the website returns 404 for the root archive, the fixture collects garbage and checks the exact receipt from the journal. These content-addressed objects do not demonstrate enforcement of a signing policy. Hosted S3 access, credentials and durability remain open.

:::theorem "named-journal-source-handoff" (parent := "retained-publication-implementation") (uses := "named-publication-postgres, named-delivery-source-handoff, managed-retained-read, retention-release-selector, named-delivery-push") (lean := "Hydra.Controller.NamedDelivery.Postgres.Journal.ReleasePin, Hydra.Controller.NamedDelivery.Postgres.Journal.releaseSource, Hydra.Controller.NamedDelivery.Postgres.Journal.releaseSource_checked")
An authorized local caller supplies the original issue, source handle, accepted receiving reference and separate source release authority. A successful call reads a {bpref "named-publication-postgres"}[validated reservation] and first report. The issue matches the caller’s canonical encoding. The order names the authorized source and checks that report at the supplied reference.

The receiver performs a fresh {bpref "managed-retained-read"}[verified read] at this reference. Its root matches the selected artifact and every metadata lookup agrees with the order’s claim. The receiver acquires shared protection for that exact operation before dropping its directory lock. Source retirement, including a successful retry, runs under this shared lock and addresses the supplied source handle.
:::

Protect the query, both local registries, their physical stores and the journal against substitution. Require cooperating releasers and stable lock files. The caller must separately obtain consent from every holder of the worker root. The API neither grants permission nor causes automatic retirement on delivery. Later use needs independent protection.

In `NamedAdmission.lean`, restore the worker volume after all deliveries. A pending confirmation, changed history, mismatched issue, crossed handle, changed reference, missing receiving root and active worker use each prevent release. Interrupt retirement after the marker but before root removal. Withhold the receiver root again and check that the retry leaves the source link intact. Restore it, finish retirement, repeat and verify the same receiver after collecting both stores.

:::theorem "named-journal-release-interval" (parent := "retained-publication-implementation") (uses := "named-journal-source-handoff, managed-release-peer-guard, nix-store-interval") (lean := "Hydra.Controller.NamedDelivery.Postgres.Journal.RootedRelease, Hydra.Controller.NamedDelivery.Postgres.Journal.releaseSource_rooted, Hydra.Controller.NamedDelivery.Postgres.Journal.RootedRelease.interval")
A successful {bpref "named-journal-source-handoff"}[journal handoff] checks the receiving root again under the directory lock. For the retained key, the receiver observes a symlink at `key.root-0` and a {bpref "managed-release-peer-guard"}[Nix root report] listing that link for the selected artifact. It takes shared use of `key.use` before leaving the directory lock and holds it through the recorded source release, including replay.

Interpret the earlier verified read at the first protected cut. This requires separate evidence across the gap between the read and acquisition. Require a faithful initial registration, stable lock files and OS exclusion. Every loss or replacement of that registration must require exclusive use of the same file, even during interrupted retirement. Assume collection and other store changes preserve each registered root’s reachable identities and outgoing references from one cut to the next.
:::

:::proof "named-journal-release-interval"
The shared lock excludes each exclusive acquisition that a first loss would require. Thus the single receiving root covers the selected graph throughout the guarded operation. The {bpref "nix-store-interval"}[interval law] gives presence at every cut. Usability throughout is equivalent to preserving acceptance of each required artifact at every step. Temporary trust withdrawal defeats this claim even when both endpoints agree.

The missing-link retries in `NamedAdmission.lean` above check the need for a fresh root report. The report alone cannot establish physical store continuity. A replay need not remove a source root again, and receiver protection ends at unlock.
:::

:::theorem "named-publication-archive" (parent := "retained-publication-implementation") (uses := "named-publication-index-read") (lean := "Hydra.Controller.NamedDelivery.Archive.Request, Hydra.Controller.NamedDelivery.Archive.handle, Hydra.Controller.NamedDelivery.Archive.lookup, Hydra.Controller.NamedDelivery.Archive.decodeReply_exact, Hydra.Controller.NamedDelivery.Archive.handled")
The read-only gRPC method `PublicationArchive.Lookup` asks for the original registration namespace, project, jobset, trigger, invocation, segmented job and output at one receiver. The caller supplies a fresh 32-byte challenge. A present reply must echo the request exactly and carry an entry for that selection and receiver.

Pair the accepted reply with the handler that answered this request and assume faithful encoding at that reply. The handler obtained the entry from a {bpref "named-publication-index-read"}[locked read] at the operator’s chosen path. Protect the path mapping and both records against replacement. Authenticate the archive peer separately from the receiver. The challenge alone cannot establish either peer’s identity.

`NamedDeliveryGrpc.lean` checks two distinct issuances with identical acknowledgement bytes. A crossed event or another assignment cannot confirm publication. After one successful observation the receiver refuses the next one. The historical entry alone cannot establish current retention.
:::

:::definition "named-publication-reader" (parent := "retained-publication-implementation") (uses := "named-publication-index-read, named-delivery-confirmation, scheduled-worker-result") (lean := "Hydra.Controller.NamedDelivery.Publication.Query, Hydra.Controller.NamedDelivery.Publication.Answer, Hydra.Controller.NamedDelivery.Publication.Reader, Hydra.Controller.NamedDelivery.Publication.Entry, Hydra.Controller.NamedDelivery.Publication.handle, Hydra.Controller.NamedDelivery.Publication.bindEntry, Hydra.Controller.NamedDelivery.Publication.observe, Hydra.Controller.NamedDelivery.Publication.reader, Hydra.Controller.NamedDelivery.Publication.fromFile")
A caller can ask about one scheduled output at a chosen receiver. Supply the authenticated registration, attempt, segmented name, citation, evaluator evidence and full winning dispatch independently. The {bpref "scheduled-worker-result"}[scheduled worker view] still carries no receiving publication, even when it shows a worker path.

The file adapter supports the issuer’s attempt zero. It can use the {bpref "named-publication-index-read"}[locked lookup] without another worker read. Preserve one immutable association per occurrence and receiver with the {bpref "named-delivery-issuance"}[issuance record], the winner observed at issuance and the first confirmed receiver report. Protect that history against aliases, forks and rollback. The adapter checks the association, reassembles the order and asks only to observe the original receiving reference. Provision the peer and store independently. A callback can echo an old report under a fresh challenge. Opening the receiver or observing a held root can persist local markers.
:::

:::theorem "named-publication-read" (parent := "retained-publication-implementation") (uses := "named-publication-reader, issued-delivery-report, named-receiver-observe, managed-retained-read") (lean := "Hydra.Controller.NamedDelivery.Publication.bindEntry_iff, Hydra.Controller.NamedDelivery.Publication.lookup_error, Hydra.Controller.NamedDelivery.Publication.missing, Hydra.Controller.NamedDelivery.Publication.conflict, Hydra.Controller.NamedDelivery.Publication.observed_iff, Hydra.Controller.NamedDelivery.Publication.unavailable, Hydra.Controller.NamedDelivery.Publication.refused, Hydra.Controller.NamedDelivery.Publication.observed_read, Hydra.Controller.NamedDelivery.Publication.no_observation")
Missing and conflicting associations stop before the call. A failed lookup or observation yields an unavailable answer. An explicit refusal remains distinct. Binding compares citation, evidence, complete launch JSON and order using their executable equality tests.

Given a matching protected entry and the actual {bpref "named-receiver-observe"}[callback opened for that order], a positive answer requires a successful local observation at the first reference. Its {bpref "managed-retained-read"}[verified read] has the winning root alone and agrees with the worker’s decoded table at every address. Another live handle cannot replace a missing read of that pin. Physical identity, acceptance and continued protection remain external. Separate answers do not establish joint availability.
:::

`DeliveryRoutes.lean` supplies a synthetic registration and grant, records the worker observation at issuance and saves the first confirmation for each receiving history. Two signed cache routes and a direct worker copy use isolated Nix stores. On the direct and file cache routes a fresh process checks the protected pair after source collection with the worker and caches offline. A changed assignment, producer epoch or segmented name fails before the call. The fixture interrupts the pending ACK write and loses an installation reply. Retry with a detached receiving root leaves that ACK pending. A detached root, release or reuse of the directory by the other receiver with identical content withholds publication.

:::definition "named-delivery-reconciliation" (parent := "retained-publication-implementation") (uses := "named-delivery-command") (lean := "Hydra.Controller.NamedDelivery.Command.Entry, Hydra.Controller.NamedDelivery.Command.Inventory, Hydra.Controller.NamedDelivery.Command.Summary, Hydra.Controller.NamedDelivery.Command.reconcile")
`hydra-worker --reconcile-named INVENTORY.json` visits each listed sender state once. Protect the inventory, sender configurations and ACK files against substitution and filesystem aliases. The ACK already contains the authorized order. For direct copies it also pins the socket path, host and port. A different route fails before retry or skip. A missing ACK cannot start delivery.

Preflight rejects duplicate state paths and collisions between state or companion names and other listed paths. Each entry uses its own sender route and ACK lock. Busy locks, invalid states and uncertain attempts count as unresolved. Later entries can progress if earlier calls return.
:::

:::theorem "named-delivery-reconciliation-report" (parent := "retained-publication-implementation") (uses := "named-delivery-reconciliation, issued-delivery-report") (lean := "Hydra.Controller.NamedDelivery.Command.Resolution, Hydra.Controller.NamedDelivery.Command.retry, Hydra.Controller.NamedDelivery.Command.retry_pending, Hydra.Controller.NamedDelivery.Command.retry_saved, Hydra.Controller.NamedDelivery.Issue.reconciled_report")
For a pending issued order, confirmation requires a successful commit callback on the exact delivery report matching the retained closure. Given that same order and a valid saved report, `retry` skips delivery, publication and the ACK write. The callback’s success does not prove persistence or current availability.
:::

In `NamedDeliveryGrpc.lean` a blocked ACK write leaves one delivery pending after a successful probe. A second delivery progresses. Retry recovers the first. Protect histories against rollback and authenticate the route independently.

## When are all the outputs available together?

:::theorem "retained-job-transfer" (parent := "end-to-end") (uses := "attributed-job-publication, retained-routes, addressed-closure-certificate") (lean := "Hydra.JobPublication.DestinationObservation.resolved, Hydra.JobPublication.Transfer, Hydra.JobPublication.Transfer.exact, Hydra.JobPublication.retained_citation, Hydra.JobPublication.missing_address")
Fix a cited job, input observation and one admitted answer among possibly many. A transfer certificate covers the chosen roots with receiver-accepted artifacts. Both stores declare identical reference addresses per certified artifact and resolve each to the same certified identity.

Extra certified artifacts are harmless. Reachable closures agree and roots are usable. Comparing only resolved edges would miss an extra unresolved receiving dependency.

Certificates from one historical worker observation to the designated route at every promised time establish publication of the same answer and exact closure throughout. Later worker observations are unnecessary.
:::

:::theorem "named-receipt-transfer" (parent := "retained-publication-implementation") (uses := "named-receipt-recovery, retained-job-transfer, nix-exact-publication-selection") (lean := "Hydra.Store.NamedReceipt.Confirmed.key, Hydra.Store.NamedReceipt.Confirmed.destination, Hydra.Store.NamedReceipt.Confirmed.roots, Hydra.Store.NamedReceipt.Confirmed.metadata_eq, Hydra.Store.PublicationRefinement.agreesOnRows_of_sameMetadata, Hydra.Store.PublicationRefinement.transfer_of_receipt, Hydra.Store.PublicationRefinement.named_receipt_transfer, Hydra.Store.PublicationRefinement.named_receipt_graph, Hydra.Store.PublicationRefinement.transfer_without_root_lookup")
Each capture must jointly accept its rows, resolve them at their paths and declare exactly their references. Matching every receiving row to origin metadata then certifies transfer of the roots. A confirmed named receipt fixes receiving key, destination, one exact root and equal metadata lookup at every address.

A transfer alone can accept a leaf root whose own path fails to resolve. No outgoing reference requires that lookup. A coherent confirmation checks the root row too, so the receiver resolves every reachable artifact at its own path and agrees on its direct references. The recorded table can contain unrelated rows.

The {bpref "retained-job-transfer"}[interval theorem] needs authenticated worker evidence, attribution to the chosen answer, coverage of all selections and coherence at origin and every promised receiving observation. One confirmation leaves GC protection and worker failure independence open.
:::

:::theorem "retained-closure-loss" (parent := "retained-publication-implementation") (uses := "store-retention-release, named-receipt-transfer, retained-job-transfer, nix-retention-registry") (lean := "Hydra.Store.PublicationRefinement.recordedView, Hydra.Store.PublicationRefinement.retained_closure, Hydra.Store.PublicationRefinement.retained_after_collection_iff")
At one coherent destination observation, each active binding’s roots reach exactly the same artifacts in its saved table and in the live view. With references and resolutions fixed, all active roots remain jointly usable after a loss of availability exactly when the loss misses the union of those reachable sets.

Mathlib’s `SetRel.image_eq_biUnion` splits the protected set by active hold. Applying the same closure law to each singleton hold lets `Set.iUnion₂_congr` replace its live closure with the recorded one.

A later hold can protect a dependency two steps away even after an earlier hold ends. Rows unreachable from any active root need not survive.
:::

:::theorem "named-output-set-transfer" (parent := "retained-publication-implementation") (uses := "named-receipt-transfer, nix-cited-publication-bridge, retained-job-transfer") (lean := "Hydra.JobPublication.Transfer.range_iff, Hydra.JobPublication.separate_transfers, Hydra.Store.PublicationRefinement.Selected.named_transfer")
For one checked selection, require a confirmed claim at each output’s path. Under one coherent worker view of the origin table and claims, paths fix exact NAR hashes and sizes. Under one coherent receiving view, the certificates combine across all outputs and shared dependencies.

Authenticate claims, tie each to its output, {bpref "nix-cited-publication-bridge"}[job and policy], and identify the receiver. {bpref "retained-job-transfer"}[Retention] requires joint transfer at each promised observation. Overlapping protection with stable contents and references can supply coherence.

A receiver can hold only the first output, then only the second. Both transfers succeed, yet the pair is never available, even with no dependencies.
:::

:::theorem "joint-capture-transfer" (parent := "retained-publication-implementation") (uses := "joint-observation-exchange, publication-capture-calls, nix-cited-publication-bridge, named-receipt-transfer") (lean := "Hydra.Store.PublicationRefinement.Joint.Query, Hydra.Store.PublicationRefinement.Joint.check, Hydra.Store.PublicationRefinement.Joint.capture_iff, Hydra.Store.PublicationRefinement.Joint.roots_eq, Hydra.Store.PublicationRefinement.Joint.missing, Hydra.Store.PublicationRefinement.Joint.transfer")
Given a checked selection from one terminal bundle and a successful Nix capture, the projected exchange admits the receipt exactly when destination, label, store directory and selector match, both stores share a namespace, the root set equals the selected artifacts and each receiving row matches origin metadata. Order is immaterial. Names may alias.

Separate receipts for distinct `out` and `dev` cannot complete the exchange even under one label. An accepted joint capture with coherent origin and destination views transfers both roots and their dependencies.

Swapping names can preserve the root set. The request fixes their mapping. Authenticate both messages, bind the receipt to its capture and establish simultaneous availability. An observation label alone cannot establish simultaneity. An old receipt may pass after GC. Later use requires {bpref "nix-publication-recovery"}[fresh evidence or continued protection].
:::

:::theorem "joint-capture-projections" (parent := "retained-publication-implementation") (uses := "joint-capture-transfer, named-output-set-transfer") (lean := "Hydra.Store.PublicationRefinement.Joint.capture_projections, Hydra.Store.PublicationRefinement.Joint.conflicting_rows")
A coherent receiving capture of the entire selection supplies a certificate for each job. Each selected root needs a closed binding whose rows match both the merged capture and that job’s origin. Restrict the roots and rows to those bindings. Every projected certificate describes the same receiving view. The projection theorem uses literal row equality. Fresh live reads normalize reference order. Older retained bindings can agree as observations while still requiring a representation bridge for this theorem.
:::

:::theorem "retained-selection-transfer" (parent := "retained-publication-implementation") (uses := "joint-capture-transfer, nix-retention-registry, publication-capture-calls") (lean := "Hydra.Store.Retention.Registry.observeSelectedWithAttachments, Hydra.Store.PublicationRefinement.Joint.selected_capture, Hydra.Store.PublicationRefinement.Joint.live_row, Hydra.Store.PublicationRefinement.Joint.verified_rows, Hydra.Store.PublicationRefinement.Joint.selected_transfer")
A successful registry read of selected bindings supplies one joint capture. If the caller’s {bpref "joint-capture-transfer"}[selection check] accepts that receipt, the registry destination, observation label, directory of store paths and Nix selector match the query. The roots are exactly the range of the selected answer.

Two recursive metadata queries surround one successful `nix store verify --stdin` call. Its input lists every address in the receipt. Both queries agree with the receipt on identities and reference sets, even when a binding preserves an older reference order.

To conclude transfer, establish a coherent origin. Interpret the final query’s identities and complete direct references in one receiving view. Establish that verification admits the objects at the listed addresses under the caller’s trust policy in that same view. These assumptions give usability and matching dependency closures by {bpref "retained-job-transfer"}[transfer]. The registry lock alone cannot prevent replacement of store contents or a change of trust between commands. Selection provenance and protection after capture remain separate obligations.
:::

:::theorem "managed-retained-read" (parent := "retained-publication-implementation") (uses := "managed-nix-publication, retained-selection-transfer, retained-closure-loss") (lean := "Hydra.Controller.ManagedPublication.nix_observe, Hydra.Store.PublicationRefinement.Joint.VerifiedRead, Hydra.Store.PublicationRefinement.Joint.recordedView_eq, Hydra.Store.PublicationRefinement.Joint.retained_read")
A managed Nix observation returning a pin checks its canonical bytes and the key for the supplied namespace, request, generation and operation. The handle matches the registry destination and directory. The capture uses the configured store selector and path namespace and the tag returned by the observation action.

The final recursive query and the original binding describe the same artifacts and direct reference sets, even if reference order or multiplicity changed. Interpret those registrations faithfully in one receiving view and establish acceptance of the identities at the verified addresses there. The retained roots then reach exactly the same artifacts in that view and in the final query, and the receiver accepts every reachable artifact.

The caller must still identify the physical destination and establish the current dispatch and generation. The authority must bind each operation to an immutable dispatch. Changing only its descriptor leaves the checked key unchanged. A successful read grants no permission to release and provides no interval guarantee. Protect each admitted use through its lifetime.
:::

:::theorem "retained-family-capture" (parent := "retained-publication-implementation") (uses := "retained-selection-transfer, nix-store-replay, artifact-publication") (lean := "Hydra.Store.Retention.FamilyMember, Hydra.Store.Retention.FamilyMember.colocated, Hydra.Store.Retention.FamilySource, Hydra.Store.Retention.Registry.retainFamily, Hydra.Store.PublicationRefinement.Joint.FamilyCheck, Hydra.Store.PublicationRefinement.Joint.retainFamily_read, Hydra.Store.PublicationRefinement.Joint.retainFamily_direct")
For an ordered, nonempty list of singleton outputs, supply each receiving registry, handle and expected artifact. The registries may have different destination labels. They must agree on the directory, Nix tools, store selector and logical store directory. One directory lock covers inspection, joint capture and installation of independent roots under a separate key.

Installation or repair calls the selection check on the exact member handles in order. It requires live registrations and compatible closures. The family records the ordered canonical references and any supplied attachment. Legacy ordinary bindings omit the family field. An explicit null or malformed list fails the binding check. A retry can instead use the same family binding if all its own roots remain registered. This path verifies the joint closure again and can succeed after all members retire. Ordinary preparation cannot take over the key and ordinary resume cannot repair a family.

Both paths return the requested roots in order and supply a verified read at the family registry. Authenticate the name order and its complete coverage, match the artifacts to that order, and interpret verification and the final query at one observation. Direct publication there holds iff one allowed realization supplies all the outputs together.

Deploy cooperating writers that understand family records. Preserve their bindings, store identity, locks and registrations across recovery. The caller must still authenticate the input handles, determine when to release each hold and protect later uses. This local operation does not establish that a remote page performed a joint capture.
:::

In `StoreRetention.lean` two outputs share one dependency and neither reaches the other. Retiring one prevents a new family even while the existing family protects both paths. After both retire and Nix collects garbage, the existing family verifies again. Removing one family link while another pin keeps its target live prevents recovery. Changing the supplied order, directory or handle also prevents reuse.

:::theorem "scheduled-retained-family" (parent := "retained-publication-implementation") (uses := "retained-family-capture, scheduled-shared-publication, named-publication-index-read, named-receiver-observe, named-sender-publication, named-publication-at-capture") (lean := "Hydra.Store.NamedReceipt.Receiver.FamilySelection, Hydra.Store.NamedReceipt.Receiver.FamilyRow, Hydra.Store.NamedReceipt.Receiver.FamilySelection.matchesRow, Hydra.Store.NamedReceipt.Receiver.retainScheduled, Hydra.Store.NamedReceipt.Receiver.ScheduledMember, Hydra.Store.NamedReceipt.Receiver.retainScheduled_read, Hydra.Store.NamedReceipt.Receiver.retainScheduled_direct")
For the {bpref "scheduled-shared-publication"}[scheduled selection], provision one complete ordered list of distinct output names, invocation, job, launch document, derivation, history, scope and receiver. Give each row its authorized order, successful dispatch query, protected sender path and local receiving registry. The adapter checks the {bpref "named-sender-publication"}[first acknowledgment] and issuance under the sender lock. Under each order lock it requires a prior receiver confirmation of the same reference. A prepared record cannot supply it.

These locks end before the {bpref "retained-family-capture"}[joint verification]. Keep the confirmed histories immutable and free of file aliases across this gap. A sibling may retire between reads. Installation and repair must find every member still protected under the common registry lock. The binding fixes the ordered publication entries alongside the source handles. After member retirement a retry requires the same histories and fresh verification of every independent family root.

Supply the original worker reads behind the loaded events to recover the successful dispatches. Align the captured artifacts with the complete authorized order and interpret the capture at one observation of the intended physical store. Direct publication there holds exactly when one allowed realization supplies all those artifacts. This local retention operation can install roots. It leaves the wire observation unchanged. Authenticate the inputs and protect subsequent uses.
:::

The named delivery fixture runs the sender and local receiver with fixture dispatches and pre-staged Nix paths. It rejects a crossed authorization, a prepared receiver record and reversed rows. After both members retire and collection runs, another process recovers the family. A different store containing the same paths and an internally consistent copy of the sender records for another trigger both fail to recover it.

:::theorem "named-family-command" (parent := "retained-publication-implementation") (uses := "scheduled-retained-family, named-sender-publication, retained-family-capture") (lean := "Hydra.Store.NamedReceipt.Receiver.FamilyInput, Hydra.Store.NamedReceipt.Receiver.FamilyPolicy, Hydra.Store.NamedReceipt.Receiver.FamilyPolicy.selection, Hydra.Store.NamedReceipt.Receiver.readFamilyPolicy, Hydra.Store.NamedReceipt.Receiver.familyReport, Hydra.Store.NamedReceipt.Receiver.runFamily, Hydra.Store.NamedReceipt.Receiver.runFamily_read")
On the receiving host run `nix run .#hydra-realization-worker -- --retain-named-family POLICY.json KEY` with an absolute policy path. The operator supplies a protected JSON object with `key`, canonical registry `directory`, logical `receiver`, `first` and `remaining`. The first entry and each entry in the remaining array contain the issuer’s full original `issued` object from the order’s `.issuance` file and an absolute local `ack` path. Supply its original protected sender state with the `.publication` and `.lock` companions. Provision the complete selection independently of the sender. Restrict these inputs to the receiving operator.

The command reads the policy under its lock. A different requested key fails before retention. The worker uses its own local Nix tools. Every input fixes the exact issuer record, order and ACK path for one row of the {bpref "scheduled-retained-family"}[joint capture]. Even a different worker observation tag on the same winning path fails the issuer comparison. A successful response contains `receipt` with the verified roots, closure, reference and observation tag. Its `source` is `members` for installation or repair using all original holds and `existing` for a fresh verification of independent roots.

Keep the immutable policy and sender paths outside the registry, with distinct files and no aliases. Authenticate any provisioned snapshots, the local store and the original issuer’s registration and worker reads. Preserve the named receiving history. The local command does not arrange evidence distribution, reader adoption or release.
:::

The two-output native fixture changes the worker observation tag without changing the exported order. The {ref "scheduled-direct-checks"}[paired delivery guest] exercised a single selected `dev` after sender shutdown. It rejected another job and recovered after loss of the original member link and collection.

:::theorem "named-family-recovered-publication" (parent := "retained-publication-implementation") (uses := "named-family-command, retained-family-capture, named-publication-at-capture, protected-publication-family, compatible-output-observations") (lean := "Hydra.Realization.Interpretation.selectedGraph, Hydra.Realization.joint_of_directed_outputs, Hydra.Store.NamedReceipt.Receiver.ScheduledMember.worker, Hydra.Store.NamedReceipt.Receiver.AdmittedWinner, Hydra.Store.NamedReceipt.Receiver.runFamily_existing")
For a successful {bpref "named-family-command"}[worker reply] reporting `existing`, recover the locked request, its distinct ordered names and the receipt from a fresh verification of the independent hold. Each checked entry identifies the winning derivation and output. Decoding its worker evidence gives the same artifact as the receiving claim, including NAR hash and size.

Supply the authentic original SQLite worker read for each issuance. From that read reconstruct the successful dispatch and selected output. Require the producer to justify the decoded artifact for this dispatch under some realization allowed by the same facts. A request for `dev` alone needs no other output. For several names require any two allowed interpretations to have an allowed extension preserving both sets of defined outputs on those names of this derivation. A policy permitting only one fixed build interpretation satisfies this condition. Policies admitting complete bundles that disagree on a selected output do not.

The finite list then has one admitted witness. Its answers in request order are exactly the captured roots. Interpret the actual verification and final query together at the appointed physical receiving store. Establish accurate registrations and acceptance of the verified artifacts at that observation. The answer is a direct publication there. This conclusion covers just the requested names and that observation. The operator still authenticates the policy and protects subsequent uses.
:::

The {bpref "protected-publication-family"}[incompatible singleton example] admits only bundles whose two outputs agree. Taking one output from each of two different bundles fails joint admission even with both artifacts usable at the same observation.

:::theorem "retained-reference-change" (parent := "retained-publication-implementation") (uses := "retained-selection-transfer") (lean := "Hydra.Store.PublicationRefinement.Joint.changed_reference")
If a dependency row in the first recursive query adds or omits a direct reference relative to the expected table, capture from that same initial state cannot succeed. This comparison also applies outside the selected roots.

The private store fixture gives `dev` a dependency with two direct references. Dropping one edge from the expected dependency row leaves an internally closed table. The first live comparison rejects it. A joint read of the unmodified bindings accepts a different reference order and returns the requested attachments. Releasing the second binding prevents another successful joint read even while the first remains active.
:::

## What the Nix queries establish

:::theorem "nix-direct-closure" (parent := "nix-store-backend") (uses := "nix-store-queries, reference-closure") (lean := "Hydra.Store.Nix.pathName?, Hydra.Store.Nix.Query, Hydra.Store.Nix.references_iff, Hydra.Store.Nix.requisites_iff, Hydra.Store.Nix.closures_eq_iff, Hydra.Store.Nix.closure_of_rows, Hydra.Store.Nix.DirectObservation, Hydra.Store.Nix.DirectObservation.assemble")
The adapter returns an array exactly when the chosen `nix-store` query succeeds with those nonempty output lines. The command uses the configured executable and selector and the requested path. A nonzero exit cannot certify an empty set.

Use the store’s canonical directory. Require each queried address to pass `pathName?` as an immediate child with a store hash and name. This lexical check establishes neither registration nor the identity of the physical store. For example, stock Nix 2.35.6 answered a requisites query for a nonexistent subpath below a store file with the enclosing object’s closure. The supplied subpath itself was absent. Applying the reflexive closure law to that input would be wrong.

Fix one view in which successful direct queries give all and only the outgoing references. Assemble the graph from those answers. For any selection it suffices to supply a successful query for every object reachable in the assembled graph, including each leaf. The computed closure then equals the store closure. This argument uses no recursive query or discovery order.
:::

:::proof "nix-direct-closure"
Every assembled path from a selected root follows actual edges. Conversely the assembled closure contains the roots and is closed under every actual outgoing edge from those vertices. In particular there can be no first omitted edge leading outside that set.

Two graphs have equal closures for every selection iff each edge of either graph is a path in the other, allowing paths of length zero. Apply the equality to singleton selections for necessity. For sufficiency, Mathlib’s `Relation.ReflTransGen.lift'` replaces each step by the corresponding path.

In `StoreRetention.lean`, `dev` references both an intermediate file and one of its leaves. Compare each of four direct queries with the recursive metadata rows, and each requisites answer with the closure computed from those rows. Drop the redundant edge from `dev` to the leaf. Every requisites set stays the same and the shortened table remains closed. Capture rejects it because a direct reference differs.
:::

:::theorem "nix-store-query-closure" (parent := "nix-store-backend") (uses := "nix-direct-closure") (lean := "Hydra.Store.Nix.Observation, Hydra.Store.Nix.Observation.references, Hydra.Store.Nix.Observation.requisites, Hydra.Store.Nix.Observation.no_omission, Hydra.Store.Nix.Observation.compare, Hydra.Store.Nix.disconnected_requisites")
Use the same canonical paths and {bpref "nix-direct-closure"}[direct query premises]. For `--requisites`, assume that discovery starts at the root, expands every reported path and assigns each other path a predecessor discovered earlier. A natural number records the discovery rank. Cycles are allowed.

Then the requisites are exactly the {bpref "reference-closure"}[reflexive transitive closure]. To reconstruct that set from direct queries it suffices to query each reported path in the same view. Answers elsewhere do not matter. Without the decreasing rank, an extra self-referencing path can satisfy both expansion and predecessor checks while remaining unreachable.
:::

:::theorem "nix-audited-requisites" (parent := "nix-store-backend") (uses := "nix-direct-closure, nix-path-info-rows, nix-publication-capture") (lean := "Hydra.Store.PublicationEvidence.referencesAt, Hydra.Store.PublicationEvidence.checkRequisites, Hydra.Store.PublicationEvidence.checkRequisites_sound, Hydra.Store.PublicationEvidence.checkReferences, Hydra.Store.PublicationEvidence.Receipt.auditQueries, Hydra.Store.Nix.DirectCalls, Hydra.Store.Nix.DirectCalls.references, Hydra.Store.Nix.auditQueries_calls, Hydra.Store.Nix.auditQueries_closure, Hydra.Store.Nix.auditQueries_replay")
For one exact root of a captured receipt, the optional audit asks the same selector for requisites and then for the direct references of every returned path, including leaves. On success, the recursive answer is exactly the reflexive transitive closure of the recorded direct rows. Each direct answer agrees with its row as a set. Successful audits of the same root against that receipt return equal path sets even across collection.

For canonical paths, interpret the direct commands in one faithful store view. The audited recursive answer then equals the closure in that view without a separate assumption about recursive discovery. This check compares addresses. It does not reread NAR identities, verify contents or identify the physical store.
:::

:::proof "nix-audited-requisites"
Bound expansion from the root by the answer length. Every newly reached address follows a recorded edge. Require every reported path to have been reached, the root to be included and every reported row to be present and closed under its outgoing addresses. These checks exclude disconnected cycles and omitted children. Trace the successful commands in order and apply the {bpref "nix-direct-closure"}[direct closure law] on the returned paths. A redundant edge omitted from both sources would still escape comparison.

In `StoreRetention.lean`, retain the four-path graph and run private Nix collection. Under the registry lock, move one transitive leaf file aside without changing its registration. The same selector passes the audit before collection, after collection and with the file missing. A fresh capture fails at `nix store verify`. Restoring the file restores verified observation of the same binding. Equal query answers do not establish continuous usability.
:::

:::theorem "nix-audited-selection" (parent := "nix-store-backend") (uses := "nix-audited-requisites, retained-selection-transfer") (lean := "Hydra.Store.PublicationEvidence.requisitesFor, Hydra.Store.PublicationEvidence.exactCoverage, Hydra.Store.PublicationEvidence.exactCoverage_sound, Hydra.Store.PublicationEvidence.Receipt.auditSelection, Hydra.Store.Nix.RequisiteCalls, Hydra.Store.Nix.auditSelection_calls, Hydra.Store.Nix.auditSelection_closure")
For one joint receipt, the optional selection audit checks a recursive answer for every root in order, including repeated paths. The recorded addresses must equal the union of these closures. Every recorded address then has one direct query, even when several roots share it. An extra closed component fails this stronger check.

On canonical paths, interpret all direct answers faithfully at one common receiving cut. The recorded addresses are then precisely the paths reachable from the selected roots at that cut. The {bpref "retained-selection-transfer"}[selection check] still has to match the selected artifact set. The caller must separately authenticate any ordered association of output names, attachments and roots. Neither the queries nor their common selector establish physical identity, trust or availability between observations.
:::

:::proof "nix-audited-selection"
Follow the calls in order. Apply the single-root closure check to each answer and distribute reachability over union. Compare the sorted unique addresses with the table keys. Interpret the direct calls at those keys and apply the closure law on the resulting reachable set.

In `StoreRetention.lean`, two handles select the same input and a third selects an output that depends on it. Omitting the output leaves an incomplete union. Substituting a store with just the input closure under the same selector preserves that input’s audit but fails the output query. Restoring the original store restores the joint audit. Retiring the alias prevents another registry read of all three handles, although the remaining input handle still protects the same address.

For two independent outputs sharing a leaf, alternating between stores that each contain one output and the leaf could answer every query. Neither store needs to contain both outputs. This is why the direct answers need one common interpretation.
:::

:::theorem "nix-store-replay" (parent := "nix-store-backend") (uses := "managed-retained-read, named-receipt-active-retry, retained-selection-transfer, retained-closure-loss") (lean := "Hydra.Store.PublicationRefinement.Joint.Interprets, Hydra.Store.PublicationRefinement.Joint.VerifiedRead.closure, Hydra.Store.PublicationRefinement.Joint.VerifiedRead.replay, Hydra.Store.PublicationRefinement.Joint.named_replay, Hydra.Store.PublicationRefinement.Joint.wrong_store")
A joint registry read cannot answer a request with a different destination, store directory or selector, even for identical metadata. Two successful named observations of one claim with the same reference at one registry decode the same handle and capture with that registry’s selector. Each supplies a verification trace. Neither needs a live worker.

At each read, interpret the final recursive query’s registrations and direct references faithfully. Require the verified paths to remain acceptable in that same view. The two observations then reach identical artifacts. Equal roots and saved metadata already suffice for equality of the reachable sets across different handles. Keeping the second graph fixed, removing accepted objects preserves usability exactly when the loss misses the first reachable set. This models a loss of availability at the second view. It gives no protection between reads.
:::

The `delivery-routes` check compares direct and recursive queries for an unselected ancestor, the selected output and its dependency. The leaf has no references and one requisite. After transfer, the worker and receiver agree on the selected closure, but the worker selector fails a check of the receiving binding. The receiver reports the ancestor absent. Direct and file cache trials recheck the receiving closure after source collection and with the source offline. After receiving release and collection, both query forms fail for each collected path.

:::definition "nix-store-protection" (parent := "nix-store-backend") (uses := "retained-selection-transfer, retained-routes") (lean := "Hydra.Store.PublicationRefinement.Joint.required, Hydra.Store.PublicationRefinement.Joint.Present, Hydra.Store.PublicationRefinement.Joint.Protected, Hydra.Store.PublicationRefinement.Joint.promise")
Start at the final receiving observation of one joint registry capture. Promise its destination the exact selected closure through an inclusive last cut. Include every cut owed to the caller. Ignore unrelated rows of a closed metadata table.

Before each transition require every selected root to be reachable from a currently protected root. An ancestor can cover several selected outputs. Allow protection to change hands. Require the store to preserve exact registrations and complete outgoing addresses for registered objects reachable from those active roots through that transition. This condition leaves acceptance under the caller’s policy separate.
:::

:::theorem "nix-store-interval" (parent := "nix-store-backend") (uses := "nix-store-protection, nix-store-replay, joint-capture-transfer") (lean := "Hydra.Store.PublicationRefinement.Joint.present_of_coherent, Hydra.Store.PublicationRefinement.Joint.Present.transfer, Hydra.Store.PublicationRefinement.Joint.Present.transfer_iff, Hydra.Store.PublicationRefinement.Joint.Present.next, Hydra.Store.PublicationRefinement.Joint.kept_iff, Hydra.Store.PublicationRefinement.Joint.selected_interval, Hydra.Store.PublicationRefinement.Joint.temporary_loss")
A successful joint registry read identifies its destination, selector, verification input and final recursive query. Interpret all registrations, direct references and verification in one initial view. With {bpref "nix-store-protection"}[continuous protection], the selected graph remains registered at every cut. The exact promise holds iff no reachable artifact loses acceptance at any step. At each cut, acceptance of the entire reachable set is equivalent to transfer from the recorded graph, with every declared address resolved.

The {bpref "joint-capture-transfer"}[selection check] still has to match this receipt to the intended output names. The registry lock does not cover later cuts.
:::

:::proof "nix-store-interval"
Restrict the recorded certificate to reachable objects. Follow each declared address to its registered artifact. Coverage of a selected root extends along every such path, so the next view retains the registration and outgoing addresses of every required object. Induct over cuts and use initial acceptance. With identical endpoint views and all roots protected, withdrawing acceptance for one reachable object only at cut one defeats the promise through cut two.

In `ManagedNixHandover.lean`, give a selected output and its input separate bindings. Observe both together, then temporarily substitute an empty registration database at the same selector in the private store. The paths and historical reference remain. The joint read cannot certify them. Restoring the database restores the same observation. Releasing only the input binding then prevents another joint read even though the output’s root keeps the input registered through collection. Releasing the final root permits collection of both.
:::

:::theorem "nix-retained-destination-reader" (parent := "nix-store-backend") (uses := "joint-artifact-capabilities, retained-selection-transfer, nix-audited-selection") (lean := "Hydra.Store.Retention.ReadContext, Hydra.Store.Retention.ReadFailure, Hydra.Store.Retention.Registry.withSelectedObservation, Hydra.Store.PublicationRefinement.Joint.selected_observation, Hydra.Store.Retention.destinationReader, Hydra.Store.Retention.destinationReader_result, Hydra.Store.Retention.outgoing, Hydra.Store.Retention.destinationReader_transfer")
The Nix {bpref "joint-artifact-capabilities"}[destination reader] takes a local registry, handles and an observation tag. It refuses another destination. It reads all the handles together and compares the exact set of resulting artifacts with the request. An unavailable joint binding and a different root set give distinct uncertain results. Neither means an object is absent. An I/O error interrupts the call.

Each success gives the full receiving receipt as its revision. Its declared references, resolution and acceptance describe the recorded registrations. Under one registry lock the reader captures the selected roots, checks canonical addresses and runs the {bpref "nix-audited-selection"}[selection audit]. Cooperating releases wait or report busy until that lock ends. Interpret the final registered identities, verification under the caller’s trust policy and all direct queries at one cut of the intended physical store. Then every certified artifact is accepted there with exactly those direct references. A coherent source receipt agreeing on all identities and reference sets establishes transfer for the requested roots.

The read needs no source receipt. Its caller authenticates any source comparison and the mapping of names to artifacts. Permuting two names preserves the requested set. A slow Nix query can delay other operations on this registry. Protect later uses separately.
:::

:::proof "nix-retained-destination-reader"
Recover the {bpref "retained-selection-transfer"}[joint capture] and the direct calls from the successful read. Match each saved row to a live registration by path, NAR hash and size. Its address was sent to verification. Resolve that same address in the common observation to interpret the direct answer. This supplies the outgoing edges without assuming completeness of the recursive query. Match the source rows by reference set, allowing an older enumeration order.

In `StoreRetention.lean`, three handles select two artifacts. Changing only one NAR size, asking for a strict subset or releasing an alias prevents certification. While a stock direct query is paused, a competing release of the selected alias reports busy. Collection preserves the independently rooted artifact. An injected query failure releases the lock and a fresh audit can finish. Releasing the alias afterward prevents certification even though the other handle keeps the same bytes. A store replacement holding only the input also prevents the joint read.
:::

## Store assumptions still to establish

:::theorem "nix-store-refinement" (parent := "nix-store-backend") (uses := "nix-store-query-closure, nix-audited-selection, nix-retained-destination-reader, nix-path-info-rows, reference-closure, nix-store-interval, nix-publication-capture, nix-cited-publication-bridge, retained-selection-transfer, managed-retained-read, named-cache-installation, named-journal-release-interval") (tags := "open-obligation")
*Open obligation.* Establish complete direct references at the intended store. For successful {bpref "nix-audited-requisites"}[audits], this suffices for the recursive answer on canonical paths. For a {bpref "nix-audited-selection"}[selection audit], establish one receiving cut for all direct calls. The {bpref "nix-retained-destination-reader"}[retained destination reader] runs this audit. Ordinary queries and captures do not run either audit.
Establish the {bpref "nix-store-query-closure"}[query premises] and {bpref "nix-store-replay"}[replay premises] for the deployed Nix process and its trust policy. Bind each selector and registry history to the intended physical store. A restored registry and matching bytes at a replacement store can preserve all the observed labels.

Relate paths and all outgoing references to one store observation. The {bpref "nix-cited-publication-bridge"}[bridge] derives usability under coherence. The {bpref "managed-retained-read"}[managed read] and {bpref "named-cache-installation"}[cache installation] still need one interpretation of each receiving verification and its final registrations. Combine separate reads only under a store guarantee, such as a retained root preserving its accessible closure. The {bpref "named-journal-release-interval"}[guarded source release] derives coverage from lock exclusion and registration stability during that operation. Interval claims require usability throughout. Establish the {bpref "nix-store-interval"}[per-transition coverage] from real registrations and collector behavior through handoff, interruption, release and replacement. Preserve trust at every promised cut.
:::
