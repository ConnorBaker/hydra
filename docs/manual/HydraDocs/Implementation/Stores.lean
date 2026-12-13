import Hydra.Agent
import Hydra.Agent.NixExecutionBoundary.OutputRoot
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLiteManagedRetention
import Hydra.Controller.ManagedPublication
import Hydra.Controller.ManagedPublication.Reclaim
import Hydra.Controller.NamedDelivery
import Hydra.Controller.NamedDelivery.Command
import Hydra.Controller.NamedDelivery.Confirmation
import Hydra.Controller.NamedDelivery.Core
import Hydra.Controller.NamedDelivery.Issuance
import Hydra.Controller.NamedDelivery.Issue
import Hydra.Controller.NamedDelivery.Issue.Delivery
import Hydra.Controller.NamedDelivery.SQLite.Registration
import Hydra.Controller.NamedDelivery.SQLite.Worker
import Hydra.Controller.NamedRetention
import Hydra.Controller.RetainedPublication
import Hydra.Denotation.JobPublication.Retained
import Hydra.Store.DerivationFootprint
import Hydra.Store.DerivationReplica
import Hydra.Store.DerivationReplica.Advertised
import Hydra.Store.DerivationReplica.SQLite
import Hydra.Store.NamedReceipt
import Hydra.Store.NamedReceipt.Handoff
import Hydra.Store.NamedReceipt.Probe
import Hydra.Store.NamedReceipt.Receiver
import Hydra.Store.NamedReceipt.Recovery
import Hydra.Store.NamedReceipt.Report
import Hydra.Store.Nix
import Hydra.Store.PublicationEvidence
import Hydra.Store.PublicationEvidence.Capture
import Hydra.Store.PublicationRecovery
import Hydra.Store.PublicationRefinement
import Hydra.Store.PublicationRefinement.Joint
import Hydra.Store.PublicationTransfer
import Hydra.Store.Realization
import Hydra.Store.RealizationRefinement
import Hydra.Store.Retention
import Hydra.Store.VerifiedTransfer
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Nix builds and artifact stores" =>

Nix can realize a selected output in the worker’s store. To establish whether another store can supply it, follow the {ref "named-result-handoff"}[handoff] and the {ref "scheduled-receiver-checks"}[receiver checks]. The {ref "joint-observation-protocol"}[joint observation] explains why separate receipts can leave availability of the whole selection unknown.

# Nix realization adapter
%%%
tag := "nix-realization-adapter"
%%%

The Lean agent invokes Nix for one specified output and supplies the build observations used by the {ref "realization-interface"}[realization interface]. The same observation code can interpret the result of a one-hop dynamic build.

:::group "nix-realization-backend"
Nix realization
:::

:::definition "nix-realization-observations" (parent := "nix-realization-backend") (uses := "derivation-json-observations, dynamic-output-lookup") (lean := "Hydra.Store.Realization.observeBuild, Hydra.Store.Realization.Bundle.interpretation, Hydra.Store.Realization.Bundle.generatedDerivation?, Hydra.Store.Realization.observeGeneratedBuild")
Given a successful single-derivation build report and a derivation document from the selected store, the Lean adapter checks the derivation path, the declared output names, and any paths already present in the document. The reported paths form a partial interpretation for that one derivation. For one generated derivation, it checks the producer path, selected output, and generated path against the earlier bundle and a document listing the generated derivation.
:::

:::definition "nix-realization-agent" (parent := "nix-realization-backend") (uses := "nix-realization-observations") (lean := "Hydra.Agent.realize")
For a reported derivation and one selected output, the Lean agent obtains the derivation document and invokes Nix in the selected store. It checks that the successful build report contains that output and agrees with any path known from the report or document. The result is a bundle scoped to the build's store. Availability is checked by a separate store query.
:::

:::theorem "nix-generated-build-identity" (parent := "nix-realization-backend") (uses := "nix-realization-observations") (lean := "Hydra.Store.Realization.observeGeneratedBuild_sound")
If observing the build of a generated derivation succeeds, the returned derivation path is exactly the producer output identified as a derivation in the supplied document. The child bundle preserves the producer's store client and store directory. The theorem relates the supplied observations. The adapter proof still needs to establish their origin and admissibility.
:::

:::theorem "nix-generated-path-coherence" (parent := "nix-realization-backend") (uses := "nix-generated-build-identity, compose-output-lookups") (lean := "Hydra.Store.Realization.Bundle.selectOutput_sound, Hydra.Store.Realization.Observations.accept_output_iff, Hydra.Store.Realization.observeGeneratedChain_sound, Hydra.Store.Realization.observeGeneratedChain_output")
The accepted path observations form one partial interpretation of the generated chain. Extending it adds the reported named outputs and rejects a conflict with an earlier binding. Observing the chain and selecting an output agrees with lookup in that interpretation. The origin, admissibility, artifact bytes, and destination require evidence beyond path coherence.
:::

:::theorem "nix-realization-refinement" (parent := "nix-realization-backend") (uses := "nix-generated-build-identity, realization-witness, nix-generated-path-coherence") (tags := "open-obligation")
*Open obligation.* Interpret an external Nix realization as one admissible witness for the requested derivation and its named output bundle. Generated derivation lookup interprets the selected output in that witness as the next derivation identity. Establish that repeated requests to the adapter used to discharge one demand compose in a coherent interpretation. The {bpref "nix-exact-publication-selection"}[single-origin selector] checks the generated chain and reads every requested output from one terminal build report. Its interpretation still needs the deployment's account of build provenance and admissibility.
:::

# Nix artifact store adapter
%%%
tag := "nix-store-adapter"
%%%

The Nix client provides store queries and transfer operations for the {ref "artifact-store-interface"}[artifact store interface]. Callers select the store for each query and the source and destination for each transfer.

:::group "nix-store-backend"
Nix store queries and transfer
:::

:::definition "nix-store-queries" (parent := "nix-store-backend") (lean := "Hydra.Store.Nix.Client, Hydra.Store.Nix.Client.references, Hydra.Store.Nix.Client.requisites, Hydra.Store.Realization.Bundle.requisitesAt")
For a requested path and selected store, Lean asks Nix for its immediate references or its transitive requisites. The requisite query for a named output uses the output path from its build bundle and the supplied store client. A reference query can succeed with an empty result. A failed process is reported as a query error.
:::

:::definition "nix-output-transfer" (parent := "nix-store-backend") (uses := "nix-realization-observations") (lean := "Hydra.Store.Nix.Client.copyTo, Hydra.Store.Realization.Bundle.copyTo")
The adapter selects a named output from a bundle and asks Nix to copy that path and its references from the build's store to an explicitly selected destination. Nix enforces its signing and trust settings. The command's outcome and the destination's available paths are observed through separate operations.
:::

:::definition "nix-derivation-handoff" (parent := "nix-store-backend") (uses := "nix-realization-agent") (lean := "Hydra.Store.Nix.Client.copyDerivationTo, Hydra.Agent.realizeFrom")
The agent accepts an admitted derivation and one output name with separate selectors for the evaluation and build stores. Both stores must use the same store namespace. When the selectors differ, the agent asks Nix to copy the derivation itself and its referenced closure to the build store, under the configured trust policy. It then reads the derivation and checks the named build result in that store. A failed copy can leave objects registered there. Observing the resulting output at a publication destination remains a separate operation.
:::

In the {ref "verification"}[registration VM fixture], `nix copy --derivation` exports the derivation closure from the evaluator daemon to a signed `file://` cache. The worker uses ordinary Nix store selectors to copy from the same cache over HTTP into its separate local build store. This path works with stock Nix store transports. See {ref "candidate-nix-backends"}[candidate worker and store capabilities] for optional Nix gRPC store plugins.

## What does the destination check establish?

:::definition "nix-publication-capture" (parent := "nix-store-backend") (uses := "nix-store-queries, reference-closure-certificate") (lean := "Hydra.Store.PublicationEvidence.capture, Hydra.Store.PublicationEvidence.checkClosure_sound, Hydra.Store.PublicationEvidence.sameMetadata_lookup, Hydra.Store.PublicationEvidence.Receipt.usable")
The checker compares exact roots and resolves every reference of the captured table. The adapter asks Nix to verify NAR contents and configured trust for all captured paths. A second read detects visible metadata drift. An optional origin table requires matching resolved identities throughout the closure. Given one coherent observation satisfying the interpretation premises, Lean proves usability at that destination. Retention needs a further observation or promise.
:::

:::theorem "publication-capture-calls" (parent := "nix-store-backend") (uses := "nix-publication-capture") (lean := "Hydra.Store.PublicationEvidence.Command, Hydra.Store.PublicationEvidence.Query, Hydra.Store.PublicationEvidence.capture_calls, Hydra.Store.PublicationEvidence.capture_result")
A successful capture preserves the caller’s scope, the client’s store selector and the requested roots in order, including repetitions. Two recursive `path-info` calls on all those roots returned equal parsed tables. The table also equals any supplied expectation. Between the reads, one `store verify --stdin` command received every address in the first table and returned exit code zero.

A provider could report unchanged metadata while checking the first object, removing it and then checking the second. Even this call sequence needs an independent guarantee that both objects were available together.
:::

## Estimating and staging build inputs

:::theorem "derivation-footprint-estimate" (parent := "nix-store-backend") (uses := "nix-publication-capture") (lean := "Hydra.Store.DerivationFootprint.missing, Hydra.Store.DerivationFootprint.missing_eq_some_iff, Hydra.Store.DerivationFootprint.missing_zero_iff, Hydra.Store.DerivationFootprint.estimate, Hydra.Store.DerivationFootprint.estimateGroup")
Given a list of required rows and a table of local registrations, the comparison returns a number exactly when each local match agrees on NAR hash, size and direct references. Repeated rows contribute repeatedly. The number sums uncompressed NAR sizes for the absent rows. With positive source sizes, zero means every required row has an exact match.

The worker starts all distinct derivation roots together and follows direct references in batches. It expands each path once and queries the destination once for their union. A shared input contributes once. Different paths with equal NAR hashes count separately. A successful local query must answer every request. Only an explicit JSON null counts as absent. Present registrations must include their references in the local store and the total must fit in 64 unsigned bits. A failed query, truncated answer or conflict makes the estimate unavailable. These are Nix adapter checks. A missing file can still have a registration, so zero cannot replace verification at launch.

The score excludes build products outside the derivation’s reference closure, wire compression, cache verification and retries. For example, a managed worker may fetch every remote archive to verify its launch source even though no paths are missing. The observer can contact the cache for metadata. It performs no staging or archive verification. The operator must establish common source identity, the association with the intended destination store and freshness of the observations.
:::

:::theorem "nix-verified-derivation-replica" (parent := "nix-store-backend") (uses := "nix-derivation-handoff, nix-publication-capture, iets-derivation-correspondence") (lean := "Hydra.Store.DerivationReplica.Origin, Hydra.Store.DerivationReplica.observe, Hydra.Store.DerivationReplica.stage, Hydra.Store.DerivationReplica.Receipt.confirms, Hydra.Store.DerivationReplica.Receipt.metadata_eq, Hydra.Agent.realizeFromReplicas")
An exact derivation closure observed at the provisioned evaluation origin allows a worker to recover the same derivation through another store after the origin becomes unavailable. The adapter checks independently configured sources against the original NAR identities and reference table, copies the derivation and verifies the receiving closure. Lean proves agreement for every registered address and usability in a coherent receiving view. The worker then uses its own store for realization. The deployment supplies the origin attribution, preservation of the origin witness, replicas, and local availability between verification and use. The adapter exposes failed source attempts. Placement, storage of the witness, and retry after a build starts belong to the caller.
:::

:::definition "advertised-derivation-staging" (parent := "nix-store-backend") (uses := "nix-verified-derivation-replica") (lean := "Hydra.Store.PublicationEvidence.advertiseAt, Hydra.Store.DerivationReplica.AdvertisedReceipt, Hydra.Store.DerivationReplica.stageAdvertised")
A direct worker can stage a reported derivation using the recursive metadata advertised by a provisioned cache. Only the receiver supplies a contents receipt. The operator binds the cache and store namespace to the intended publisher. The client’s view may include cached metadata. Nix can accept a content address without a signature.
:::

:::theorem "nix-advertised-staging-trace" (parent := "nix-store-backend") (uses := "advertised-derivation-staging, nix-publication-capture") (lean := "Hydra.Store.DerivationReplica.stage_trace, Hydra.Store.DerivationReplica.Observed, Hydra.Store.DerivationReplica.stage_checks, Hydra.Store.DerivationReplica.AdvertisedReceipt.metadata_eq")
A successful staging call uses the same store directory at both endpoints. The source advertises the reported derivation. The worker requests a copy of that derivation between the source check and an independent capture at the configured receiving store. At each endpoint, the adapter passes every path from its first metadata read to Nix verification. A second read agrees with the first. The source command uses `--no-contents`. The receiving command checks contents too, including paths already present. The two tables agree at every address, including hashes, sizes and direct references.
:::

The successful call identifies the source client and arguments supplied to Nix. The returned registration data alone cannot establish that attribution. The source can lack an archive or change between observations. Nix may reuse local data. A completed copy request supplies no measure of bytes transferred.

:::theorem "nix-advertised-staging-closure" (parent := "nix-store-backend") (uses := "nix-advertised-staging-trace, derivation-footprint-estimate") (lean := "Hydra.Store.DerivationReplica.stage_confirms, Hydra.Store.DerivationReplica.AdvertisedReceipt.none_missing, Hydra.Store.DerivationReplica.AdvertisedReceipt.missing_body")
Suppose the receiving store gives a coherent view of its captured table. Then the reported derivation path resolves to the advertised artifact and its entire reference closure is usable there. The proof requires no continuing availability at the source. Using just the two observed tables, the missing registration score is zero.

Keep those tables and the same address resolution but remove one direct dependency from the accepted artifacts. The score remains zero even though the closure is unusable. The deployment must bind the advertisement to the intended evaluator and keep the receiving closure available until use.
:::

:::definition "nix-durable-derivation-origin" (parent := "nix-store-backend") (uses := "nix-verified-derivation-replica") (lean := "Hydra.Store.DerivationReplica.SQLite.openRegistry, Hydra.Store.DerivationReplica.SQLite.Registry.record, Hydra.Store.DerivationReplica.SQLite.Registry.load")
The direct CLI stores the canonical admitted report with its source attribution, exact output selection, and verified closure in a protected SQLite registry. The registry binds its provisioned primary and store namespace. A new recording checks the primary before inserting the witness. A replay uses the first committed witness and rejects a different attribution. Cold recovery checks that binding and the recorded closure before verifying any of the configured sources. Recovery depends on the SQLite file surviving, the primary selector consistently identifying the provisioned origin at capture, and the worker retaining the closure until use.
:::

`hydra-run agent record-origin NIX NIX-STORE ORIGIN STORE-DIR SQLITE DATABASE KEY` reads an admission emitted by `hydra-run schedule`. Feed the same admission to `hydra-run agent from-replicas NIX NIX-STORE WORKER STORE-DIR SQLITE DATABASE KEY ORIGIN [REPLICA ...]` to realize through the supplied stores in order. An empty list uses the primary. With a replica list, the original selector identifies the durable binding and can stay unreachable during staging. Managed gateway workers keep their existing launch and settlement authorities.

## Transferring selected outputs

:::theorem "nix-verified-output-transfer" (parent := "nix-store-backend") (uses := "nix-output-transfer, nix-publication-capture") (lean := "Hydra.Store.VerifiedTransfer.copy, Hydra.Store.VerifiedTransfer.Receipt.confirms, Hydra.Store.VerifiedTransfer.Receipt.metadata_eq")
Given the expected exact identity of a selected output, the adapter checks the realization bundle, captures the verified origin closure, copies through Nix, and verifies the receiving closure against the origin table. A receipt preserves the selected binding and the per-address metadata of both captures. Coherent observations justify usability at the destination. An output path alone supplies no expected NAR identity, and a receipt makes no later retention promise.
:::

:::definition "nix-exact-publication-selection" (parent := "nix-store-backend") (uses := "nix-generated-path-coherence, nix-publication-capture") (lean := "Hydra.Store.PublicationRefinement.exactView, Hydra.Store.PublicationRefinement.exactView_output, Hydra.Store.PublicationRefinement.select, Hydra.Store.PublicationRefinement.Selected.output_origin, Hydra.Store.PublicationRefinement.checkDestination, Hydra.Store.PublicationRefinement.agreesOnRows_lookup")
Resolve reported paths through one origin metadata table in the checked build's store. The path resolution gives an exact NAR identity. A generated step must use that exact identity and a derivation from the checked transcript. Every selected name must appear in the same terminal report. The receiving capture must identify the expected scope and selector, cover precisely those selected roots, and agree with the origin on the metadata and references of every receiving object. Intermediate derivation objects may remain at the origin.
:::

:::theorem "nix-cited-publication-bridge" (parent := "end-to-end") (uses := "nix-exact-publication-selection, attributed-job-publication") (lean := "Hydra.Store.PublicationRefinement.checkDestination_usable, Hydra.Store.PublicationRefinement.checkDestination_scope, Hydra.Store.PublicationRefinement.Selected.cited_realization, Hydra.Store.PublicationRefinement.Selected.cited_publication")
A checked Nix selection and matching receiving capture justify the published outputs of a historical job. The caller establishes that the job requests this root, that its policy admits the fixed origin view and generated derivation classifications, and that the receiving table describes one coherent observation. The proof supplies one joint realization and a closed certificate for the same exact artifacts. This establishes usability at the capture. A retention promise requires further evidence.
:::

## Retaining and releasing GC roots

:::group "retained-publication-implementation"
Retained publication
:::

:::definition "nix-retention-registry" (parent := "retained-publication-implementation") (uses := "nix-publication-capture") (lean := "Hydra.Store.Retention.openLocal, Hydra.Store.Retention.Retained.usable")
The local Nix adapter binds a verified closure to an immutable operation, installs its GC roots, and checks registration and the exact closure again. Process restart recovers unfinished preparations when filesystem state survives. A tombstone prevents new retention for a released operation, and reserved root names exclude delayed installation. The deployment must preserve the registry and its tombstones, protect the root namespace, and supply the same local store and trust configuration. Persistence across power or storage loss requires a further guarantee. Collection before root installation requires exact rematerialization.
:::

:::theorem "nix-publication-recovery" (parent := "retained-publication-implementation") (uses := "nix-exact-publication-selection, nix-retention-registry, artifact-publication, completion-without-publication, store-retention-release") (lean := "Hydra.Store.PublicationRecovery.checkRecovery, Hydra.Store.PublicationRecovery.checkRecovery_destination, Hydra.Store.PublicationRecovery.usable_after_collection_iff, Hydra.Store.PublicationRecovery.endpoint_checks_allow_gap")
Suppose the destination check passed for a selection but the reply was lost. Preserve the receiving capture, operation key and reference under a stable authority. Recovery checks that key and reference, the destination, store namespace, selector, requested observation tag, ordered root paths and receiving metadata. A matching retention observation passes the destination check for the original selection with the requested tag, even if the origin is now offline.

Given a coherent receiving view with fixed declarations and resolutions, removing artifacts preserves usability of the selected outputs exactly when removal misses their joint transitive closure. The proof exhibits a gap in usability by making the accepted set empty between two observations with the same accepted artifacts. The checks establish neither observation timing nor permission to release the source.
:::

:::definition "nix-retained-publication-composition" (parent := "retained-publication-implementation") (uses := "retained-publication-runner, nix-retention-registry, sqlite-evidenced-completion") (lean := "Hydra.Controller.RetainedPublication.nixRetention")
The tested composition uses the local Nix retention registry and SQLite completion evidence. Process restart recovers the exact reference when their state is preserved. The owner of release authority must defer release across outstanding guarded completion and any promised retention period.
:::

:::definition "sqlite-retention-authority" (parent := "retained-publication-implementation") (uses := "managed-publication-retention, sqlite-evidenced-completion") (lean := "Hydra.Completion.SQLiteManagedRetention.openStore")
The opt-in completion history and its reference lifecycle share one SQLite authority. A fresh success checks the exact open reference against the winning grant and requires a recorded confirmation of live retention. Retirement checks whether the staging grant can still resolve, including while its preparation awaits confirmation. After that grant settles or is superseded, the retirement transaction closes new hold admission and reports readiness only after all admitted holds end. Exact historical success remains readable. Keep the history, hold end markers, and close records intact across recovery.
:::

:::definition "managed-nix-publication" (parent := "retained-publication-implementation") (uses := "sqlite-retention-authority, nix-retention-registry, retained-publication-runner") (lean := "Hydra.Controller.ManagedPublication.run, Hydra.Store.Retention.Registry.reserve, Hydra.Controller.ManagedPublication.nixPreparation, Hydra.Controller.ManagedPublication.nixReleaser")
The controller records the immutable reference, stages it with completion authority, then installs and observes its root before resolving. Loss before staging can leave a manifest without a root. An acknowledged retirement names the exact owner. The reclaimer checks that owner against the Nix registry namespace and fences later root installation. An uncertain physical release can retry the same retirement and effect. Nix garbage collection still accounts for independent roots and shared dependencies.

The {bpref "retention-release-authority-refinement"}[correspondence obligation] includes the authority's actual transactions and Nix's root arbitration. Deployments must give each scope an exclusive registry namespace, supply an exact policy for ending holds, and preserve both authorities. The ordinary publication reader exposes a point observation. A workload that needs an interval must explicitly arrange a hold.
:::

:::theorem "managed-release-acknowledgment" (parent := "retained-publication-implementation") (uses := "managed-nix-publication, managed-publication-retention") (lean := "Hydra.Completion.ManagedRetention.reclaim_ready_iff, Hydra.Completion.ManagedRetention.reclaim_blocked, Hydra.Controller.ManagedPublication.nix_reclaim_iff")
If retirement declines release, reclamation returns that status unchanged. Reclamation returns `ready` for an owner exactly when retirement names that owner and the backend then acknowledges release of the same reference for that owner. With the Nix adapter the reference must decode to a handle keyed by the configured namespace, owner key and operation. The release authority must return true for that handle.
:::

The acknowledgment alone leaves physical collection and the safety of other consumers open.

## Handing a named result to another store
%%%
tag := "named-result-handoff"
%%%

Use {ref "named-retention-deployment"}[worker retention] to protect a completed result. For {ref "named-receipt-deployment"}[manual import], arrange the cache upload and carry the evidence to the receiver. Alternatively, provision the same order at both sites and run the {ref "named-delivery-deployment"}[delivery command]. It coordinates the upload and receiving checks for one selected output. The {ref "scheduled-niks3-checks"}[niks3 example] exercises both routes.

:::definition "named-worker-retention" (parent := "retained-publication-implementation") (uses := "headless-named-realization-consumer, managed-nix-result-recovery, nix-retention-registry") (lean := "Hydra.Completion.ResourceReservedSQLite.recordedGrant, Hydra.Controller.NamedRetention.retain")
The worker’s `--retain-named` command checks the winning named SQLite grant, its successful terminal assignment and a retired, quiescent claim at the original execution boundary. It relies on that trusted boundary to recover the joined result, checks the selected output and verifies its current local closure. The registry binds an indirect root to the ledger history, request and generation. A retry can require the same reference.

By default, collection can remove the output before this command runs. A successful check establishes local retention under the registry's rules. It neither settles a charge nor publishes the output to a browser or another store.
:::

:::definition "named-output-handover" (parent := "retained-publication-implementation") (uses := "named-worker-retention, managed-local-nix-execution") (lean := "Hydra.Agent.NixExecutionBoundary.OutputRoot.reserve, Hydra.Agent.NixExecutionBoundary.OutputRoot.check, Hydra.Agent.NixExecutionBoundary.OutputRoot.present, Hydra.Agent.NixExecutionBoundary.OutputRoot.release, Hydra.Store.Retention.Registry.withRetained, Hydra.Store.Retention.Registry.observeReference, Hydra.Controller.NamedRetention.retain")
A named SQLite worker can set `managedNix.retentionDirectory` to the absolute path of its retention registry. In this mode, after admission and successful derivation inspection, the executor reserves a separate fresh directory for that occurrence under the execution boundary. The build uses `--out-link` there. A protected success requires the selected output's link to be registered with Nix for the learned path. The retained success records the protection mode. Recovery requires that same mode.

The `--retain-named` command requires the configured registry path. It verifies the closure and installs or recovers the registry root. Under the lock shared with registry release, it checks the exact binding and active roots again before removing the provisional link. An interruption can leave both roots in place. If the provisional link is already absent, a retry needs the exact active registry binding. A manifest alone cannot supply it.

Keep one fixed, operator-controlled registry history and local store per execution boundary. Preserve the ledger, boundary, reserved directories and registry across restarts. Protection begins when Nix registers the provisional root. It relies on Nix honoring registered roots and on exclusive control of the links. An uncertain build can leave a link behind. The first NAR observation can still follow completion. This mechanism does not detect earlier replacement or protect against storage loss.
:::

:::definition "named-receipt-recovery" (parent := "retained-publication-implementation") (uses := "named-worker-retention, nix-retention-registry, nix-publication-capture") (lean := "Hydra.Store.PublicationEvidence.checkAdvertisement, Hydra.Store.NamedReceipt.encode, Hydra.Store.NamedReceipt.decode, Hydra.Store.NamedReceipt.Claim.key, Hydra.Store.NamedReceipt.Claim.destination, Hydra.Store.NamedReceipt.receive, Hydra.Store.NamedReceipt.observe")
An operator can carry the worker’s full receipt and separately selected reference to another store. Protect their association with the intended ledger, request and generation. A registry reference identifies a binding but cannot authenticate the receipt. The receiver checks the reference, one selected artifact and its closure. It derives a local key from the worker key and binds the destination to the worker reference.

For a new or pending binding, `--receive-named` compares the cache’s advertised closure with the authenticated worker receipt and checks Nix trust without reading archive contents. Nix can reuse local paths during the copy. The receiver checks Nix trust locally and compares verified local contents and declared direct references against the worker evidence before requesting retention. This says nothing about whether the cache can still serve a reused archive. A failed attempt can leave unrooted paths. With the same registry and store, a retry can recover a matching active binding without the cache. A missing root can leave a pending binding that another receive can repair. A released binding or one that disappears between lookup and observation causes the command to fail.

Keep the receiver’s own reference. With that reference and the original worker evidence, `--observe-received` checks active retention locally without contacting the cache or reinstalling a missing root. Neither command changes job completion or releases the worker’s root.
:::

:::theorem "named-receipt-handoff" (parent := "retained-publication-implementation") (uses := "receipt-handoff-session, named-receipt-recovery") (lean := "Hydra.Store.NamedReceipt.Handoff.request, Hydra.Store.NamedReceipt.Handoff.answer, Hydra.Store.NamedReceipt.Handoff.Corresponds, Hydra.Store.NamedReceipt.Handoff.receive_returns, Hydra.Store.NamedReceipt.Handoff.observe_returns, Hydra.Store.NamedReceipt.Handoff.other_source")
Each successful Lean receive or observe call yields a possible projected acknowledgment and a legal caller trace. The subject fixes the source operation, worker reference, receiving directory, selected roots and all closure metadata lookups. An acknowledgment for a different worker reference cannot answer this request even for the same artifact. Observation also checks the supplied receiving reference byte for byte.

The caller must authenticate the worker receipt and select the receiver. A directory can recur on another host. The worker key identifies the ledger history, request and generation. Attribution to a named output, grant assignment and delivery attempt remains external. The {bpref "receipt-handoff-retry"}[retry argument] assumes the registry preserves the installed binding. These return laws leave physical message delivery, observation freshness and later availability open.
:::

:::theorem "saved-receipt-recheck" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff") (lean := "Hydra.Store.NamedReceipt.Handoff.matchesReport, Hydra.Store.NamedReceipt.Handoff.Saved, Hydra.Store.NamedReceipt.Handoff.checkSaved, Hydra.Store.NamedReceipt.Handoff.Saved.ack, Hydra.Store.NamedReceipt.Handoff.Saved.corresponds, Hydra.Store.NamedReceipt.Handoff.recheck, Hydra.Store.NamedReceipt.Handoff.recheck_returns")
A caller can ask `hydra-worker --recheck-received DIRECTORY RECEIPT.json SOURCE_REFERENCE SAVED.json` to validate a saved receiving report against trusted worker evidence and observe the same binding locally. The saved JSON value must match the selected closure and a canonical reference for the intended registry. A successful recheck admits both exchanges in the caller model with the same receiving reference. The live reply carries its own observation tag.

A stale report from a replaced registry at the same directory can pass the first check and fail the live observation. Changing only the nonempty tag need not invalidate the binding. The checks leave the prior response's origin and occurrence open. The caller still chooses the receiving authority, authenticates and transports evidence, provisions any transfer source and persists the report.
:::

:::theorem "named-receipt-active-retry" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff, publication-capture-calls") (lean := "Hydra.Store.NamedReceipt.Handoff.Tagged, Hydra.Store.NamedReceipt.Handoff.active_capture, Hydra.Store.NamedReceipt.Handoff.observe_active, Hydra.Store.NamedReceipt.Handoff.receive_retry, Hydra.Store.NamedReceipt.Handoff.receive_released, Hydra.Store.NamedReceipt.Handoff.observe_inactive")
Suppose receive returned locally but the caller lost the reply. Retry with the same authenticated claim and receiving registry. Assume the original reference decodes to its handle. If the retry generates a tag, finds that reference and observes active retention with the exact root and matching metadata, it returns the same reference with this retry’s tag for any transfer source. The reply fits the projected handoff and caller session.

A successful local observe matched the historical binding and read active retention with its own tag. In both cases the registry performed a destination capture against the recorded table. Tags can repeat. A deployment must still justify the capture’s coherence and correlate the response with the call.

Release can intervene between a historical match and the active check. If that check reports release, both commands return an inactive error at the end of the read. Receive stops before copying or installing. Observe also refuses pending or missing bindings. A receive that saw a pending binding may already have copied paths by the time installation discovers release. The calls acquire locks separately. An earlier positive reply may arrive after release.
:::

## Delivering one retained output

:::definition "named-delivery-controller" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff") (lean := "Hydra.Controller.NamedDelivery.Order, Hydra.Controller.NamedDelivery.Order.check, Hydra.Controller.NamedDelivery.prepare, Hydra.Controller.NamedDelivery.perform, Hydra.Controller.NamedDelivery.Request.accept, Hydra.Controller.NamedDelivery.Session.send, Hydra.Controller.NamedDelivery.Session.run, Hydra.Controller.NamedDelivery.deliver")
The issuer must authenticate the link from the worker report to the job, selected output and winning assignment. Two outputs can have the same contents. The worker key alone identifies only the ledger history, request and generation. The controller checks the source reference and rejects a known output path that disagrees with the report. When the descriptor omits the path, the controller relies on the issuer for that association.

With no receiving reference, the controller probes first. Only a matching request for publication in the probe reply permits an upload. The controller asks for installation only after the publisher succeeds. With a known reference it asks only for observation. A refusal ends the attempt. A lost reply leaves the effect uncertain. Retry the same order with the original worker report.
:::

:::definition "named-delivery-registration" (parent := "retained-publication-implementation") (uses := "web-named-queue, named-report-checkpoint, named-queue-pin-observation") (lean := "Hydra.Controller.NamedDelivery.SQLite.Registration.read")
For a scheduled SQLite run, the issuer looks up the project, jobset and trigger, checks the invocation and selects one registered intent by segmented job name and output. It requires a pinned source, matching ledger history, worker scope and limits, and one successful evaluator grant matching an enrolled alternative. The producer must use the registered attempt.

The first checkpointed answer for that name must be positive at the cited ordinal and contain the selected output exactly once. The issuer reconstructs the registration evidence from the grant, answer and retained placement policy and compares the bytes, including the worker offers. A later report for the same name cannot substitute for the first. If registration committed ahead of the checkpoint, retry after the report sweep advances. The evaluator need not have finished.

This adapter relies on protected, unforked histories and faithful report checkpoints across separate reads. The resulting offers still require a winning worker result.
:::

:::theorem "named-delivery-worker-read" (parent := "retained-publication-implementation") (uses := "named-worker-retention, named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.SQLite.Worker.read_winner")
A successful worker read traces the scoped terminal dispatch, the managed selection check for its exact original proposal at the winning assignment, and a live observation of the supplied retention reference. The returned report covers the selected path under the key for that history, request and generation. The ledger checks bracket these calls. No active scheduler hold is required.

Two generations can retain identical output bytes under different keys. Using the other generation’s reference fails even while its root is live. A replacement grant can still justify retention. Scheduled issuance requires the registered offer with no predecessor.

This traces successive calls. It assumes faithful SQLite, launch and registry histories and a coherent store. The managed boundary interprets the saved transcript. The read does not prove that the original report was authentic, bind it to a job name by itself or promise continuing protection. The issuer compares the current observation with the original receipt and checks the citation separately.
:::

:::theorem "named-delivery-attribution" (parent := "retained-publication-implementation") (uses := "named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.Issue.Offer, Hydra.Controller.NamedDelivery.Issue.Citation, Hydra.Controller.NamedDelivery.Issue.Winner, Hydra.Controller.NamedDelivery.Issue.Target, Hydra.Controller.NamedDelivery.Issue.assemble, Hydra.Controller.NamedDelivery.Issue.attributed")
Successful assembly matches the requested job segments and output to the supplied citation. The winner agrees on ledger history, launch scope, request and generation. Its operation, claimant and entire descriptor occur together in one registered alternative. The parsed launch agrees with the cited derivation, output and optional path. The joined result supplies the actual path, which must match any known path and the retained root.

For a floating output, the {bpref "named-delivery-controller"}[order check] alone can accept a descriptor for `dev` in place of `out`. Assembly rejects that substitution even if the supplied alternatives and winner both contain the wrong descriptor. The order keeps the original report and target. The worker observation must agree on source reference, root and every closure entry, including dependencies. Its tag may differ.

The readers must tie the citation to the intended run and the winner to a successful assignment and worker observation. The assignment comes from the winner alone. Preserve the issuance record and protect these inputs.
:::

:::definition "named-delivery-issuance" (parent := "retained-publication-implementation") (uses := "named-delivery-attribution, named-delivery-registration, named-delivery-worker-read") (lean := "Hydra.Controller.NamedDelivery.Issuance.Selection, Hydra.Controller.NamedDelivery.Issuance.Request, Hydra.Controller.NamedDelivery.Issuance.read, Hydra.Controller.NamedDelivery.Issuance.run")
`hydra-worker --issue-named` ties one scheduled selection to a delivery order. Under a local lock the issuer checks the registration and worker evidence, assembles the order and saves the request, citation, report reference and order together before exporting the order. A retry checks the live evidence again. A new observation tag can validate the original receipt. Replacing that receipt or changing the receiver fails.

If export stops after saving the record, an agreeing retry can recreate the missing order. An order alone cannot recover the attribution. For example, `["early.job"]` and `["early", "job"]` can name separate occurrences of the same work. Preserve the issuer’s record even when the orders coincide.

This requires protected local inputs and histories, exclusive file names, cooperating writers, atomic rename and preservation of the first record. The checks span several reads. They neither authenticate the operator nor deliver the result.
:::

:::theorem "named-delivery-confirmation" (parent := "retained-publication-implementation") (uses := "named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.Ack.valid, Hydra.Controller.NamedDelivery.Ack.pinned, Hydra.Controller.NamedDelivery.confirmed")
For a prepared session, every typed acknowledgment has a canonical receiving reference. Its handle fixes the receiving directory, a key derived from the worker key and a destination derived from the worker reference. Its report matches the selected root and the worker’s full closure metadata. Any previously supplied receiving reference agrees exactly.

A respondent could echo a new challenge with an old report. The {bpref "named-delivery-echo"}[reply check] alone cannot establish a current observation. Authenticate the channel and both peers.
:::

:::theorem "issued-delivery-report" (parent := "retained-publication-implementation") (uses := "named-delivery-attribution, named-delivery-confirmation, named-delivery-session") (lean := "Hydra.Controller.NamedDelivery.Issue.delivered_report, Hydra.Controller.NamedDelivery.Issue.pinned_retry, Hydra.Controller.NamedDelivery.Issue.substitute_job")
For an assembled order, a successful {bpref "named-delivery-session"}[delivery] returns a report matching the worker observation at issuance, including the resolved output path and every closure entry. If the citation specifies an output path, it agrees. The order accepts the receiving reference decoded from the report.

If a successful retry uses the reference checked from the first successful delivery, both reports name that reference and match the same held closure. Their observation tags can differ. Without the pin a different receiving reference can pass. A trusted receiver must establish current possession because an old report in a matching reply can pass these checks.

For example, changing both job names from one segment `a.b` to two segments `a` and `b` preserves the assembled order. Keep the protected citation to distinguish the jobs.
:::

:::theorem "named-receiver-probe" (parent := "retained-publication-implementation") (uses := "named-receipt-active-retry, saved-receipt-recheck") (lean := "Hydra.Store.NamedReceipt.Handoff.Bound, Hydra.Store.NamedReceipt.Handoff.checkBound, Hydra.Store.NamedReceipt.Receiver.checkReport, Hydra.Store.NamedReceipt.Receiver.probe, Hydra.Store.NamedReceipt.Receiver.probe_returns, Hydra.Store.NamedReceipt.Receiver.openCall")
A successful local probe can request publication only when it received no reference. Every positive report encodes the result of a local observation using the supplied reference when present. If a known reference matches the historical record but the managed root has disappeared, observation fails. That failure cannot authorize another upload. Neither a refusal nor a failed observation establishes release or absence.
:::

The `--serve-named-receiver` listener binds one order to the receiving key before serving calls. It refuses an existing binding without the corresponding order record. Before replying it saves the first confirmation. Even if that reply is lost, the next probe observes the saved reference.

Without a known reference, the receiver can request publication for an absent binding or a matching preparation without a managed link. It checks for release, conflicts and read errors. Installation rechecks the order and registry after copying outside the local locks. Two callers can copy twice. A concurrent release can leave imported bytes without a root.

The {bpref "named-delivery-session"}[sender’s session] requires a probe before upload and successful publication before installation. On each valid call the receiver checks its provisioned order and current local state. It requires no transcript of an earlier probe.

:::definition "named-delivery-command" (parent := "retained-publication-implementation") (uses := "named-delivery-confirmation, named-receiver-probe") (lean := "Hydra.Controller.NamedDelivery.Command.sender, Hydra.Controller.NamedDelivery.Command.listener, Hydra.Controller.NamedDelivery.Command.publish, Hydra.Controller.NamedDelivery.Command.run")
The sender’s `--deliver-named` command saves the order before the first probe. Only a request for publication triggers a live check of the worker’s root, reference and closure followed by the configured publisher’s `push` command. A successful push alone cannot confirm receipt. The sender keeps the first checked confirmation and returns the report checked on this attempt. With a saved confirmation, `--check-named-delivery` asks the receiver to observe the same reference without reading the worker store or contacting the cache.

Preserve the sender file and the receiver’s order record, registry and release markers across restarts. Losing the registry history can hide a prior release. Keep the store identities, cache route, per-key locks and atomic file replacement under operator control. Protect the source through confirmation. Neither delivery nor rechecking releases a root.
:::

## When are all the outputs available together?

:::theorem "retained-job-transfer" (parent := "end-to-end") (uses := "attributed-job-publication, retained-routes, addressed-closure-certificate") (lean := "Hydra.JobPublication.DestinationObservation.resolved, Hydra.JobPublication.Transfer, Hydra.JobPublication.Transfer.exact, Hydra.JobPublication.retained_citation, Hydra.JobPublication.missing_address")
Fix a cited job, its input observation and one admitted answer for the requested output names. The citation alone can admit several answers. A transfer certificate covers the chosen roots with a set of artifacts accepted by the receiver. For each certified artifact both stores declare the same reference addresses, and each address resolves at both stores to the same certified identity.

The certificate can include unrelated artifacts. The reachable closures are equal and the receiver can use the roots. Comparing resolved edges alone would miss a receiver that accepts the same objects but declares an extra dependency that fails to resolve.

Suppose such a certificate relates one historical worker observation to the designated receiving route at every promised time. Then the receiver publishes that same answer throughout the interval and keeps the exact closure promise. No later worker observation is required.
:::

:::theorem "named-receipt-transfer" (parent := "retained-publication-implementation") (uses := "named-receipt-recovery, retained-job-transfer, nix-exact-publication-selection") (lean := "Hydra.Store.NamedReceipt.Confirmed.key, Hydra.Store.NamedReceipt.Confirmed.destination, Hydra.Store.NamedReceipt.Confirmed.roots, Hydra.Store.NamedReceipt.Confirmed.metadata_eq, Hydra.Store.PublicationRefinement.agreesOnRows_of_sameMetadata, Hydra.Store.PublicationRefinement.transfer_of_receipt, Hydra.Store.PublicationRefinement.named_receipt_transfer")
Suppose each table describes one store observation. All its captured rows must be accepted together, resolve at their own paths and carry exactly the declared references. Matching every receiving row to its origin metadata then gives a transfer certificate for the receipt’s roots. A confirmed named receipt fixes the receiving key and destination, preserves one exact root and equates metadata lookup at every address, including dependencies.

To apply {bpref "retained-job-transfer"}[the interval result], authenticate the worker evidence and tie the selected root to the chosen answer. A single receipt covers only that root and its closure. Establish coverage for all selected outputs and coherence at the original capture and every promised receiving observation. One confirmation cannot establish continuous protection through collection or independence from a worker failure.
:::

:::theorem "named-output-set-transfer" (parent := "retained-publication-implementation") (uses := "named-receipt-transfer, nix-cited-publication-bridge, retained-job-transfer") (lean := "Hydra.JobPublication.Transfer.range_iff, Hydra.JobPublication.separate_transfers, Hydra.Store.PublicationRefinement.Selected.named_transfer")
Fix one checked Nix selection. For each requested output name, supply a confirmed worker claim at that output’s path. The selection’s origin table and all worker claims must describe one coherent worker observation. Path agreement then fixes the exact artifact, including its NAR hash and size. If all receiving tables describe one coherent receiving observation, the individual certificates combine into a transfer of the whole selection, including shared dependencies.

Tie the selection to an accepted job and its realization policy using the {bpref "nix-cited-publication-bridge"}[historical citation]. Applying the {bpref "retained-job-transfer"}[retention result] requires a joint transfer at each promised observation. The deployment must authenticate the claims, attribute each to its job and output, and identify the receiving store. It must establish common observations, for example through overlapping retention with stable contents and references.

A receiver can hold only the first output at one observation and only the second at the next. Both individual transfers succeed. Even with no dependencies, neither observation supplies the pair.
:::

:::theorem "joint-capture-transfer" (parent := "retained-publication-implementation") (uses := "joint-observation-exchange, publication-capture-calls, nix-cited-publication-bridge, named-receipt-transfer") (lean := "Hydra.Store.PublicationRefinement.Joint.Query, Hydra.Store.PublicationRefinement.Joint.check, Hydra.Store.PublicationRefinement.Joint.capture_iff, Hydra.Store.PublicationRefinement.Joint.roots_eq, Hydra.Store.PublicationRefinement.Joint.missing, Hydra.Store.PublicationRefinement.Joint.transfer")
The caller retains a checked selection from one terminal bundle, the expected destination, observation label, store directory and selector. Given a successful Nix capture, the projected exchange admits that receipt exactly when the capture arguments match this scope, both stores share a path namespace, the captured root set equals the selected artifacts and every receiving row agrees with the origin table. The order of roots is immaterial. Two output names may select the same artifact.

Suppose `out` and `dev` select distinct artifacts. A receipt listing only one as a root cannot complete this exchange, even if a second receipt lists the other under the same observation label. An accepted joint capture with coherent origin and receiving observations establishes a transfer of the whole selection and its dependencies.

The caller’s selection fixes the mapping from names to artifacts. Swapping two names can leave the same root set. The deployment must authenticate the request and response, associate the receipt with the intended capture and establish that its rows were available together. Comparing labels or collecting separate replies cannot establish those facts. A previously accepted receipt can still pass after collection. Later availability requires {bpref "nix-publication-recovery"}[fresh evidence or continued protection].
:::

## Store assumptions still to establish

:::theorem "nix-store-refinement" (parent := "nix-store-backend") (uses := "nix-store-queries, reference-closure, nix-publication-capture") (tags := "open-obligation")
*Open obligation.* Interpret successful reference and requisite queries as the immediate reference relation and its reflexive transitive closure. Establish completeness for the queried objects.
Relate the checked paths and their complete outgoing references to one observation in the selected store. The {bpref "nix-cited-publication-bridge"}[publication bridge] derives usability from a matching receiving capture and these coherence premises. A proof using queries taken at different times needs a store guarantee that lets those results be combined. For example, a retained root suffices when the store also keeps its requisite closure accessible while the root is retained. If the caller asks for availability over an interval, establish a usable observation throughout that interval.
:::
