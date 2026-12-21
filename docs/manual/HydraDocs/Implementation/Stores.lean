import HydraCompletionSQLiteLaws.Runtime.ManagedRetention
import HydraSystemLaws.Delivery.ManagedPublication.Reclaim
import HydraDelivery.NamedDelivery
import HydraDeliveryFiles.NamedDelivery.Publication
import HydraSystemLaws.Delivery.NamedDelivery.Grpc
import HydraDeliveryFiles.NamedDelivery.Issuance
import HydraSystemLaws.Delivery.NamedDelivery.Publication
import HydraDeliveryNix.NamedRetention
import HydraEvaluationLaws.Execution.JobPublication
import HydraSystemLaws.Store.PublicationRefinement.Joint
import HydraStoreNixLaws.DerivationReplica
import HydraStoreReplicaSQLite.Registry
import HydraStore.NamedReceipt
import HydraStoreNixLaws.NamedReceipt
import HydraSystemLaws.Store.PublicationRefinement
import HydraNix.Nix
import HydraStore.PublicationEvidence
import HydraStoreNixLaws.PublicationEvidence
import HydraNix.Realization
import HydraStoreNixLaws.RealizationRefinement
import HydraStoreNixLaws.RealizationRefinement.Invocation
import HydraNixExecutionLaws.NixExecutionBoundary.JointFence
import HydraStore.Retention
import HydraStoreNixLaws.ArtifactTransfer
import VersoBlueprint
import VersoManual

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
  * {bpref "nix-cited-publication-bridge"}[Verified replica]
  * Requires an origin witness
* * Copy an output
  * {bpref "nix-cited-publication-bridge"}[Verified transfer]
  * Requires coherent captures
* * Protect a result
  * {bpref "nix-retention-registry"}[Worker GC roots]
  * Local protection
* * Issue an order
  * {bpref "nix-retention-registry"}[SQLite issuer]
  * One scheduled selection
* * Deliver
  * {bpref "nix-retention-registry"}[Sender] and {bpref "named-sender-delivery"}[receiver]
  * Retry the same order
* * {ref "joint-observation-protocol"}[Verify a set]
  * {bpref "retained-selection-transfer"}[Joint capture]
  * Requires a coherent view
:::

# Nix realization adapter
%%%
tag := "nix-realization-adapter"
%%%

The {ref "realization-interface"}[realization agent] requests one named output. For dynamic builds, `observeGeneratedBuild` checks one generated step. The {bpref "nix-static-terminal"}[chain checker] takes an existing bundle and a list of reports supplied by the caller.

:::group "nix-realization-backend"
Nix realization
:::

:::definition "nix-realization-agent" (parent := "nix-realization-backend") (uses := "iets-derivation-correspondence, dynamic-output-lookup") (lean := "Hydra.Store.Realization.observeBuild, Hydra.Store.Realization.observeGeneratedBuild, Hydra.Agent.realize")
The realization agent reads the derivation, builds in the selected store, and interprets single-derivation or generated build reports against the store’s derivation documents:

* *Single-derivation and generated observations.* A successful single-derivation report matches the selected store’s document on derivation path, declared output names, and known paths (`observeBuild`). For dynamic derivations, `observeGeneratedBuild` checks the producer path, selected output, and child path against the prior bundle and child document, propagating the producer’s client and store directory.
* *Agent execution.* `Hydra.Agent.realize` returns a bundle including the requested output and matching known paths; destination availability requires a separate store query.
:::

:::theorem "nix-static-terminal" (parent := "nix-realization-backend") (uses := "nix-realization-agent, nix-exact-publication-selection, accepted-realization-substitution, managed-nix-lifetime, worker-native-completion") (lean := "Hydra.Store.Realization.Bundle.accepted_output_iff, Hydra.Agent.NixInvocation.realized, Hydra.Store.PublicationRefinement.auditGenerated_accepted_iff, Hydra.Agent.NixExecutionBoundary.NamedDemand.completed")
Direct worker realization, generated build chains, and opt-in local named-demand execution preserve path coherence and admissible realization answers under a consistent evidence record:

* *Path agreement and acceptance.* Accepted bindings extend one partial interpretation without conflicts; a literal path in the admitted job forces agreement across checks, and an output (or terminal generated chain) is admissible for an evidence record iff the record matches the input and root and satisfies validity, trust, and freshness.
* *Direct and generated invocations.* Tracing `realizeFrom` (`NixInvocation.realized`) establishes derivation staging when origin and target differ, zero-status target query and build, and retained 64 KiB type-101 build transcripts (`Transcript.read_iff`). For one-step generated builds, `auditGenerated` verifies the nested build and `nix store build-trace info` rows against the origin artifact table.
* *Coordinated and static named demand.* Comparing per-output worker selections against a terminal build report (`checkDemand_iff`) yields a staged invocation per demanded name; the opt-in local worker (`NamedDemand.completed`) builds a sorted nonempty set of distinct names together, captures their joint NAR hashes and lengths, and commits the exact terminal rows through the {bpref "worker-native-completion"}[worker guard].
:::

:::proof "nix-static-terminal"
Trace `realizeFrom` and the target build/query commands in order, check each demanded output name against the same derivation document and joint NAR capture, and apply single-record acceptance to the recovered interpretation. On recovery, compare the guarded ledger reference, execution boundary, and full dispatch before accepting the retained terminal rows.

The deployment must authenticate the journal writer, connect the manager response to the command, honor store selectors, and supply a coherent store through capture.
:::

:::theorem "nix-realization-refinement" (parent := "nix-realization-backend") (uses := "nix-static-terminal, nix-exact-publication-selection, realization-witness") (tags := "open-obligation")
*Open obligation.* Establish provenance and admissibility of each build bundle. For the {bpref "nix-static-terminal"}[audited step], justify the provider’s classification of the generated NAR and agreement on the named trace rows at one origin observation. More general chains and resolved keys still require a provider interpretation. Establish agreement across calls for one demand where paths remain unknown, or check them together and reject conflicts. The {bpref "nix-exact-publication-selection"}[selector] checks the chain and uses one terminal report for all requested outputs.

For the {bpref "nix-static-terminal"}[local named demand], connect the writer’s manager response and joint capture to the protected record across restarts. Pair returned actions with their actual submissions. Justify the demanded origin and target throughout staging, query and build. Show that callers combining separate outputs actually apply the {bpref "nix-static-terminal"}[joint comparison] or provide equivalent evidence. Bind the complete demand and its terminal report to the same authorized input and store history.
:::

# Nix artifact store adapter
%%%
tag := "nix-store-adapter"
%%%

The {ref "artifact-store-interface"}[store client] takes explicit store selectors for queries and both transfer endpoints. The {ref "verification"}[registration fixture] runs `nix copy --derivation` from the evaluator daemon to a signed `file://` cache, and the worker imports over HTTP with stock Nix; {ref "candidate-nix-backends"}[Nix gRPC store plugins] are optional.

:::group "nix-store-backend"
Nix store queries and transfer
:::

:::definition "nix-exact-publication-selection" (parent := "nix-store-backend") (uses := "reference-closure-certificate") (lean := "Hydra.Store.Nix.Client, Hydra.Store.PublicationEvidence.capture, Hydra.Store.DerivationReplica.SQLite.openRegistry, Hydra.Store.PublicationRefinement.exactView, Hydra.Store.PublicationRefinement.select, Hydra.Store.PublicationRefinement.checkDestination")
Store adapters query references/requisites (`Hydra.Store.Nix.Client`), stage derivations and copy outputs, capture verified closures, and check exact destination selections:

* *Queries, staging, and capture.* `copyDerivationTo` and `copyTo` transfer derivations and outputs under Nix trust policy; `PublicationEvidence.capture` (and `captureWithVerifyOptions` for durable recovery with pinned `trustedPublicKey`) brackets `nix store verify --stdin` between two recursive `path-info` reads to rule out metadata drift.
* *Replica staging and durable origin.* `advertiseAt` / `stageAdvertised` stage closures from provisioned caches, while `DerivationReplica.SQLite.openRegistry` binds a primary and store namespace to preserve verified origin admissions for replica fallback (`hydra-run agent record-origin` / `from-replicas`).
* *Exact selection.* `exactView`, `select`, and `checkDestination` resolve build paths to exact origin NAR identities and require the receiver to match scope, selector, selected roots, and per-address metadata and direct references (intermediate derivations may remain at the origin).
:::

## What does the destination check establish?
## Estimating and staging build inputs
## Transferring selected outputs

:::theorem "nix-cited-publication-bridge" (parent := "end-to-end") (uses := "nix-exact-publication-selection, attributed-job-publication") (lean := "Hydra.Store.PublicationEvidence.capture_result, Hydra.Store.DerivationFootprint.missing_eq_some_iff, Hydra.Store.DerivationReplica.Receipt.confirms, Hydra.Store.PublicationRefinement.Selected.cited_publication")
Verified captures, derivation footprint estimates, replica staging, and output transfers certify matching metadata and destination usability under a coherent view:

* *Capture and path-info normalization.* `capture_result` preserves scope, store selector, ordered roots, and an agreed table across two recursive `path-info` reads surrounding `nix store verify --stdin`; `readMetadata_rows` normalizes duplicate reference ordering while preserving exact direct edge sets.
* *Footprint estimation and derivation replicas.* `DerivationFootprint.missing_eq_some_iff` sums uncompressed NAR sizes of missing or mismatched required rows (zero iff every row matches for positive sizes). `DerivationReplica.Receipt.confirms` and `stage_confirms` establish usable local derivation closures from verified origin witnesses or advertised caches without further source access.
* *Artifact/output transfer and cited bridge.* `VerifiedTransfer` (`copyArtifact` with optional SHA-256 closure digest) verifies origin and receiver closures to match per-address metadata (`ArtifactReceipt.usable`, `Receipt.confirms`), and `Selected.cited_publication` bridges a checked historical job selection, admissible origin view, and coherent receiving capture into one joint realization and closed publication certificate.
:::

## What the Nix queries establish

:::theorem "nix-store-interval" (parent := "nix-store-backend") (uses := "nix-exact-publication-selection, nix-cited-publication-bridge, reference-closure, completion-without-publication, joint-artifact-capabilities") (lean := "Hydra.Store.Nix.auditSelection_closure, Hydra.Store.PublicationRefinement.Joint.VerifiedRead.replay, Hydra.Store.PublicationRefinement.Joint.selected_interval, Hydra.Store.Retention.destinationReader_transfer")
Direct reference audits, store replay, continuous protection, and joint destination reads characterize closure usability across store cuts:

* *Audited closures.* Direct queries (`references_iff`) assemble the transitive closure without recursive discovery assumptions (`closures_eq_iff`); `auditQueries_closure` and `auditSelection_closure` verify recursive `--requisites` answers against direct references at every reachable path so disconnected cycles or omitted children are rejected.
* *Replay and protection intervals.* `VerifiedRead.replay` establishes identical reachable closures across observations of the same binding; with `Protected` root coverage across store transitions (allowing protection handoff while preserving registrations and outgoing references), `selected_interval` proves the promised transfer holds across all cuts iff no reachable artifact loses acceptance.
* *Joint destination reader.* `destinationReader_transfer` reads handles together under one registry lock, checks the exact root set, runs `auditSelection`, and certifies transfer of the requested roots against a coherent source receipt.
:::

## Store assumptions still to establish

:::theorem "nix-store-refinement" (parent := "nix-store-backend") (uses := "nix-exact-publication-selection, nix-cited-publication-bridge, nix-store-interval, retained-selection-transfer, named-sender-delivery, reference-closure") (tags := "open-obligation")
*Open obligation.* Establish complete direct references at the intended store. For successful {bpref "nix-store-interval"}[audits], this suffices for the recursive answer on canonical paths. For a {bpref "nix-store-interval"}[selection audit], establish one receiving cut for all direct calls. The {bpref "nix-store-interval"}[retained destination reader] runs this audit. Ordinary queries and captures do not run either audit.
Establish the {bpref "nix-store-interval"}[query premises] and {bpref "nix-store-interval"}[replay premises] for the deployed Nix process and its trust policy. Bind each selector and registry history to the intended physical store. A restored registry and matching bytes at a replacement store can preserve all the observed labels.

Relate paths and all outgoing references to one store observation. The {bpref "nix-cited-publication-bridge"}[bridge] derives usability under coherence. The {bpref "retained-selection-transfer"}[managed read] and {bpref "named-sender-delivery"}[cache installation] still need one interpretation of each receiving verification and its final registrations. Combine separate reads only under a store guarantee, such as a retained root preserving its accessible closure. The {bpref "named-sender-delivery"}[guarded source release] derives coverage from lock exclusion and registration stability during that operation. Interval claims require usability throughout. Establish the {bpref "nix-store-interval"}[per-transition coverage] from real registrations and collector behavior through handoff, interruption, release and replacement. Preserve trust at every promised cut.
:::

## Retaining and releasing GC roots

:::group "retained-publication-implementation"
Retained publication
:::

:::definition "nix-retention-registry" (parent := "retained-publication-implementation") (uses := "nix-exact-publication-selection, shared-evidenced-realization-lease, managed-publication-retention, replay-unacknowledged-delivery, named-delivery-session, web-named-queue, named-report-checkpoint, sqlite-held-service") (lean := "Hydra.Store.Retention.openLocal, Hydra.Completion.SQLiteManagedRetention.openStore, Hydra.Controller.ManagedPublication.run, Hydra.Controller.NamedRetention.retain, Hydra.Store.NamedReceipt.receive, Hydra.Controller.NamedDelivery.deliver, Hydra.Controller.NamedDelivery.Issuance.run, Hydra.Controller.NamedDelivery.Publication.fromFile")
Local retention registries, managed retention authorities, and named delivery controllers coordinate indirect Nix GC roots from build handover through receiver confirmation and source retirement:

* *Local registry and managed retention.* `Retention.openLocal` binds verified closures to immutable operations with indirect roots and tombstones; `SQLiteManagedRetention.openStore` and `ManagedPublication.run` gate retirement on pending completions and active consumer holds across an exclusive namespace.
* *Worker handover and receiving confirmation.* `NamedRetention.retain` (`--retain-named`, reserving per-occurrence provisional `--out-link` roots via `OutputRoot`) and `NamedReceipt.receive` (`--receive-named` / `--observe-received`) bind worker receipts to receiving GC roots.
* *Delivery issuance, transport, and indexing.* `NamedDelivery.Registration.read`, `Issuance.run` (`--issue-named` / `--resume-named`), `Direct.run` (`--issue-direct`), `NamedDelivery.deliver` (`--deliver-named` / `--check-named-delivery`), and `NamedDelivery.Grpc` issue authenticated orders over gRPC (`Reconcile`), persist `ACK.publication` / PostgreSQL journals (`hydra-managed-warm-issuer-postgres`), and reconcile inventories (`--reconcile-named`).
:::

## Handing a named result to another store
%%%
tag := "named-result-handoff"
%%%

After {ref "named-retention-deployment"}[worker retention], operators can arrange {ref "named-receipt-deployment"}[manual import] or provision one order at both endpoints for {ref "named-delivery-deployment"}[automated transfer]. The {ref "scheduled-niks3-checks"}[niks3 fixture] exercises both {ref "named-result-handoff"}[handoff] routes and {ref "scheduled-receiver-checks"}[receiver checks].

## Delivering one retained output

:::theorem "named-sender-delivery" (parent := "retained-publication-implementation") (uses := "nix-cited-publication-bridge, named-delivery-session, replay-unacknowledged-delivery, artifact-publication, headless-named-realization-consumer, managed-local-nix-execution") (lean := "Hydra.Completion.ManagedRetention.reclaim_drained_iff, Hydra.Store.NamedReceipt.Handoff.receive_returns, Hydra.Controller.NamedDelivery.Issue.delivered_report, Hydra.Controller.NamedDelivery.delivered_sender")
Managed retention release, worker handover, receipt handoff, and named delivery preserve authenticated bindings, hold exclusion, and verified destination publication across retries and restarts:

* *Managed release and lock exclusion.* `reclaim_drained_iff` and `ReleasePlan.reclaim_after_reopen` allow reclamation iff every covered history has fenced new holds, drained distinct active uses, and received backend acknowledgment (`nix_reclaim_guard` protects peer namespaces). `Retention.Registry` advisory locks (`withUse_checked`, `release_recorded`) block release while synchronous or durable holds remain active.
* *Worker handover and receipt handoff.* `retain_handover` / `retainOriginal_handover` transfer provisional `--out-link` protection to retained keys; `Handoff.receive_returns`, `active_capture`, and `recheck_release` recover lost replies, verify saved acknowledgements against active roots, and guard source release under the receiver’s shared lock.
* *Delivery, cache install, and journal recovery.* `NamedDelivery.Grpc.decodeReply_exact`, `client_confirmed_agree`, and `Receiver.openCall_install` establish canonical order verification and cache/direct closure verification; `delivered_sender`, `Direct.direct_sender`, `Postgres.Journal.releaseSource_rooted`, `Archive.handled`, `Publication.observed_read`, and `Command.retry_saved` preserve the first confirmed reference across restarts, gRPC `Observe`/`Lookup` queries, and source handoff until collection-safe retirement.
:::

## When are all the outputs available together?

:::theorem "retained-selection-transfer" (parent := "retained-publication-implementation") (uses := "named-sender-delivery, nix-store-interval, attributed-job-publication, completion-without-publication, joint-observation-exchange, managed-warm-scheduled-publication, compose-output-lookups") (lean := "Hydra.JobPublication.Transfer.exact, Hydra.Store.PublicationRefinement.Joint.capture_iff, Hydra.Store.PublicationRefinement.Joint.selected_transfer, Hydra.Store.NamedReceipt.Receiver.retainScheduled_direct")
Joint transfers and retained publication families certify simultaneous availability of all selected outputs and their transitive closures under one coherent observation:

* *Joint transfer and closure loss.* `JobPublication.Transfer.exact` and `named_receipt_transfer` certify identical resolved closures from historical worker observations to the receiving view; `retained_after_collection_iff` and `Selected.named_transfer` preserve joint usability iff collection misses the union of reachable closures under coherent simultaneous holds.
* *Joint capture and registry reads.* `Joint.capture_iff`, `capture_projections`, `selected_transfer`, and `ManagedPublication.nix_observe` match destination, label, store directory, selector, and exact root set across one joint Nix capture and verify every dependency row (rejecting missing or altered direct references).
* *Retained publication families.* `retainFamily_direct`, `retainScheduled_direct` (`--retain-named-family`), and `runFamily_existing` install or re-verify independent family roots across member retirements so a single allowed realization supplies the complete ordered selection at the receiving store.
:::
