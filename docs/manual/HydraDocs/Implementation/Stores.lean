import HydraCompletionSQLite.ManagedRetention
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
import HydraStoreNixLaws.DurablePublication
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
import HydraStoreNixLaws.Retention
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
  * {bpref "nix-retention-registry"}[Sender] and {bpref "receiving-client-agreement"}[receiver]
  * Retry the same order
* * {ref "receipt-handoff"}[Verify a set]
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

:::definition "nix-realization-agent" (parent := "nix-realization-backend") (uses := "iets-controlled-discovery, realization-witness") (lean := "Hydra.Store.Realization.observeBuild, Hydra.Store.Realization.observeGeneratedBuild, Hydra.Agent.realize")
The realization agent reads the derivation, builds in the selected store, and interprets single-derivation or generated build reports against the store’s derivation documents:

* *Single-derivation and generated observations.* A successful single-derivation report matches the selected store’s document on derivation path, declared output names, and known paths (`observeBuild`). For dynamic derivations, `observeGeneratedBuild` checks the producer path, selected output, and child path against the prior bundle and child document, propagating the producer’s client and store directory.
* *Agent execution.* `Hydra.Agent.realize` returns a bundle including the requested output and matching known paths; destination availability requires a separate store query.
:::

:::theorem "prepared-nix-declarations" (parent := "nix-realization-backend") (uses := "nix-realization-agent") (lean := "Hydra.Evaluator.Outputs.Table.get_eq, Hydra.Evaluator.Outputs.Table.first?_eq, Hydra.Evaluator.DerivationEvidence.observe_eq, Hydra.Agent.NixExecutionBoundary.NamedDemand.Work.interpret_eq_finish")
A prepared table returns all occurrences in order. The CLI takes the first, whereas evidence requires a unique declaration. Two identical declarations thus need not be interchangeable with one. Any preparations for the same document and path give the same selection result. If the retained JSON parses to that document and the work prepared successfully, replay agrees with finishing that preparation on the supplied client and report. A cache hit never authorizes a different selection or proves the store still retains a path.
:::

:::theorem "ordered-worker-request" (parent := "nix-realization-backend") (uses := "prepared-nix-declarations, worker-cache-start") (lean := "Hydra.Agent.NixExecutionBoundary.NamedDemand.Work.request_eq, Hydra.Agent.NixExecutionBoundary.NamedDemand.completed")
Strictly ordered descriptor names already witness distinctness. Constructing the request directly gives the same finite set as deduplication; unchecked work keeps the fallback. A successful joint completion additionally witnesses the joined rows, independent closure capture, confirmed selection, positive guard result and matching terminal ledger read. A finite set alone cannot establish row order or multiplicity.
:::

:::theorem "nix-static-terminal" (parent := "nix-realization-backend") (uses := "nix-realization-agent, nix-exact-publication-selection, accepted-realization-substitution, managed-nix-lifetime, worker-cache-start") (lean := "Hydra.Store.Realization.Bundle.accepted_output_iff, Hydra.Agent.NixInvocation.realized, Hydra.Store.Realization.Bundle.checkDemand_iff, Hydra.Agent.NixExecutionBoundary.NamedDemand.matchesOutputs_iff")
Direct worker realization, generated build chains, and local named-demand execution preserve path coherence and admissible answers under a consistent evidence record:

* *Joint terminal names.* The named-demand check is equivalent to a permutation of the requested names with a unique agreeing declaration per returned path. Different names can share a path. Equal cardinality alone would allow a repeated name to stand in for an omitted one.
* *Path agreement & acceptance.* Accepted bindings extend one partial interpretation without conflicts; an output or generated chain is admissible iff the record matches input and root and satisfies validity, trust, and freshness (`Bundle.accepted_output_iff`).
* *Direct, generated & named-demand invocations.* Tracing `realizeFrom` (`NixInvocation.realized`) establishes derivation staging, zero-status target query/build, and retained type-101 transcripts. `checkDemand_iff` checks per-output demand against a single terminal report, and local named-demand (`NamedDemand.completed`) commits sorted distinct names through the {bpref "worker-cache-start"}[worker guard].
:::

:::proof "nix-static-terminal"
Trace `realizeFrom` and the target build/query commands in order, check each demanded output name against the same derivation document and joint NAR capture, and apply single-record acceptance to the recovered interpretation. On recovery, compare the guarded ledger reference, execution boundary, and full dispatch before accepting the retained terminal rows.
:::

# Nix artifact store adapter
%%%
tag := "nix-store-adapter"
%%%

The {ref "realization-interface"}[store client] takes explicit store selectors for queries and both transfer endpoints. The {ref "verification"}[registration fixture] runs `nix copy --derivation` from the evaluator daemon to a signed `file://` cache, and the worker imports over HTTP with stock Nix; {ref "candidate-nix-backends"}[Nix gRPC store plugins] are optional.

:::group "nix-store-backend"
Nix store queries and transfer
:::

:::theorem "exact-requisites" (parent := "nix-store-backend") (uses := "reference-closure-certificate") (lean := "Hydra.Availability.checkClosedReachable_iff, Hydra.Store.PublicationEvidence.checkRequisites_iff, Hydra.Store.PublicationEvidence.captureWith_calls")
A recursive answer passes iff its set is exactly the root’s reference closure and every reported path has a metadata row. Repetitions and order do not matter. A disconnected cycle, a reachable leaf with no metadata and a shortened answer that hides the same leaf all fail. Size suffices only after every discovered vertex is checked against the domain. Successful capture brackets verification with two agreeing reads; it does not establish continuity between them.

The worklist records discovery before scheduling expansion. This idea comes from [Jörg Thalheim’s Rio Build directory validation](https://github.com/lovesegfault/rio-build/blob/59e832144d67c1b1973272ef394ffc6ef2629f4b/rio-store/src/grpc/put_path_chunked/validate.rs#L483-L531) (Bernardo Meurer Costa, Jörg Thalheim and the Rio Contributors). Hydra uses its own Lean implementation and closure laws, not Rio code.
:::

:::definition "nix-exact-publication-selection" (parent := "nix-store-backend") (uses := "reference-closure-certificate") (lean := "Hydra.Store.Nix.Client, Hydra.Store.PublicationRefinement.exactView, Hydra.Store.PublicationRefinement.select")
Store adapters query references/requisites (`Hydra.Store.Nix.Client`), stage derivations and copy outputs, capture verified closures, and check exact destination selections:

* *Queries, staging, and capture.* `copyDerivationTo` and `copyTo` transfer derivations and outputs under Nix trust policy; `PublicationEvidence.capture` (and `captureWithVerifyOptions` for durable recovery with pinned `trustedPublicKey`) brackets `nix store verify --stdin` between two recursive `path-info` reads to detect disagreement at the sampled cuts. Equal samples do not exclude intervening changes.
* *Replica staging and durable origin.* `advertiseAt` / `stageAdvertised` stage closures from provisioned caches, while `DerivationReplica.SQLite.openRegistry` binds a primary and store namespace to preserve verified origin admissions for replica fallback (`hydra-run agent record-origin` / `from-replicas`).
* *Exact selection.* `exactView`, `select`, and `checkDestination` resolve build paths to exact origin NAR identities and require the receiver to match scope, selector, selected roots, and per-address metadata and direct references (intermediate derivations may remain at the origin).
:::

:::theorem "nix-cited-publication-bridge" (parent := "end-to-end") (uses := "nix-exact-publication-selection, attributed-job-publication") (lean := "Hydra.Store.PublicationEvidence.capture_result, Hydra.Store.DerivationReplica.Receipt.confirms, Hydra.Store.PublicationRefinement.Selected.cited_publication, Hydra.Store.DerivationFootprint.missing_eq_some_iff")
Verified captures, derivation footprint estimates, replica staging, and output transfers certify matching metadata and destination usability under a coherent view:

* *Capture and path-info normalization.* `capture_result` preserves scope, store selector, ordered roots, and an agreed table across two recursive `path-info` reads surrounding `nix store verify --stdin`; `readMetadata_rows` normalizes duplicate reference ordering while preserving exact direct edge sets.
* *Footprint estimation and derivation replicas.* `DerivationFootprint.missing_eq_some_iff` sums uncompressed NAR sizes of absent rows. A present row with conflicting metadata invalidates the estimate; it is not an extra transfer charge. `DerivationReplica.Receipt.confirms` and `stage_confirms` establish usable local derivation closures from verified origin witnesses or advertised caches without further source access.
* *Artifact/output transfer and cited bridge.* `VerifiedTransfer` (`copyArtifact` with optional SHA-256 closure digest) verifies origin and receiver closures to match per-address metadata (`ArtifactReceipt.usable`, `Receipt.confirms`), and `Selected.cited_publication` bridges a checked historical job selection, admissible origin view, and coherent receiving capture into one joint realization and closed publication certificate.
:::

## What the Nix queries establish

:::theorem "nix-store-interval" (parent := "nix-store-backend") (uses := "nix-exact-publication-selection, nix-cited-publication-bridge, exact-requisites, reference-closure, store-retention-release, joint-artifact-capabilities") (lean := "Hydra.Store.Nix.auditSelection_closure, Hydra.Store.Retention.destinationReader_transfer, Hydra.Store.PublicationRefinement.Joint.kept_iff, Hydra.Store.PublicationRefinement.Joint.acceptance_gap")
A successful destination read fixes one trace of the registry lock, selected bindings, verified capture, requisite and direct-reference audits, and unlock. For canonical keys, a successful audit identifies the reference closure under a faithful direct observation. Interpret the final registrations, acceptance of verified paths and direct observations in one receiving view. They give a coherent receiving view; transfer additionally needs a matching, coherent origin.

`Joint.kept_iff` starts from coherence at cut zero without requiring an origin. Under `Protected` at every transition through the last cut, the recorded closure stays present. The interval promise holds exactly when no required artifact loses acceptance along the way. `acceptance_gap` shows why checking only the endpoints misses a withdrawal followed by reinstatement. The adapter must establish protection and trust across cuts; the read lock does not extend beyond the call.
:::

## Retaining and releasing GC roots

:::group "retained-publication-implementation"
Retained publication
:::

:::definition "nix-retention-registry" (parent := "retained-publication-implementation") (uses := "nix-exact-publication-selection, sql-completion-adapters, completion-store-interface, named-delivery-session, native-trigger-registry, named-report-checkpoint, sqlite-held-service") (lean := "Hydra.Store.Retention.openLocal, Hydra.Completion.SQLiteManagedRetention.openStore, Hydra.Controller.NamedDelivery.deliver")
Local retention registries, managed retention authorities, and named delivery controllers coordinate indirect Nix GC roots from build handover through receiver confirmation and source retirement:

* *Local registry and managed retention.* `Retention.openLocal` binds verified closures to immutable operations with indirect roots and tombstones; `SQLiteManagedRetention.openStore` and `ManagedPublication.run` gate retirement on pending completions and active consumer holds across an exclusive namespace.
* *Worker handover and receiving confirmation.* `NamedRetention.retain` (`--retain-named`, reserving per-occurrence provisional `--out-link` roots via `OutputRoot`) and `NamedReceipt.receive` (`--receive-named` / `--observe-received`) bind worker receipts to receiving GC roots.
* *Delivery issuance, transport, and indexing.* `NamedDelivery.Registration.read`, `Issuance.run` (`--issue-named` / `--resume-named`), `Direct.run` (`--issue-direct`), `NamedDelivery.deliver` (`--deliver-named` / `--check-named-delivery`), and `NamedDelivery.Grpc` check and send orders over gRPC (`Reconcile`) to a peer authenticated separately by the deployment, persist `ACK.publication` / PostgreSQL journals (`hydra-managed-warm-issuer-postgres`), and reconcile inventories (`--reconcile-named`).
:::

## Handing a named result to another store
%%%
tag := "named-result-handoff"
%%%

After {ref "named-retention-deployment"}[worker retention], operators can arrange {ref "named-receipt-deployment"}[manual import] or provision one order at both endpoints for {ref "named-delivery-deployment"}[automated transfer]. The {ref "scheduled-niks3-checks"}[niks3 fixture] exercises both {ref "named-result-handoff"}[handoff] routes and {ref "scheduled-receiver-checks"}[receiver checks].

## Delivering one retained output

:::theorem "receipt-cardinality" (parent := "retained-publication-implementation") (uses := "nix-exact-publication-selection, exact-requisites") (lean := "Hydra.Store.NamedReceipt.decode_iff, Hydra.Store.NamedReceipt.Confirmed.singleton, Hydra.Store.NamedReceipt.ConfirmedRoots.metadata_eq, Hydra.Store.PublicationEvidence.checkClosure_iff")
A one-output receipt is a checked ordered selection of size one, not the first element of a longer selection. Repeating the same root twice still fails that size test. Confirmation preserves the selected root and matches metadata at every address. The closure check requires nonempty roots, exact root resolutions and a resolution for every listed reference. A closed table may contain extra components; {bpref "exact-requisites"}[exact reachability] is a separate check.
:::

:::theorem "guarded-source-retirement" (parent := "retained-publication-implementation") (uses := "store-retention-release, nix-store-interval") (lean := "Hydra.Completion.ManagedRetention.reclaim_drained_iff, Hydra.Controller.NamedDelivery.Postgres.Journal.RootedRelease.interval")
For one authority with distinct hold names, faithful active rows and a retirement reply that exactly reflects fencing and drain, reclamation succeeds exactly when the authority has fenced new use, every admitted use has ended and the backend acknowledges release. The executable `reclaimTogether` also checks every roster member against the expected owner. Two drained histories naming different owners cannot authorize that release (`ManagedRetention.lean`).

For a `RootedRelease` with one interpreted, verified receiving root, `RootedRelease.interval` carries registration and presence through the interval, assuming the reported GC link is registered to that root at the initial cut, the physical lock excludes exclusive access, removal requires such access and collection preserves protected objects and references. Keeping the promise additionally requires continued acceptance. Neither theorem establishes deployed lock exclusion or a complete roster.
:::

:::theorem "named-sender-delivery" (parent := "retained-publication-implementation") (uses := "nix-cited-publication-bridge, named-delivery-session, guarded-source-retirement, publication-observation, headless-named-realization-consumer, managed-worker-recovery") (lean := "Hydra.Store.NamedReceipt.Handoff.receive_returns, Hydra.Controller.NamedDelivery.delivered_sender, Hydra.Controller.NamedDelivery.Issue.restart_pinned")
The delivery checks assume trusted issuer records and authenticated peers. For the same order and protected history:

* *Receiving reply.* `Handoff.receive_returns` proves reply correspondence with the requested subject and registry, not release. The PostgreSQL `Journal.releaseSource` implementation checks the saved reference, rechecks the receiver and requests source release under the receiving use guard. It relies on cooperating releasers and stable registry and lock identities.
* *Sender.* For an indexed issuance, the dispatch, worker path, bound entry and paired-call premises of `delivered_sender` relate the confirmed reference to a receiving observation. A successful observe-only restart uses the checked saved reference (`Issue.restart_pinned`). A direct export is a predicate on supplied evidence, not a theorem that the deployed sender preserves it.
:::

:::theorem "checked-publication-observation" (parent := "retained-publication-implementation") (uses := "named-sender-delivery") (lean := "Hydra.Controller.NamedDelivery.Publication.observe_checked, Hydra.Controller.NamedDelivery.Publication.observed_read, Hydra.Controller.NamedDelivery.Archive.handled, Hydra.Controller.NamedDelivery.Publication.bindEntry_iff")
The reassembled order carries its own validation equation. Reusing that result gives exactly the same observation action (`Publication.observe_checked`). The protected entry still has to match the requested occurrence, dispatch, evidence and pinned first confirmation. `Archive.handled` requires a paired handler and codec fidelity for the reply. `Publication.observed_read` also requires the bound lookup and opened receiver. Neither the historical worker observation nor a saved confirmation replaces a fresh receiver response.
:::

:::theorem "receiving-client-agreement" (parent := "retained-publication-implementation") (uses := "checked-publication-observation") (lean := "Hydra.Controller.NamedDelivery.Grpc.client_confirmed_agree, Hydra.Store.NamedReceipt.Receiver.openCall_install")
With both receivers opened for the same order, confirmed client and direct calls for the same request, exact request decoding and handler pairing at the same byte limit, the confirmations agree on the subject and metadata at every path. Installation verifies the receiving closure even on a local hit. Only a miss requires checking and staging from the supplying cache. Neither result authenticates the channel or guarantees future retention.
:::

## When are all the outputs available together?

:::theorem "selected-registry-capture" (parent := "retained-publication-implementation") (uses := "nix-store-interval, nix-retention-registry") (lean := "Hydra.Store.PublicationRefinement.Joint.selected_capture, Hydra.Store.PublicationEvidence.capture_calls, Hydra.Store.PublicationRefinement.Joint.verified_rows")
A positive joint registry observation fixes one capture for the selected roots. Interpret its final query and the intervening verification in one receiving view. Faithful resolutions and direct references, together with acceptance of the resolved artifacts at all verified paths, imply coherence of the receiving table. Use that very observation for transfer or as the first cut of the {bpref "nix-store-interval"}[protection interval].
:::

:::theorem "retained-selection-transfer" (parent := "retained-publication-implementation") (uses := "named-sender-delivery, selected-registry-capture, attributed-job-publication, store-retention-release, joint-observation-exchange, managed-warm-selection-recovery, accepted-realization-substitution") (lean := "Hydra.JobPublication.Transfer.exact, Hydra.Store.PublicationRefinement.Joint.capture_iff, Hydra.Store.PublicationRefinement.Joint.transfer, Hydra.Store.NamedReceipt.Receiver.retainScheduled_direct")
For a successful capture, delivery checks the destination, label, store directory, selector, exact root set and agreement on the receiving rows. With coherent origin and receiving views, `Joint.transfer` gives one transfer for the whole named selection, not one independently chosen observation per output. `Transfer.exact` identifies the resolved closures. For authorized acknowledgments and an ordered enumeration covering the selected names with aligned roots, `retainScheduled_direct` recovers each dispatch and one verified read. At a view interpreting that read, the family is a direct result exactly when one allowed realization supplies all the outputs. Successful delivery alone says nothing about a later release.
:::
