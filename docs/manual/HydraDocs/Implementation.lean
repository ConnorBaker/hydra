import Hydra.Agent
import Hydra.Agent.ExecutionAuthority
import Hydra.Agent.Grpc
import Hydra.Completion.Postgres
import Hydra.Completion.ReservedPostgres
import Hydra.Completion.ReservedSQLite
import Hydra.Completion.SQLite
import Hydra.Controller
import Hydra.Controller.AdmissionLoop
import Hydra.Controller.EvaluationWork
import Hydra.Controller.Planning
import Hydra.Controller.PostgresRealizationRegistration
import Hydra.Controller.PreparedGrant
import Hydra.Controller.Reconcile
import Hydra.Controller.Recoverable
import Hydra.Controller.ReportMaterialization
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Controller.StandingEvaluation
import Hydra.Denotation.CompletionJournal
import Hydra.Evaluator.DerivationJson
import Hydra.Evaluator.Iets
import Hydra.Evaluator.Ingestion
import Hydra.Evaluator.PostgresJournal
import Hydra.Scheduler
import Hydra.Scheduler.Grpc
import Hydra.Scheduler.Placement
import Hydra.Scheduler.Snapshot
import Hydra.Store.Nix
import Hydra.Store.Realization
import Hydra.Web.Http
import Hydra.Web.Jobsets
import VersoBlueprint
import VersoManual
import Hydra.Controller.RealizationHandoff
import Hydra.Evaluator.Capture
import Hydra.Evaluator.Grpc
import Hydra.Evaluator.Grpc.Start
import Hydra.Evaluator.IetsJournal
import Hydra.Evaluator.Profiles
import Hydra.Evaluator.Remote
import Hydra.Evaluator.SQLiteJournal

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Implementations" =>
%%%
tag := "implementations"
%%%

Lean implements streaming admission, the one-shot controller and agent, and a runner for recoverable dispatch. Adapters invoke external tools for evaluation, realization, store operations, and SQL completion. The {ref "backend-conformance"}[conformance criteria] say how each adapter must preserve the observations promised by its interface.

# `iets` evaluation adapter
%%%
tag := "iets-evaluator-adapter"
%%%

The `iets` adapter invokes `iets eval-jobs` to supply observations for the {ref "evaluation-interface"}[evaluation interface]. It uses Lean's process and handle APIs to read the producer's stream and report the invocation's outcome.

The caller attributes each report to the invocation and its selected evaluation store. The pinned evaluator instantiates through a Nix worker connection. Its available evaluation-store transports and the separate build choices are described in {ref "candidate-nix-backends"}[the deployment case study].

:::group "evaluator-backend"
`iets` evaluation
:::

:::definition "iets-job-reports" (parent := "evaluator-backend") (lean := "Hydra.Evaluator.Iets.Report, Hydra.Evaluator.Iets.parseLine")
A job report retains its attribute path, derivation path and named outputs. A named output can have an unknown path.
An error report retains its attribute path, diagnostic and fatal flag.
The Lean adapter interprets each JSON line as one of these observations.
:::

:::definition "iets-report-stream" (parent := "evaluator-backend") (uses := "iets-job-reports") (lean := "Hydra.Evaluator.Iets.run")
Read a line from the process pipe, decode it, and hand it to the consumer before reading the next line. Callback latency provides backpressure. The invocation reports its terminal process outcome separately.
:::

:::definition "iets-evaluation-backend" (parent := "evaluator-backend") (uses := "iets-report-stream, evaluator-report-interface") (lean := "Hydra.Evaluator.Iets.backend")
The adapter supplies a report and its original line as an event. Its interpretation takes the job name and answer from the decoded report. The run operation delegates to the streaming adapter and passes each event to the consumer.
:::

A consumed prefix is finite. The eventual end of the live stream depends on the producer and consumer. Batteries Finite Streams gives terminating folds over pure streams with a finiteness witness. Lean's process and handle APIs supply effectful reads for this pipe.
[Batteries Finite Streams](https://github.com/fgdorais/batteries-finite-streams) [Lean iterators](https://lean-lang.org/doc/reference/latest/Iterators/Iterator-Definitions/)

:::theorem "report-table-refinement" (parent := "evaluator-backend") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.Ingestion.ReportTable.interpret_initial, Hydra.Evaluator.Ingestion.ReportTable.interpret_offer, Hydra.Evaluator.Ingestion.ReportTable.interpret_finish")
Lookup interprets the hash table as a partial function on segmented attribute paths. The empty table denotes the initial prefix. Applying the table's offer operation and interpreting its next state gives the same disposition and prefix as offering in the model. Interpretation also preserves finishing.
:::

:::theorem "iets-discovery-refinement" (parent := "evaluator-backend") (uses := "iets-report-stream, job-membership, absence-requires-coverage")
Interpret a run as discovery for the input snapshot and evaluation context used to invoke `iets`. Relate each delivered report to an answer normalized under that context. An accepted job answer then witnesses membership and can be offered to the admission policy while evaluation continues.
Queries for an accepted named report can use that prefix. Queries that rely on complete discovery of a scope require evidence that covers that scope.
An error or terminal process status is a separate observation. Establish which queries `iets` can certify as covered, including when a walk encounters errors, exits unsuccessfully late, or produces an aggregate report only after traversal.
:::

:::proof "iets-discovery-refinement" (uses := "report-table-refinement, accepted-report-preservation")
Relate stream events to the offers and terminal event of the invocation's table. The checked table interpretation and prefix laws preserve earlier accepted answers. An evaluator correspondence proof must still justify the source and meaning of each offer and the scope of any coverage certificate.
:::

:::definition "derivation-json-observations" (parent := "evaluator-backend") (lean := "Hydra.Evaluator.DerivationJson.decode, Hydra.Evaluator.DerivationJson.parse, Hydra.Evaluator.DerivationJson.Document.find?, Hydra.Evaluator.DerivationJson.Output.path?")
The Lean decoder reads version 4 of the derivation document. It retains store basenames, named output forms, source dependencies, and the requested outputs in each nested input-derivation tree. A literal output path is available only when the document supplies it.
:::

:::theorem "iets-derivation-correspondence" (parent := "evaluator-backend") (uses := "iets-discovery-refinement, derivation-json-observations")
For each accepted job answer, relate its derivation to the graph for the snapshot and context cited by its membership. Interpret job report paths and decoded basenames under the store used for the observation. Carry each nested input requirement and its named output selection into the realization demand. The decoder supplies the representation needed by this interpretation. The graph's correspondence to the job remains an adapter obligation.
[iets command reference](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md) [Derivation JSON](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/api/drvshow.rs)
:::

## Source placement

The Iets process reads its root expression on the evaluator host. The {ref "verification"}[Nixpkgs release VM fixture] fetches two fixed-output source snapshots by Git revision and hash and stages their store paths in the evaluator guest. The harness invokes `eval-jobs` in that guest on the staged `pkgs/top-level/release.nix`. It supplies the source path and revision metadata to the jobset, selects two package jobs for the guest's system and the tarball job, and binds each capture to its own source and selection.

For `eval-jobs --flake` at the current Iets pin, stage a remote root first and supply its local path with a matching, complete lock for its declared inputs. A local `git+file:` reference at an explicit revision can also provide the root. Iets can fetch remote locked dependencies after it opens that root. The tested release path uses a classic expression. [Root and lock rules](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/flakes.md#L11-L74) [Command mode selection](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L274-L301)

The default `--eval-store daemon` selects the Nix worker endpoint for instantiation and supported import-from-derivation builds. Evaluation still runs in the Iets process when this endpoint is remote, so its root expression must be readable there. With instantiation enabled, Iets registers each job's derivation and input closure before emitting its report, and installs roots when given `--gc-roots-dir`. The release fixture uses its guest's daemon, distinct root directories per attempt, and disables import from derivation. A worker can realize in a distinct store after a {bpref "nix-derivation-handoff"}[derivation handoff]. [Evaluation defaults](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L93-L154) [Import-from-derivation store](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L302-L333) [Instantiation and roots](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/instantiate.rs#L63-L127)

## Source and compilation caches

The pinned `eval-jobs` command disables the tracing cache for evaluation results. Compiled expression IR caching stays enabled by default, and the Lean adapter preserves the caller's cache settings. The release VM sets `IETS_CACHE=false` to exercise capture with compute caches disabled. Native source lookup stays active under that setting. [Command implementation](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L270-L286) [Cache settings](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/settings.md#L46-L49)

For a locked remote input, `iets` looks for the expected path in the local Nix store and its private input store. It can then try daemon substitution or fetch the source directly. The native fetch verifies the expected NAR hash when inserting the tree. The private store shares file objects across revisions. Warm reads check indexes and rely on the private payload bytes remaining intact. [Fetch path](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/source/remote.rs#L430-L595) [Fetched inputs](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/explanation/caching.md#L364-L446)

Mutable Git and forge refs use `tarball-ttl` for refresh. Git can reuse an expired cached ref if refreshing it fails. An explicit Git revision can reuse a locally present commit without refreshing a moving ref. The private store's 30-day idle sweep governs a separate lifetime. [Git fetch and refresh](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/fetch/git.rs#L116-L303) [Forge refs](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/source/remote.rs#L1023-L1053) [Cache lifetime](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cachefs.rs#L52-L60)

Lean sets `IETS_NIX_FALLBACK=never` and otherwise inherits the environment. The process reads the operator's `$XDG_CONFIG_HOME/iets/iets.toml` or `~/.config/iets/iets.toml`. Set `--cache-dir` or `IETS_CACHE_DIR` to relocate the caches from `$XDG_CACHE_HOME/iets` or `~/.cache/iets`. [Cache root](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cachefs.rs#L90-L111) [Configuration sources](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/settings.md#iets-toml-files-and-order)

Tarmac is optional for a separate stock Nix tarball workflow configured with its plugin. Its `tarmac://` evaluation store is also a stock Nix plugin feature. A pinned Iets probe rejects that evaluation store selector. The staged-source path uses standard Nix, and Iets uses its native input cache for fetched dependencies. A prefetch workflow still has to place a readable root on the evaluator and meet the required retention policy. See {ref "candidate-nix-backends"}[candidate worker and store capabilities]. [Tarmac fetch cache](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L7-L17) [Tarmac cache and evaluation store](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L54-L71)

# Journal-backed evaluation

The release fixture's harness starts capture on the evaluator guest. An independent controller can poll the native Lean `ReportPages.ReadPage` endpoint during capture or replay its report pages later. The unary call reads an existing attempt and carries its source binding, reports, and terminal marker. The configured evaluator also accepts a separate start call for one of its static profiles. Nix store staging supplies the source and derivation bytes. Keeping the corresponding sources and derivation closures available over a promised interval needs a store retention policy. The {bpref "iets-discovery-refinement"}[evaluator correspondence] must relate the supplied attribution to the bytes and configuration used by the evaluator.

:::group "journal-evaluator-implementation"
Journal-backed evaluation
:::

:::definition "evaluator-journal-capture" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, evaluator-report-interface") (lean := "Hydra.Evaluator.Capture.run")
Bind an attempt to its input observation before starting the producer. Each accepted callback commits the next report before it returns. A journal append fault prevents successful capture even if the producer reports it through a typed outcome. A terminal interpretation supplied by the caller determines whether to record a terminal marker. A replacement producer uses another attempt identity.
:::

:::definition "sqlite-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.SQLiteJournal.openJournal")
The SQLite adapter keeps attempt bindings, ordinal-indexed reports, and terminal outcomes in a local file. One write transaction compares the position or terminal count and commits an immutable record. A page reads the source, reports, and terminal marker through a single read transaction. The adapter retains committed reports for the lifetime of the database. Broader persistence and concurrent-history correspondence remain open.
:::

:::definition "postgres-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.PostgresJournal.openJournal, Hydra.Evaluator.PostgresJournal.reader")
The PostgreSQL adapter stores attempt bindings, reports, and explicit terminal outcomes. Producer operations serialize on the attempt row and acknowledge successful transactions. Each read observes a bounded page and its source and terminal marker together. A reader can reconnect to an initialized journal independently of the producer. Recovery across writer promotion depends on the acknowledged prefix remaining available.
:::

:::definition "iets-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "evaluator-journal-capture, iets-evaluation-backend") (lean := "Hydra.Evaluator.IetsJournal.capture, Hydra.Evaluator.IetsJournal.reader")
The Iets adapter retains original JSON lines and interprets them with the existing report parser. A collected process exit supplies a success or a command failure. An uncertain write, an invalid stream, or process I/O failure leaves the attempt unsealed for inspection. The reader preserves the original source, positions, and terminal count while decoding the page.
:::

:::definition "grpc-evaluation-start" (parent := "journal-evaluator-implementation") (uses := "evaluator-journal-capture, evaluation-start-session") (lean := "Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.Grpc.Start.register, Hydra.Evaluator.Grpc.Start.startOn, Hydra.Evaluator.Grpc.Start.startBoundOn")
The native unary `Start` service accepts a configured profile key and an invocation and attempt identity. The worker configures the executable, source, and evaluation arguments. The bound call also carries an expected binding. A mismatch with the configured binding refuses the call before the journal begin. The client checks the echoed profile and attempt and requires explicit successful gRPC trailers.

The worker returns admission after observing the first committed begin, which permits capture to proceed. An exact repeat observes the existing binding. Admission and replay describe the journal. Subsequent report reads supply evidence of reports and termination. See {bpref "evaluation-start-transport-refinement"}[start correspondence].
:::

:::definition "grpc-evaluation-journal-page" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.Grpc.register, Hydra.Evaluator.Grpc.readPage")
The native Lean gRPC adapter carries a bounded page through one unary protobuf call. Its client checks the echoed attempt and offset, report ordinals, terminal bound, and explicit successful trailers. The pinned unary library exposes the first message of each request and response. This transport accepts at most 256 reports and a 4 MiB encoded reply. When an individual report fits, a caller can retry a larger page with a smaller limit. Peers are trusted to supply observations from the named journal.
:::

:::definition "remote-evaluation-cursor" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, remote-evaluation-page-cursor") (lean := "Hydra.Evaluator.Remote.Cursor.acceptPage, Hydra.Evaluator.Remote.poll, Hydra.Evaluator.Remote.backend")
A poll checks the original source and attempt and delivers fresh reports from the validated page. The consumer keeps the terminal count while draining later pages. The convenience backend replays from ordinal zero and can stop on a local idle budget or cancellation. A coordinator using one-step polls has to recover both the position and the observations or obligations it recorded through that position.
:::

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

:::theorem "nix-realization-refinement" (parent := "nix-realization-backend") (uses := "nix-generated-build-identity, realization-witness")
Interpret an external Nix realization as one admissible witness for the requested derivation and its named output bundle. Generated derivation lookup interprets the selected output in that witness as the next derivation identity. Establish that repeated requests to the adapter used to discharge one demand compose in a coherent interpretation. The checked lookup laws apply within such an interpretation.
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

:::theorem "nix-store-refinement" (parent := "nix-store-backend") (uses := "nix-store-queries, reference-closure")
Interpret successful reference and requisite queries as the immediate reference relation and its reflexive transitive closure. Establish completeness for the queried objects.
Relate the checked paths and their complete outgoing references to one observation in the selected store. A proof using queries taken at different times needs a store guarantee that lets those results be combined. For example, a retained root suffices when the store also keeps its requisite closure accessible while the root is retained. If the caller asks for availability over an interval, establish a usable observation throughout that interval.
:::

# SQL completion adapters
%%%
tag := "sql-completion-adapter"
%%%

PostgreSQL and SQLite provide basic and recoverable variants of the {ref "completion-interfaces"}[completion store interface]. PostgreSQL also provides an assignment guard without durable grant replay. Each mode has its own history schema.

:::group "sql-backend"
SQL completion
:::

:::definition "sql-completion-adapters" (parent := "sql-backend") (uses := "completion-store-interface") (lean := "Hydra.Completion.Postgres.openStore, Hydra.Completion.SQLite.openStore")
The PostgreSQL and SQLite adapters expose the same interface through their respective command-line clients. PostgreSQL locks the request generation while classifying a resolution, and SQLite classifies it within its write transaction.
:::

:::theorem "sql-completion-refinement" (parent := "sql-backend") (uses := "sql-completion-adapters, persistence-contract")
For each adapter, interpret its persisted rows and its receipts as observations of the sequential completion history. Show that concurrent successful calls admit a legal order consistent with real time, and account for unresolved calls that may have committed before losing their reply. State the storage and visibility assumptions under which acknowledged decisions survive and remain readable after a covered failure. The VM scenario exercises specific histories for these obligations.
:::

:::definition "postgres-guarded-completion" (parent := "sql-backend") (uses := "guarded-completion-store") (lean := "Hydra.Completion.Postgres.openGuardedStore")
The guarded PostgreSQL adapter stores the assignment and completion in the same row and classifies resolution while holding that row's lock. A grant compares the expectation and updates the assignment in one SQL command. A receipt returns to Lean after the database client reports a successful commit. Trusted controllers hold write access and bind worker proposals to the corresponding assignment. The numeric representation bounds successors. An allocation beyond that bound can fail with an I/O error.
:::

:::definition "postgres-recoverable-grants" (parent := "sql-backend") (uses := "recoverable-completion-store") (lean := "Hydra.Completion.Postgres.openRecoverableStore")
The PostgreSQL adapter serializes grant and resolution operations on the generation row. It records the first grant result, including a refused comparison, together with the claimant, expectation, and descriptor. A successful grant changes the current assignment in the same transaction. Each confirmed operation returns after commit. The adapter polls one known generation at a time and bounds the work descriptor and assignment representation. Its stored receipts identify earlier grants even after replacement or resolution.
:::

:::definition "sqlite-recoverable-grants" (parent := "sql-backend") (uses := "recoverable-completion-store") (lean := "Hydra.Completion.SQLite.openRecoverableStore")
SQLite exposes the same recoverable operations through a local database. An immediate write transaction records the original receipt and advances the current assignment on a successful comparison. The adapter checks claimant and assignment in the transaction that resolves a proposal. Assignment stamps use canonical decimal text, and the descriptor is limited to 16 KiB of UTF-8. This mode uses a rollback journal with extra synchronization.
:::

The guarded adapter must establish {bpref "guarded-outcome-refinement"}[authorized resolution] across concurrent replacement and completion. The recoverable adapter also needs to establish {bpref "assignment-grant-recovery"}[receipt and dispatch recovery]. The fixtures exercise committed operations against a live writer. Both obligations require a precise account of which database failures preserve that history.

The native Lean gRPC fixture exposes reserve, grant, pending dispatch, resolve, and read through the recoverable store. A worker report carries its generation, claimant, and assignment in the {bpref "worker-completion-session"}[local session type]. The fixture supplies trusted identities, and the store compares them with the durable grant. Relating their RPC histories to the completion contract remains part of {bpref "completion-session-refinement"}[runtime refinement].

## Discover current grants

:::definition "sql-dispatch-discovery" (parent := "sql-backend") (uses := "current-grant-discovery-interface, postgres-recoverable-grants, sqlite-recoverable-grants") (lean := "Hydra.Completion.Postgres.openDispatchDiscovery, Hydra.Completion.SQLite.openDispatchDiscovery")
Each SQL adapter can enumerate generation keys that currently have a pending assignment with a recorded grant. The caller selects the configured ledger or the generations of one request. Results contain distinct keys in unspecified order. Terminal generations and reservations without grants are excluded. After discovery the runner reads the current dispatch for the chosen generation, since its grant can change between observations.
:::

## Completion with a unit-slot pool

:::definition "sql-unit-reserved-grants" (parent := "sql-backend") (uses := "unit-reserved-completion-store, atomic-reservation-and-grant") (lean := "Hydra.Completion.ReservedSQLite.openStore, Hydra.Completion.ReservedPostgres.openStore")
Each configured ledger owns one named pool with a fixed quota. Its reserved history is separate from the ordinary recoverable ledger, including when the two use the same numerical request keys. PostgreSQL serializes capacity changes at the pool row. SQLite uses an immediate write transaction. A fresh successful grant records the assignment and its unit hold together. A capacity refusal leaves the operation fresh. An exact retry of an earlier comparison returns its durable receipt even while the pool is full.
Authority reads recover the current or terminal assignment for one generation, including the predecessor after a pending assignment has settled. The held inventory separately observes all outstanding holds, including superseded assignments and resolved generations. Discovery and dispatch require a current pending assignment with a hold. Settlement releases the exact attempt's hold and preserves the recorded authority. The trusted caller must establish that the work charged to that hold has stopped.
The historical receipt lookup reads one operation in the configured authority and applies the same exact comparison as replay, including claimant mismatch and descriptor conflict. It can observe a prior grant after the hold is settled. It performs no comparison for new work and leaves capacity unchanged.
Pinned SQL probes exercised competing grants, independent ledgers, receipt replay, takeover, and exact settlement. The {ref "verification"}[reserved-grants VM fixture] also exercises contention for one slot, recovery after a lost grant reply, and reads of settled pending authority on both engines. The pool bounds held slots. Repeated physical invocations under one grant can consume separate resources, so a bound on physical work needs corresponding launch or accounting guarantees. Relating the SQL operations and failures to the abstract reservation history remains a backend refinement obligation.
:::

## Caller-side grant proposals

:::definition "sqlite-grant-proposal-journal" (parent := "sql-backend") (uses := "grant-proposal-journal-interface") (lean := "Hydra.Controller.SQLiteGrantProposalJournal.openJournal")
SQLite stores the original generation, operation, claimant, expected assignment, and descriptor under a caller-supplied scope. Reopening the same file and scope recovers the exact pending call or its settled receipt. A changed call at that identity conflicts. Settlement accepts a recorded comparison associated with the exact call by the trusted caller. Capacity refusals leave the call pending.

The pinned SQLite probe reopened a prepared call in a fresh process, committed its grant against a separate authority ledger, and killed that process before it recorded settlement. A fresh caller recovered the full original call, retried it against the same authority, and settled the recovered receipt. The probe also exercised scope isolation and conflicts on changed calls and receipts. The storage interpretation for concurrent calls and failures remains open.
:::

# Committed completion journal

:::group "completion-journal-representation"
Completion journal representation
:::

:::theorem "completion-journal-refinement" (parent := "completion-journal-representation") (uses := "grant-receipt-replay") (lean := "Hydra.Completion.Journal.commit_refines, Hydra.Completion.Journal.replay_grant_of_append")
A finite sequence of committed commands provides another representation of the recoverable authority state. Interpreting a committed append produces the same reply and next state as executing the command on the interpreted state. Recovering an extension of the journal preserves the original receipt for an exact grant retry. A storage adapter still has to establish which appends commit, which observations see them, and which appends survive failure.
:::

:::theorem "completion-journal-refusal-counterexample" (parent := "completion-journal-representation") (uses := "completion-journal-refinement") (lean := "Hydra.Completion.Journal.forgetting_refusals_changes_retry")
Two recovered histories have the same pending observation and no pending dispatch. One recorded a refused grant before reservation. Repeating that grant returns the original refusal in that history and grants an assignment in the history that omitted the refusal.
:::

# Evidence-bearing completion

The {bpref "evidenced-terminal-history"}[checked model] binds an immutable success reference in the guarded completion transition. Its {bpref "evidenced-completion-store"}[opt-in signature] can read that reference and project it to the ordinary completion status. The current recoverable SQL adapters record status and assignment. A backend for the richer signature still needs to persist the full decision and make the referenced evidence readable after a lost reply. A historical reference describes the accepted observation. Later availability and retention need evidence for the requested observation or interval.

# One-shot controller, scheduler, and agent
%%%
tag := "one-shot-controller"
%%%

:::group "one-shot-roles"
One-shot Lean roles
:::

The scheduler checks the selected-job rule of the {ref "admission-interface"}[admission interface] for one job and requested output.

:::theorem "selected-job-admission" (parent := "one-shot-roles") (uses := "discovery-observation, accepted-report-preservation, report-table-refinement") (lean := "Hydra.Scheduler.admit_iff, Hydra.Scheduler.admit_finish")
For one job and output selection, admission with the table's source is equivalent to a positive lookup for that job and a declaration of the requested output name. The path of that output may still be unknown. Finishing and any coverage certificate preserve this admission result.
:::

:::definition "controller-with-evaluator" (parent := "one-shot-roles") (uses := "evaluator-report-interface, report-table-refinement") (lean := "Hydra.Controller.runWith, Hydra.Controller.BackendResult")
The controller takes an evaluator backend, a source attribution, an admission policy, and a work action. Each fresh accepted binding lets the policy inspect the table. The controller launches at most one task and does so before calling the report observer. Equal duplicate reports leave the table and task alone. A conflicting report preserves the earlier binding and raises a consumer error. The controller relies on the backend making serial callbacks and ending delivery before it returns or raises an I/O error. It joins any started work, returns evaluation and work outcomes separately, and seals the accepted table without a coverage certificate.
:::

:::definition "single-job-controller" (parent := "one-shot-roles") (uses := "controller-with-evaluator, selected-job-admission, iets-evaluation-backend") (lean := "Hydra.Controller.runOne, Hydra.Controller.RunResult")
This controller specializes the backend-driven controller to an `iets` invocation and a selection of one output from one job. It uses the selected-job admission rule and starts the supplied work when that selection becomes eligible. The caller supplies the source attribution. The evaluator and task run within the scope of one invocation.
:::

The `hydra-run controller` command wires the controller to the {bpref "nix-realization-agent"}[Nix realization agent]. The `schedule` and `agent` commands also expose admission and realization as separate JSON operations. The CLI takes one store selector for realization. Iets receives its own evaluation-store arguments. Each invocation handles one selection. The report callback starts the selected work in a separate Lean task, so build I/O can overlap the continuing evaluator and its serial callbacks. The controller replies after both operations return. In the registration VM fixture, two sequential worker builds finish while the evaluator is still open. A promise of later usability requires evidence from the destination store at the promised observation.

# Jobset web gateway

:::group "jobset-web-implementation"
Jobset service and HTTP gateway
:::

:::definition "jobset-web-gateway" (parent := "jobset-web-implementation") (uses := "jobset-gateway-session, controller-with-evaluator, selected-job-admission") (lean := "Hydra.Web.Jobsets.openWith, Hydra.Web.Jobsets.openService, Hydra.Web.Http.serve")
The process-local jobset runtime implements the shared list, read, and trigger interface. It keeps the latest run for each configured jobset and coalesces triggers while that run is active. The controller can start a configured realization as soon as a report supplies its selected output. Evaluation and build statuses remain separately observable.

The HTTP adapter serves the same interface over JSON on IPv4 loopback. It maps an unknown jobset to HTTP 404, a disabled trigger to 409, and an accepted trigger to 202 with its run identity and reuse flag. The web application supplies operator authorization. The protocol correspondence and restart guarantees remain open. See {ref "lean-web-deployment"}[web deployment].
:::

# Live worker control

:::group "worker-control-implementation"
Live worker authority and transport
:::

:::definition "grpc-worker-control" (parent := "worker-control-implementation") (uses := "worker-control-session, unit-reserved-completion-store, nix-derivation-handoff") (lean := "Hydra.Agent.ExecutionAuthority.openNix, Hydra.Agent.ExecutionAuthority.Worker.start, Hydra.Agent.ExecutionAuthority.Worker.confirmQuiescence, Hydra.Agent.ExecutionAuthority.Worker.settle, Hydra.Agent.Grpc.register, Hydra.Agent.Grpc.callOn")
The native `Control` service binds an exact dispatch to one live worker. The first start rechecks the held dispatch and records one local action. An exact repeat observes that action. The client checks the echoed dispatch and operation. The worker supplies observations for one named output and proposes guarded completion when the submitted evidence matches its recorded result.

A quiescence command consults the worker's execution verifier. Its caller supplies the handle. The packaged Nix worker's verifier always declines to attest after launch, so a returned result leaves the launched hold charged. The worker can revoke and settle a permission that never started. This process-local authority requires additional {bpref "worker-execution-refinement"}[correspondence] for worker restart and effects outside the local action.
:::

# Recoverable dispatch runner

:::group "recoverable-dispatch-implementation"
Recoverable dispatch runner
:::

:::definition "prepared-reserved-grant" (parent := "recoverable-dispatch-implementation") (uses := "grant-proposal-journal-interface, reserved-grant-runtime-trace, read-only-grant-receipt") (lean := "Hydra.Controller.PreparedGrant.run, Hydra.Controller.PreparedGrant.Result, Hydra.Controller.PreparedGrant.recoverReceipt")
The controller prepares the exact call before invoking the reservation authority. A settled preparation returns its historical receipt. An unsettled exact preparation submits the call and records settlement only for a returned comparison receipt. It exposes uncertainty separately at preparation, submission, and settlement. A replacement can present a pending call without recomputing its arguments, using the original logical authority.

A pending call may still be the first submission. The caller must establish that its authorization remains valid through the comparison or use an authority that rechecks it at commit. This operation processes one proposal. Choosing which work to propose and when to retry remains a scheduling policy.

A controller recovering a receipt without submitting work uses the read-only path. It checks the exact durable preparation, looks for its comparison at the original logical authority, and records settlement when it finds the exact receipt. An unrecorded result describes the read snapshot. An outstanding submission can still commit later.
:::

:::definition "completion-execution-view" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-completion-store, unit-reserved-completion-store") (lean := "Hydra.Completion.RecoverableStore.execution, Hydra.Completion.ReservedStore.execution")
Both stores supply the `Execution` capability for dispatch lookup and guarded resolution. The reserved store's lookup selects current pending assignments with a hold. The caller acquires grants and settles physical work through separate operations.
:::

:::definition "recoverable-generation-runner" (parent := "recoverable-dispatch-implementation") (uses := "completion-execution-view, current-dispatch-recovery") (lean := "Hydra.Controller.Recoverable.runClassified, Hydra.Controller.Recoverable.ClassifiedResult, Hydra.Controller.Recoverable.runWith, Hydra.Controller.Recoverable.runOne, Hydra.Controller.Recoverable.Result")
The runner is generic in operation identity, claimant, work descriptor, and evidence. The caller supplies an execution capability, one known request generation, and a work action for the recorded claimant. The runner reads the pending dispatch and passes its descriptor and assignment to that action. With evidence available, `runClassified` asks the caller's policy to propose a terminal outcome or abstain. Missing evidence, abstention, and work or policy I/O errors leave resolution unattempted.
Resolution checks the original claimant and assignment. A replacement can make the proposal stale. The returned result includes the exact proposed outcome whenever resolution was attempted, including a stale receipt or an I/O error that leaves commitment uncertain. This is an in-process observation. Recovering the submitted command after process loss requires durable command evidence. `runWith` retains the Boolean success policy and returns the original stage result. `runOne` supplies the ordinary store's execution capability.
The policy establishes the conditions it actually checks. Concurrent runs and retries can repeat physical effects. Capacity settlement is separate, and a mutable destination needs its own authority check when obsolete attempts can affect it. Recovering publication evidence after a lost response requires the richer completion signature and a backend that persists it.
:::

## Bounded reconciliation

:::definition "bounded-dispatch-reconciliation" (parent := "recoverable-dispatch-implementation") (uses := "current-grant-discovery-interface, recoverable-generation-runner") (lean := "Hydra.Controller.Reconcile.runWith, Hydra.Controller.Reconcile.run, Hydra.Controller.Reconcile.SweepError")
One sweep reads the supplied inventory once and keeps the first occurrence of each generation key. A pool of at most the requested number of local tasks works through that inventory. Newly visible keys can enter a later sweep. Each task reads the generation's current dispatch through the supplied execution capability and uses the runner's work and evidence callbacks. The sweep waits for its tasks and returns results in first-seen key order. The `run` entry point uses ordinary recoverable discovery and execution.
An empty inventory succeeds. A zero task limit is rejected before discovery, and a failed discovery returns a separate error. Individual results may report work failure or the absence of a current dispatch. With reserved execution, a generation settled after inventory may have no dispatch at lookup. A replacement during work can make the original resolution stale while both holds remain charged. The local bound applies to one sweep. Fairness across sweeps, duplicate physical launches, and global resource capacity need separate guarantees.
:::

## Standing evaluation on a supplied snapshot

:::theorem "standing-evaluation-snapshot-plan" (parent := "recoverable-dispatch-implementation") (uses := "standing-policy-reconciliation") (lean := "Hydra.Controller.StandingEvaluation.Snapshot.outstanding_refines, Hydra.Controller.StandingEvaluation.mem_plan, Hydra.Controller.StandingEvaluation.RegistrationResult.descriptor")
When the finite snapshot gives exactly the source pairs from results accepted by one evidence rule for the scope, its outstanding list denotes the outstanding standing demand. Each request can apply its own test to the paired occurrence and effective inputs. A plan selects exactly the outstanding requests that permit the original source pair of the supplied resolved input. The plan describes that snapshot, and a later decision still checks current demand and authority.
A registration receipt carrying a key and attempt supplies the descriptor for that original resolved input. Conflict or exhaustion supplies no descriptor. A backend still has to establish the committed snapshot and durable registration guarantees.
:::

## Evaluation work from a dispatch

:::definition "evaluation-dispatch-work" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-generation-runner, evaluator-journal-capture, remote-evaluation-cursor") (lean := "Hydra.Controller.EvaluationWork.Descriptor, Hydra.Controller.EvaluationWork.run, Hydra.Controller.EvaluationWork.observe, Hydra.Controller.EvaluationWork.work")
The descriptor carries an explicit evaluation attempt identity and its immutable inputs. The capture operation starts the producer only after a fresh journal binding. An exact replay observes that same attempt and recovers a stored seal when available. An open or unsealed attempt supplies no terminal evidence. A replacement that must rerun evaluation needs its own attempt identity.
The recovered evidence carries the descriptor and the journal's committed terminal marker, including the producer outcome and exclusive report count. The observer validates the attempt and input binding on one bounded page. Readers can consume reports while evaluation runs, and complete report delivery and coverage require their own evidence. Under `runClassified`, the caller can propose failure from a known unsuccessful exit recorded in that seal. A capture I/O failure leaves the decision unattempted. The proposed outcome still goes through the original dispatch authority.
The callable operations and their focused probes cover these interactions. The {bpref "discovery-session-refinement"}[discovery] and {bpref "completion-session-refinement"}[completion] refinements still need to relate actual starts, callbacks, durable observations, and guarded resolution to the allowed typed runtime traces across interruption, replay, and replacement.
:::

## Realization registration from reports

:::definition "realization-registration-recovery" (parent := "recoverable-dispatch-implementation") (uses := "realization-citation-from-membership") (lean := "Hydra.Controller.RealizationHandoff.recover")
A recovery sweep reads committed citations and requests their registration through a supplied capability. The capability promises a stable logical key for exact retries, including after authority changes. A failed scope read stops the sweep. An uncertain registration reply remains local to that citation and can be retried from the committed source. Current demand and assignment authority govern subsequent dispatch.
:::

:::definition "sql-realization-registry" (parent := "recoverable-dispatch-implementation") (uses := "selection-registration-interface, realization-registration-replay") (lean := "Hydra.Controller.SQLiteRealizationRegistration.openRegistration, Hydra.Controller.PostgresRealizationRegistration.openRegistration")
Both adapters own a configured exclusive request-ID interval. A transaction compares the exact origin and evidence and either recovers the existing key or allocates a fresh one. Conflicting evidence and exhaustion preserve prior bindings. Their inventory exposes registered requests, including requests awaiting a first grant. Other completion writers must respect the configured interval. PostgreSQL calls must reach the same logical registry or a successor preserving its acknowledged prefix.
:::

:::definition "iets-report-materialization" (parent := "recoverable-dispatch-implementation") (uses := "report-materialization-contract, remote-evaluation-cursor") (lean := "Hydra.Controller.ReportMaterialization.step")
The materializer applies one accepted remote page to its Iets report table. For a newly accepted positive binding it registers the caller's selected requests with the original source and ordinal. A duplicate report at a later raw ordinal supplies no new registration. A successful step returns the advanced cursor and table after all selected registrations acknowledge. An uncertain reply can leave a committed subset, so recovery can replay from the earlier accepted state and recover the same keys.
:::

# Build placement and worker supervision
%%%
tag := "build-placement-and-supervision"
%%%

:::group "placement-implementation"
Placement and admission
:::

:::theorem "finite-placement-validation" (parent := "placement-implementation") (uses := "reservation-capacity-preservation") (lean := "Hydra.Scheduler.Placement.plan_valid, Hydra.Scheduler.Placement.validate_iff, Hydra.Scheduler.Placement.Feasible.withinCapacity")
The finite reference planner visits work in supplied order and selects at most one offered placement per identity. The validator accepts a supplied batch exactly when the selections are offered, have distinct work identities, and remain admissible in the simulated states left by earlier selections. Starting within capacity, that replay preserves the limits in the supplied snapshot. Offered placements can charge multiple resources, including time slots. The {bpref "sql-unit-reserved-grants"}[current SQL pool] charges one slot per accepted grant and checks its current holds at the transaction.
:::

## Snapshot planning service

:::theorem "snapshot-placement-validation" (parent := "placement-implementation") (uses := "finite-placement-validation, placement-snapshot-interface") (lean := "Hydra.Scheduler.Snapshot.plan, Hydra.Scheduler.Snapshot.plan_valid, Hydra.Scheduler.Snapshot.validate_selections, Hydra.Scheduler.Snapshot.validate_capacity")
A snapshot supplies a correlation identity, finite resource limits and held charges, and ordered requests with offered machine alternatives. Each request has a stable identifier and an evaluation or realization kind. Resource names can describe machine-local or shared capacity. The caller accounts for still-charged work, including superseded assignments that have yet to settle.

The planner checks the input, chooses the first fitting offer for each request in supplied order, and omits requests with no fitting offer. Every successful plan passes the validator for the same snapshot. Lean proves that an accepted result preserves snapshot identity and selects distinct request identities, each with its exact offered kind, machine, and demand. For each declared resource, its held load plus the sum of the selected charges is at most its limit. The caller supplies the coherent inventory and eligible offers. The reservation authority rechecks current eligibility and capacity before recording a grant.
:::

:::definition "grpc-snapshot-planner" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Grpc.register, Hydra.Scheduler.Grpc.planOn")
The `hydra-scheduler` app serves the unary `hydra.scheduler.v1.Scheduler/Plan` RPC over h2c. Start it with `nix run .#hydra-scheduler -- HOST:PORT`. Each protobuf request carries the complete planning input and supplies an explicit held quantity for every declared resource, including zero. Each offer can omit demand entries that have zero charge. All quantities are canonical unsigned decimal strings. The caller establishes every required baseline quantity and offers only machines whose eligibility it has established.

The server validates the full result against the supplied snapshot before replying. The reply echoes the snapshot identity and gives the selected request, alternative, and machine identifiers. The current application caps request and reply payloads at 256 KiB. A Lean client uses one call at a time per channel, checks successful trailers, reconstructs selected offers from the original request, and validates the whole reply. The service computes advisory placements. History, reservation, assignment, and dispatch belong to the caller and the services that own those effects.
:::

:::definition "validated-placement-candidates" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Controller.Planning.Offers, Hydra.Controller.Planning.candidates")
The controller captures one snapshot and a local map from each offered request and alternative to its exact grant call. It submits the snapshot to a supplied planner, validates the entire returned plan against that same snapshot, then recovers the original calls in reply order. A planner failure, an invalid plan, or a missing local binding prevents the batch from supplying candidates. The caller establishes that the local bindings identify the offered work. The bridge returns grant proposals for later authorization and submission.
:::

:::definition "scoped-grant-admission-loop" (parent := "placement-implementation") (uses := "prepared-reserved-grant") (lean := "Hydra.Controller.AdmissionLoop.reconcile, Hydra.Controller.AdmissionLoop.run")
One reconciliation reads the pending proposal inventory and recovers the exact receipts before considering fresh proposals. An unreadable inventory ends that sweep. A successful lookup with no receipt can lead to resubmitting the original call under authorization that holds through commit. A generation present in the initial pending inventory is deferred for fresh proposals throughout that sweep. The loop considers at most one fresh candidate per remaining generation. It runs once at startup and again on caller-supplied wakes. Another controller can prepare work concurrently. Operation identity allocation and the live authority's grant checks still govern these calls. A worker separately reads current dispatch before acting.
:::

## Placement inputs and alternatives

The caller can use per-machine platform and feature capabilities to form eligible offers. It can also use observations of which source or derivation closures are already available at a candidate machine, and profiled demand or duration, to order offers or choose their charges. The snapshot service consumes the resulting offers, exact limits, and held charges. Availability and historical measurements can change before dispatch. [Worker capability reports](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/worker/caps.rs#L52-L86) [Worker input availability checks](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/worker/build.rs#L188-L233) [Profile recording](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L86-L120)

Tribuchet provides examples for a future Hydra scheduler. Its public placement branch ranks eligible workers with idle agents by projected load relative to their cores and, where comparable, their memory. Estimates use prior runs of a build's package name, with fallbacks for sparse history. This branch logs placements above predicted memory. A later branch uses estimated memory in admission for some workers and allows an oversized build to try the largest eligible worker when idle. These are alternative placement policies. [Placement ranking](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement/rank.rs#L45-L105) [Demand history](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement/history.rs#L260-L290) [Dispatch accounting](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement.rs#L158-L163) [Memory admission](https://github.com/ConnorBaker/tribuchet/blob/69d625a24257183662ca561acf8a09acbf2f62ab/crates/tribuchet/src/hub/placement.rs#L118-L126)

Tribuchet's `worker-speed-finish` branch implements its own linear solver for estimating relative worker speeds. It compares runs of the same build key and uses Gaussian elimination to solve the ridge regression's normal equations. The queue scan uses those factors to rank eligible workers for each ready build by estimated finish time under projected load. It can favor slower workers for short builds and falls back to projected load when timing data are missing. The solve estimates speeds across workers. The placement rule makes a greedy choice for each build. [Worker speed model](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/speed.rs#L1-L44) [Linear solve](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/speed.rs#L283-L322) [Placement using speed estimates](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/rank.rs#L148-L203)

A HiGHS adapter could propose a batch of assignments from a snapshot and report the solver's reason for stopping separately from the presence of a usable incumbent. A time-limited solve can return a candidate or leave the caller without one. Decode candidate placements into discrete assignments and check them exactly, including any assignments obtained by rounding. The {bpref "finite-scoped-capacity-check"}[finite capacity checker] verifies resource charges in one supplied state. The authority still has to check eligibility, current assignments, and shared capacity when it records a reservation. Concurrent planners can each find a feasible assignment from the same last free slot. See {bpref "authority-and-capacity"}[authority and capacity]. [HiGHS model statuses](https://ergo-code.github.io/HiGHS/dev/structures/enums/#HighsModelStatus) [HiGHS solution information](https://ergo-code.github.io/HiGHS/dev/structures/structs/HighsInfo/)

Tribuchet's Linux CPU arbiter samples demand and can freeze parallel followers behind an older saturated build. It checks the memory those followers would keep pinned and observes whether a requested freeze takes effect. The agent thaws a build when its local control lease ends. The worker separately supervises cancellation and counts build timeouts and log silence in running time. An implementation that enforces physical capacity must keep charging resources a frozen or superseded process can still consume. Revoking an assignment can immediately fence its reports while the process still runs, and a running-time limit alone gives no wall-clock bound for a paused process. [CPU arbiter](https://github.com/ConnorBaker/tribuchet/blob/9770ad56ae90af452d22ef032cb28ddf6b6aed8c/crates/tribuchet/src/worker/arbiter.rs#L1-L21) [Freeze control and cleanup](https://github.com/ConnorBaker/tribuchet/blob/539430f846447008a47f31498e6b7723568a6ef8/crates/tribuchet/src/worker/agent/cgroup.rs#L88-L120) [Timeout supervision](https://github.com/ConnorBaker/tribuchet/blob/3a669231227b5638bc94f69954a38b9516341fed/crates/tribuchet/src/worker/build/agent_exec.rs#L252-L290)

Tribuchet records up to 64 points of running time, CPU use, runnable threads, and sampled memory per build. Its profile test distinguishes a long serial phase followed by a parallel burst. The integration branch stores the profile alongside the result, and its placement policy uses aggregate estimates of cores, peak memory, and running time. A future Hydra planner could stagger builds so one build's parallel burst overlaps another's serial phase. Duration and demand estimates can be wrong, so any guaranteed capacity bound still needs corresponding reservations and enforcement. [Late-burst test](https://github.com/ConnorBaker/tribuchet/blob/2fdf37e34928ea166568ccb51d67b37eafc90716/crates/tribuchet/src/worker/arbiter/profile.rs#L156-L180) [Profile recording](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L86-L117) [Aggregate placement](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/placement.rs#L409-L465)

Tribuchet correlates staging diagnostics with build IDs. Its VM scenarios cover cases where memory pressure should prevent freezing and where a freeze should pause timeout accounting. A delayed progress report can still describe an earlier attempt. The guarded completion interface determines which attempt can resolve the request. Placement informed by these measurements and worker supervision remain prospective for Hydra. [Staging diagnostics](https://github.com/ConnorBaker/tribuchet/blob/f96527d5fbc62cefbb10963c6ac43900867be6af/crates/tribuchet/src/worker/build/report.rs#L8-L27) [Freezing VM scenarios](https://github.com/ConnorBaker/tribuchet/blob/43dcfc70471f11e93a6528b9e1f5f91e01768573/crates/tribuchet/tests/e2e/pairs.rs#L26-L45)
