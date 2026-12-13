import Hydra.Agent
import Hydra.Completion.ReservedPostgres
import Hydra.Completion.ResourceReservation
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Controller.DurableQueue.SQLiteCursor
import Hydra.Controller.NamedEvaluationConsumer
import Hydra.Controller.NamedEvaluationConsumer.SQLite
import Hydra.Controller.NamedEvaluationMaterialization
import Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix
import Hydra.Controller.NamedEvaluationMaterialization.Refinement
import Hydra.Controller.NamedEvaluationMaterialization.SQLite
import Hydra.Controller.ParallelEvaluation
import Hydra.Controller.PositiveDiscovery
import Hydra.Controller.PostgresRealizationRegistration
import Hydra.Controller.RealizationHandoff
import Hydra.Controller.RemoteEvaluationWork
import Hydra.Controller.RemoteEvaluationWork.Descriptor
import Hydra.Controller.RemoteEvaluationWork.Grpc
import Hydra.Controller.RemoteEvaluationWork.NamedCapacity
import Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Binding
import Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart
import Hydra.Controller.RemoteEvaluationWork.NamedCapacity.StartObservation
import Hydra.Controller.RemoteEvaluationWork.Quiescence
import Hydra.Controller.ReportMaterialization
import Hydra.Controller.ReportMaterialization.Core
import Hydra.Controller.ReportMaterialization.Streaming
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Controller.ShardAuthority.IetsCoverage
import Hydra.Controller.ShardAuthority.IetsRun
import Hydra.Controller.ShardAuthority.JournalBinding
import Hydra.Controller.ShardAuthority.Materialize
import Hydra.Controller.ShardAuthority.Replacement
import Hydra.Controller.ShardAuthority.ReplayCheckpoint
import Hydra.Controller.ShardAuthority.SQLite
import Hydra.Controller.ShardAuthority.SQLite.ReportRefinement
import Hydra.Controller.ShardAuthority.Sealing
import Hydra.Evaluator.Capture
import Hydra.Evaluator.DerivationEvidence
import Hydra.Evaluator.DerivationJson
import Hydra.Evaluator.DerivationPublication
import Hydra.Evaluator.DerivationPublication.Repair
import Hydra.Evaluator.DerivationPublication.Repair.SQLite
import Hydra.Evaluator.Grpc
import Hydra.Evaluator.Grpc.Endpoint
import Hydra.Evaluator.Grpc.ReportRanges
import Hydra.Evaluator.Grpc.ReportRanges.Conversation
import Hydra.Evaluator.Grpc.ReportRanges.History
import Hydra.Evaluator.Grpc.ReportRanges.JournalPull
import Hydra.Evaluator.Grpc.ReportRanges.Reader
import Hydra.Evaluator.Grpc.ReportRanges.Refinement
import Hydra.Evaluator.Grpc.ReportRanges.SQLite
import Hydra.Evaluator.Grpc.ReportRanges.Seal
import Hydra.Evaluator.Grpc.ReportRanges.Session
import Hydra.Evaluator.Grpc.Start
import Hydra.Evaluator.Grpc.Start.Observation
import Hydra.Evaluator.Iets
import Hydra.Evaluator.IetsContext
import Hydra.Evaluator.IetsInventory
import Hydra.Evaluator.IetsInventory.Agreement
import Hydra.Evaluator.IetsInventoryJournal
import Hydra.Evaluator.IetsInventoryLive
import Hydra.Evaluator.IetsInventoryProfile
import Hydra.Evaluator.IetsInventoryProfile.Binding
import Hydra.Evaluator.IetsJournal
import Hydra.Evaluator.IetsStats
import Hydra.Evaluator.Ingestion
import Hydra.Evaluator.InputStaging
import Hydra.Evaluator.Journal
import Hydra.Evaluator.JournalAuthority
import Hydra.Evaluator.JournalAuthority.SQLite
import Hydra.Evaluator.ManagedIets
import Hydra.Evaluator.ManagedIets.Detached
import Hydra.Evaluator.NixEvalJobs
import Hydra.Evaluator.PostgresJournal
import Hydra.Evaluator.Prelaunch
import Hydra.Evaluator.Profiles
import Hydra.Evaluator.Profiles.Attribution
import Hydra.Evaluator.Profiles.Binding
import Hydra.Evaluator.Profiles.ManagedObservation
import Hydra.Evaluator.Remote
import Hydra.Evaluator.Remote.Poll
import Hydra.Evaluator.SQLiteJournal
import Hydra.Evaluator.ShardPlanner
import Hydra.Evaluator.Usage
import Hydra.Evaluator.Usage.Execution
import Hydra.Protocol.EvaluationPrelaunch
import Hydra.Store.VerifiedTransfer
import Hydra.Transport.Grpc
import Hydra.Web.Jobsets.Durable
import Hydra.Web.Jobsets.DurableEvaluator
import Hydra.Web.Jobsets.EvaluationAdmission
import Hydra.Web.Jobsets.IetsDurableEvaluator
import Hydra.Web.Jobsets.PostgresMode
import Hydra.Web.Jobsets.ShardConfig
import Hydra.Web.Jobsets.Sharded
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Evaluation and reports" =>

Follow a report from the evaluator through the journal to a realization request. The {ref "report-registration-protocol"}[checkpoint protocol] identifies which registrations must survive replay. See the {ref "check-open-producer"}[open evaluation checks] for work admitted before the producer finishes.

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

## From reported costs to discovery evidence

:::definition "iets-attribute-cost" (parent := "evaluator-backend") (uses := "iets-job-reports") (lean := "Hydra.Evaluator.IetsStats.Observation, Hydra.Evaluator.IetsStats.observations")
Project the optional per-attribute measurements from a committed journal page. Each sample retains its attempt, source, attribute name, and report ordinal. The parser accepts either reading independently. Replaying a report supplies the same sample in that journal's namespace. These are scheduling observations, and discovery proceeds when either reading is unavailable.
:::

:::definition "evaluator-cgroup-usage" (parent := "evaluator-backend") (uses := "scoped-cpu-accounting") (lean := "Hydra.Evaluator.Usage.Execution, Hydra.Evaluator.Usage.observeLinuxCgroup")
For a caller-attested dedicated and terminated Linux cgroup, observe CPU microseconds and peak charged memory for the exact physical execution. An unavailable reading remains explicit. Provisioning and retaining such a scope are deployment responsibilities. Physical work outside that cgroup needs its own accounting.
:::

:::theorem "report-table-refinement" (parent := "evaluator-backend") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.Ingestion.ReportTable.interpret_initial, Hydra.Evaluator.Ingestion.ReportTable.interpret_offer, Hydra.Evaluator.Ingestion.ReportTable.interpret_finish")
Lookup interprets the hash table as a partial function on segmented attribute paths. The empty table denotes the initial prefix. Applying the table's offer operation and interpreting its next state gives the same disposition and prefix as offering in the model. Interpretation also preserves finishing.
:::

:::theorem "iets-positive-discovery-refinement" (parent := "evaluator-backend") (uses := "report-table-refinement, job-membership") (lean := "Hydra.Controller.PositiveDiscovery.check, Hydra.Controller.PositiveDiscovery.Citation.membership, Hydra.Controller.PositiveDiscovery.Citation.record_lookup")
A successfully materialized prefix can justify positive membership while the producer remains open. A checked citation requires the original attempt and immutable journal binding, the segmented name's first retained ordinal, and the exact positive answer in the accepted table. Recording a compatible result exposes that membership with its original input provenance. Provisioning ties the binding to the source, execution context, and journal authority.
:::

:::theorem "iets-discovery-refinement" (parent := "evaluator-backend") (uses := "iets-report-stream, iets-positive-discovery-refinement, absence-requires-coverage") (tags := "open-obligation")
*Open obligation.* Interpret the full run as discovery for the input snapshot and effective context of the evaluator. Establish which names were covered, including when a walk encounters errors, exits unsuccessfully late, or produces an aggregate report only after traversal. The report journal supplies the observed prefix and the terminal count. Coverage requires its own evidence.
:::

:::proof "iets-discovery-refinement" (uses := "report-table-refinement, accepted-report-preservation")
Relate stream events to the offers and terminal event of the invocation's table. Use the positive checker for reported membership. Complete coverage also needs an interpretation of the evaluator's traversal and effective context.
:::

:::definition "derivation-json-observations" (parent := "evaluator-backend") (lean := "Hydra.Evaluator.DerivationJson.decode, Hydra.Evaluator.DerivationJson.parse, Hydra.Evaluator.DerivationJson.Document.find?, Hydra.Evaluator.DerivationJson.Output.path?")
The Lean decoder reads version 4 of the derivation document. It retains store basenames, named output forms, source dependencies, and the requested outputs in each nested input-derivation tree. A literal output path is available only when the document supplies it.
:::

:::theorem "iets-derivation-correspondence" (parent := "evaluator-backend") (uses := "iets-positive-discovery-refinement, derivation-json-observations") (lean := "Hydra.Controller.PositiveDiscovery.Citation.queryDerivation, Hydra.Agent.observeDerivation, Hydra.Evaluator.DerivationEvidence.Observation, Hydra.Evaluator.DerivationEvidence.Observation.literal_path_eq")
From the accepted job select one reported output. The agent queries the configured Nix client for the exact reported derivation and checks its version 4 document in the declared store namespace. A checked observation retains the exact graph entry and declared output. Known literal paths agree. An unresolved output retains its declaration and the graph retains every input requirement. The caller must bind the configured client to the producer's origin or to a store holding the same derivation object.
[iets command reference](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md) [Derivation JSON](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/api/drvshow.rs)
:::

## Source placement

The Iets process reads its root expression on the evaluator host. A configured worker can {bpref "evaluator-input-staging"}[stage an exact input artifact] before spawning the producer. The {ref "verification"}[Nixpkgs release VM fixture] fetches two fixed-output source snapshots by Git revision and hash and stages their store paths in the evaluator guest. The harness invokes `eval-jobs` in that guest on the staged `pkgs/top-level/release.nix`. It supplies the source path and revision metadata to the jobset, selects two package jobs for the guest's system and the tarball job, and binds each capture to its own source and selection.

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
The Iets adapter retains original JSON lines and interprets them with the existing report parser. A collected process exit supplies a success or a command failure. An uncertain write, an invalid stream, or process I/O failure leaves the attempt unsealed for inspection. The reader preserves the original source, positions, and terminal count while decoding the page. For a managed terminal, it checks the embedded attempt and full source against the page before returning the logical outcome. Unmanaged markers use the retained page binding.
:::

## Starting a producer and recovering its binding

:::definition "grpc-evaluator-deadlines" (parent := "journal-evaluator-implementation") (lean := "Hydra.Evaluator.Grpc.Endpoint, Hydra.Evaluator.Grpc.Endpoint.callBefore")
One monotonic deadline bounds dialing, the HTTP/2 preface, and waiting for a unary response. The client closes the call's socket when it finishes or the deadline expires. Each physical call opens its own socket, so a later retry cannot consume a reply on the retired connection. A timeout supplies no observation of the remote effect.
:::

:::definition "grpc-evaluation-start" (parent := "journal-evaluator-implementation") (uses := "evaluator-journal-capture, evaluation-start-session, grpc-evaluator-deadlines") (lean := "Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.Grpc.Start.register, Hydra.Evaluator.Grpc.Start.startOn, Hydra.Evaluator.Grpc.Start.startBoundOn")
The native unary `Start` service accepts a configured profile key and an invocation and attempt identity. The worker configures the executable, source, and evaluation arguments. The bound call also carries an expected binding. A mismatch with the configured binding refuses the call before the journal begin. The client checks the echoed profile and attempt and requires explicit successful gRPC trailers.

The worker returns admission after observing the first committed begin, which permits capture to proceed. An exact repeat observes the existing binding. Admission and replay describe the journal. Subsequent report reads supply evidence of reports and termination. See {bpref "evaluation-start-transport-refinement"}[start correspondence].
:::

:::theorem "legacy-start-trace" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-start, evaluation-start-exchange, start-operation-correlation") (lean := "Hydra.Evaluator.Profiles.Service.attributed, Hydra.Evaluator.Grpc.Start.Legacy.Submission.Codec, Hydra.Evaluator.Grpc.Start.Legacy.Delivered, Hydra.Evaluator.Grpc.Start.Legacy.attributed, Hydra.Evaluator.Grpc.Start.Legacy.Invocation.Faithful, Hydra.Evaluator.Grpc.Start.Legacy.faithful_of_managed, Hydra.Evaluator.Grpc.Start.Legacy.accepted, Hydra.Evaluator.Grpc.Start.Legacy.refused, Hydra.Evaluator.Grpc.Start.Legacy.retry")
For an attributed Start on the original unary route, assume the protobuf request and replies round trip and the checked response came from the registered handler for this exact submission. An admission identifies the service call with the original attempt, profile, binding and registration token. Local and managed starts both check the configured profile bytes. If the provider's decision follows the journal begin rule, the projected caller and evaluator can exchange the request and this admission. For managed starts the rule need only hold for the selected callback and input.

A matched unknown-profile status identifies an absent profile and an unchanged service world. Its refusal admits a projected exchange without changing the journal. A transport error witnesses an attempted call and leaves its effect uncertain. Suppose the first handler succeeded despite that error and the journal retained its decision. Given the begin rule on both calls, a matched successful retry must report replay. The resulting asynchronous trace assigns local call numbers zero and one.
:::

The legacy reply omits the binding. A matching token, attempt and profile alone cannot pair a response with a particular invocation. A profile mismatch and a conflicting journal entry can both yield the same failed-precondition status. A service failure can precede or follow a committed begin. Delivery, attribution of the hidden callback, physical call order and identity, authority and journal continuity remain explicit obligations.

:::theorem "managed-start-recovery" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-start, evaluation-start-exchange, evaluation-recovery-projection, prelaunch-winner") (lean := "Hydra.Evaluator.Profiles.Service.managedAt_iff, Hydra.Evaluator.Profiles.Service.managed_admission, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.begin_sent, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Invocation.Handled.decision, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Invocation.Handled.observed, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Invocation.Handled.existing, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.accepted, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.recovered")
Suppose a named controller decodes the charged descriptor and its named-capacity Begin on a protected route returns admission or a Start error. The controller first read a winning grant receipt, checked the exact dispatch and invoked the adapter indexed by the descriptor's journal authority. These observations need not be simultaneous. An error alone gives no evidence that the evaluator received the call.

On a successful managed Start the service checked the profile binding and passed the attempt, profile, executable and operation token to its callback. Match the controller's positive reply to that service invocation and assume the callback follows the journal's begin rule. The projected caller and evaluator then admit the exchange.

Suppose a Start error hides a successful managed begin and the journal preserves its winner. Retry the same replacement proposal. If both receipt lookups identify the designated successor assignment and the retry matches another successful managed invocation, the reply must report replay. The recovery session numbers the two submissions locally. Delivery, physical call identity and order, route ownership and journal continuity remain external obligations.
:::

Two copies of a journal made before first use can admit the same attempt independently under one authority name. A replay can also observe a prelaunch seal. Admission and replay alone do not establish that a producer is running.

:::definition "durable-evaluation-operation-attribution" (parent := "journal-evaluator-implementation") (uses := "evaluation-start-session, remote-evaluation-page-session") (lean := "Hydra.Evaluator.Profiles.journalBinding, Hydra.Evaluator.Grpc.Start.startAttributedOn, Hydra.Web.Jobsets.ProducerBinding.reportSource")
The durable gateway retains an operation token with the configured profile binding. Start separately checks the configured profile and echoes the token on admission or exact replay. The journal binding includes both values, and the gateway requires this binding when accepting pages. The gateway draws 32 random bytes per fresh registration from the operating system. Protection against aliasing assumes that independently allocated tokens differ. For progress, operations sharing a journal also need a shared allocation of attempt numbers or disjoint attempt namespaces. A retained durable gateway receipt without a token provides no attributed evaluator observation.
:::

:::definition "durable-jobset-evaluator-adapter" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-operation-attribution, iets-report-materialization") (lean := "Hydra.Web.Jobsets.DurableEvaluator, Hydra.Web.Jobsets.DurableEvaluator.Resolver.open, Hydra.Web.Jobsets.DurableEvaluator.session, Hydra.Web.Jobsets.IetsDurableEvaluator.resolver, Hydra.Web.Jobsets.DurableEvaluator.Resolver.combine, Hydra.Web.Jobsets.IetsDurableEvaluator.bindingDescriptor, Hydra.Web.Jobsets.IetsDurableEvaluator.binding, Hydra.Evaluator.Profiles.nixEvalJobsDescriptor, Hydra.Evaluator.Profiles.Profile.nixEvalJobs, Hydra.Evaluator.Profiles.Profile.launchBinding, Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.NixEvalJobs.backend")
An ordinary durable jobset uses one current evaluator route for new triggers. The gateway can retain other authorities for older runs. Exactly one provider must recognize the committed receipt. Opening its session checks the entire receipt and attributed report source. Launch, status observation and report accounting use that session. Recovery reconstructs the original profile and arguments and compares the profile bytes before using the route.

Iets and `nix-eval-jobs` share a typed report format for jobs and diagnostics. Each supports direct or {bpref "managed-local-evaluator-join"}[managed execution]. A profile selects `nix-eval-jobs` by absolute executable path and may also specify the managed boundary. It cannot combine that provider with Iets context or inventory settings. The worker and gateway derive the binding from the profile key, selected executable, source, arguments and descriptor, including any expected input artifact. The gateway checks the configured single-evaluator binding at startup.

Resuming an unstarted attempt requires its original worker profile and a route to its authority. A shared admission pool fixes its authority roster. The deployment must preserve the meaning of executable paths, inputs and journal routes. A byte comparison alone cannot establish executable identity or agreement between evaluators.
:::

## Staging the evaluator’s inputs

:::definition "evaluator-input-staging" (parent := "journal-evaluator-implementation") (uses := "durable-jobset-evaluator-adapter, nix-publication-capture") (lean := "Hydra.Evaluator.InputStaging.Artifact, Hydra.Evaluator.InputStaging.Artifact.validate, Hydra.Evaluator.InputStaging.Route, Hydra.Evaluator.InputStaging.Route.stage, Hydra.Evaluator.Profiles.Profile.inputArtifact?, Hydra.Evaluator.Profiles.Profile.prepareInput, Hydra.Evaluator.Profiles.openService, Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.Detached.execute, Hydra.Store.VerifiedTransfer.copyArtifact, Hydra.Store.VerifiedTransfer.ArtifactReceipt")
The source must name one exact `/nix/store` root. The gateway's `inputArtifact` and the worker profile's matching descriptor bind the expected SHA-256 NAR hash and positive byte size alongside that path. The worker selects one cache route and its Nix tools for this profile through `inputStaging`. These transport choices stay outside the journal binding. This option covers direct and managed single-producer profiles for Iets and `nix-eval-jobs`.

Staging requires a Start with the expected binding and operation token. Only a fresh journal begin authorizes the transfer. Before spawning the producer, the adapter checks the root and its reference closure at the cache, asks Nix to copy it to the evaluator daemon and verifies the receiving closure against the source metadata. Even with a warm destination the adapter checks the configured source. A failed transfer can leave files behind. A recorded preparation rejection has zero reports. Replaying that attempt does not retry the transfer. A new transfer needs a new attempt.

Upgrade all evaluator endpoints and helpers first. Older Iets adapters can ignore the artifact field. The operator must trust the cache's account of dependencies, use the receiving daemon for evaluation, keep the staged paths readable through evaluation and supply any additional inputs. This step does not resolve a revision or establish coverage of the evaluator's observations.
:::

:::theorem "attributed-evaluation-binding-injective" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.Profiles.journalBinding_attributed_eq")
For valid operation tokens, equality of attributed journal bindings implies separately equal tokens and equal profile bytes. Sharing an attempt number and profile therefore gives different journal bindings when the tokens differ.
:::

:::theorem "evaluation-start-transport-refinement" (parent := "journal-evaluator-implementation") (uses := "legacy-start-trace, managed-start-recovery, evaluation-start-page-binding, evaluation-start-refusal, start-operation-correlation, attributed-evaluation-binding-injective") (tags := "open-obligation")
*Open obligation.* Discharge the delivery, codec and journal premises of the {bpref "legacy-start-trace"}[original unary route] and {bpref "managed-start-recovery"}[managed recovery]. Establish the immutable profile binding, authorization over the attempt and correlation of a returned reply. Determine which status observations identify a definitive refusal at that authority. A timeout or an uncorroborated failure status may leave the effect uncertain. Relate attributed admissions and accepted report pages to the same journal binding across endpoints and failures.
:::

## Reading pages and reconstructing large reports

:::definition "grpc-evaluation-journal-page" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, grpc-evaluator-deadlines") (lean := "Hydra.Evaluator.Grpc.register, Hydra.Evaluator.Grpc.readPage, Hydra.Evaluator.Grpc.reader, Hydra.Transport.Grpc.unaryBody")
The native Lean gRPC adapter carries a bounded page through one unary protobuf call. Its client checks the echoed attempt and offset, report ordinals, terminal bound, and explicit successful trailers. For both ordinary and authority-qualified page and chunk reads, success requires HTTP 200, one protobuf gRPC content type, exactly one message and one successful gRPC status trailer. Each connection allows the reply limit plus 64 KiB for framing, compression overhead and control traffic. Qualified reads include a separate allowance for the authority envelope. For at most 256 requested rows, the server accounts for exact nested protobuf sizes and returns the longest prefix fitting a 4 MiB reply. It preserves the original source and terminal marker. The client can retry resource exhaustion at the same cursor with a smaller limit under the original deadline. If one report still cannot fit, the client can attempt bounded range reads. Peers are trusted to supply observations from the named journal.
:::

:::definition "grpc-evaluation-report-chunks" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-journal-page, sqlite-evaluation-journal") (lean := "Hydra.Evaluator.Grpc.registerChunks, Hydra.Evaluator.Grpc.readRetainedReport, Hydra.Evaluator.SQLiteJournal.reportChunks")
The evaluator's SQLite reader supplies byte ranges of one retained report. It slices the stored BLOB before encoding the reply and reads its binding and terminal observation in the same statement. The service limits a range to 1 MiB, the reconstructed report to 16 MiB, and the combined source and outcome bytes to 2 MiB. The caller checks the exact attempt, report ordinal, expected byte offset, declared total length, and source each time. A terminal marker present on the first range must recur with the same count and outcome. If the first range was unsealed, a marker that appears later leaves the returned page at that original unsealed observation.

Only complete reconstruction yields a page for the original ordinal. The range requests share the page read's deadline and do not advance its report cursor or invoke the producer. A subsequent semantic retry can ask for the same ordinal again. The guarantee assumes each range comes from the original immutable report under the named journal authority.
:::

:::theorem "retained-report-chunk-reconstruction" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.Journal.append_report_chunk_preserves_prefix, Hydra.Evaluator.Journal.retained_report_of_complete_prefix")
Appending the next exact byte range of the same retained report preserves the reconstructed prefix. At the complete byte length the prefix equals the retained report. Agreement on lengths and offsets alone supplies no evidence that ranges came from the same report.
:::

:::theorem "retained-report-chunk-reader" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-report-chunks, retained-report-chunk-reconstruction, remote-evaluation-page-session") (lean := "Hydra.Evaluator.Grpc.ReportRanges.Session.start, Hydra.Evaluator.Grpc.ReportRanges.Session.accept, Hydra.Evaluator.Grpc.ReportRanges.Session.finish, Hydra.Evaluator.Grpc.ReportRanges.Trace, Hydra.Evaluator.Grpc.ReportRanges.Supplies, Hydra.Evaluator.Grpc.ReportRanges.Session.checked, Hydra.Evaluator.Grpc.ReportRanges.Trace.position, Hydra.Evaluator.Grpc.ReportRanges.Trace.prefix, Hydra.Evaluator.Grpc.ReportRanges.Trace.first_snapshot, Hydra.Evaluator.Grpc.ReportRanges.Trace.exact_page, Hydra.Evaluator.Grpc.ReportRanges.Trace.accepts, Hydra.Evaluator.Grpc.ReportRanges.splice_counterexample")
Start at byte zero and apply the reader's acceptance check to each decoded range. Each accepted range matches the requested authority option, attempt, ordinal and next byte offset. The completed page keeps the source and terminal observation of the first range, even if the journal seals during the pull. Suppose matching replies supply the source, size and corresponding slices of one retained report. Every accepted prefix then agrees with that report. Finishing successfully yields exactly that report at the requested ordinal. Any returned terminal count exceeds the ordinal.

A reader with a prior terminal marker must still be below its count and any returned marker must agree with it. Under these conditions the page satisfies the one-report request and advancing the cursor adds one.
:::

Two reports with bytes `[0, 0]` and `[1, 1]` can share all checked metadata. Switching histories after one byte yields `[0, 1]`, which belongs to neither.

:::theorem "retained-report-chunk-calls" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-reader, ordered-range-session") (lean := "Hydra.Evaluator.Grpc.ReportRanges.Projected, Hydra.Evaluator.Grpc.ReportRanges.Trace.ranges, Hydra.Evaluator.Grpc.ReportRanges.Trace.projected, Hydra.Evaluator.Grpc.ReportRanges.pull_session, Hydra.Evaluator.Grpc.ReportRanges.projected_splice, Hydra.Evaluator.Grpc.ReportRanges.pull, Hydra.Evaluator.Grpc.ReportRanges.Returns, Hydra.Evaluator.Grpc.ReportRanges.Calls, Hydra.Evaluator.Grpc.ReportRanges.Calls.trace, Hydra.Evaluator.Grpc.ReportRanges.pull_trace")
Whenever the bounded pull succeeds, its calls to the supplied reader form a sequence of accepted ranges within the call limit. Each call uses the preceding call's output IO state and requests the next byte offset. The {bpref "ordered-range-session"}[caller] accepts each exchange in that order. Concatenating their bytes gives the page payload. The first reply supplies the source and terminal observation.

This projection also accepts the mixed report above. It cannot by itself establish a common history or the loop's stopping rule. The reader supplies decoded ranges, so the wire encoding and peer identity remain adapter obligations.
:::

## When do separate reads describe one history?

:::theorem "retained-report-conversation" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-calls, projected-range-session") (lean := "Hydra.Evaluator.Grpc.ReportRanges.Trace.complete, Hydra.Evaluator.Grpc.ReportRanges.History.Answered, Hydra.Evaluator.Grpc.ReportRanges.History.conversation, Hydra.Evaluator.Grpc.ReportRanges.History.pull_conversation, Hydra.Evaluator.Grpc.ReportRanges.premature")
Finishing the reader requires at least one reply. Every reply declares the same total, equal to the length of the assembled payload. Suppose each decoded success matches a handler return at the requested offset and limits. A successful bounded pull then supplies a complete range conversation and the projected endpoints admit that exchange. The matching handler calls can have independent IO states. Their order on the server and the provenance of their bytes remain open.

For example, the first byte of a two-byte report can pass the checks for one range. The projected endpoints can finish that exchange and a page containing just that byte can pass the one-report page check. The reader still refuses to finish.
:::

:::theorem "retained-report-protected-history" (parent := "journal-evaluator-implementation") (uses := "protected-authority-promotion-history, retained-report-chunk-reader") (lean := "Hydra.Evaluator.Grpc.ReportRanges.History.readChunk, Hydra.Evaluator.Grpc.ReportRanges.History.Served, Hydra.Evaluator.Grpc.ReportRanges.History.served_supplies, Hydra.Evaluator.Grpc.ReportRanges.History.protected_page, Hydra.Evaluator.Grpc.ReportRanges.History.unjustified_seal")
Model one attempt as its source followed by report bytes in ordinal order. Suppose the protected prefix already includes the requested report. Suppose each accepted range agrees with a slice of some applied snapshot reachable from that state. Those snapshots may belong to different serving epochs. Every completed pull then returns the original source and report.
:::

The projection omits terminal metadata. With two protected reports, a pull at ordinal zero can still announce any positive count and any outcome. A count of one would hide the second report.

:::theorem "retained-report-seal" (parent := "journal-evaluator-implementation") (uses := "retained-report-protected-history") (lean := "Hydra.Evaluator.Grpc.ReportRanges.Trace.returned_seal, Hydra.Evaluator.Grpc.ReportRanges.History.SealedRange, Hydra.Evaluator.Grpc.ReportRanges.History.sealed_page")
If a completed page carries a terminal marker, every accepted range carried that same count and outcome. Under the protected history assumptions, suppose one range at any offset agrees with a reachable applied snapshot carrying the supplied seal. Its count is the length of that snapshot's complete report list.

The list extends the protected report prefix and the page contains the requested report. Any returned marker agrees with the supplied seal. A pull that started open still returns an unmarked page. In either case a reader already holding that seal can accept the page at the requested ordinal.
:::

:::theorem "protected-journal-pull" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-calls, retained-report-seal") (lean := "Hydra.Evaluator.Grpc.ReportRanges.History.Snapshot, Hydra.Evaluator.Grpc.ReportRanges.History.Snapshot.terminal, Hydra.Evaluator.Grpc.ReportRanges.History.Applied, Hydra.Evaluator.Grpc.ReportRanges.History.Delivered, Hydra.Evaluator.Grpc.ReportRanges.History.Reads, Hydra.Evaluator.Grpc.ReportRanges.History.observed_ranges, Hydra.Evaluator.Grpc.ReportRanges.History.observed_seal, Hydra.Evaluator.Grpc.ReportRanges.History.protected_pull, Hydra.Evaluator.Grpc.ReportRanges.History.protected_session")
Protect the source and reports through the requested ordinal. Suppose the chunk in each decoded success matches the result of some journal handler call at the requested position and limits. Each successful handler call must in turn agree with a permitted applied snapshot of that attempt, using the same snapshot for its metadata and bytes.

The reader checks the authority echo separately. A successful pull then returns the expected echo and exactly the protected report. One such snapshot at byte zero accounts for the whole returned page, including the presence or absence of a seal. If sealed, its count covers every report in that snapshot. Later ranges may have different witnesses. When the page is sealed, every accepted range has a witness with that count and outcome.

For a cursor at this ordinal with the protected source and no prior terminal marker, these same calls yield a page acceptable at limit one. The cursor advances one ordinal and the projected consumer and journal admit a complete exchange of that page.
:::

The deployment must justify which snapshots and outcomes are authentic. Matching bytes alone cannot identify the serving process or establish that a particular response reached the caller.

:::theorem "sqlite-journal-range-reads" (parent := "journal-evaluator-implementation") (uses := "protected-journal-pull, sqlite-evaluation-journal") (lean := "Hydra.Evaluator.SQLiteJournal.Selected, Hydra.Evaluator.SQLiteJournal.Blob, Hydra.Evaluator.SQLiteJournal.TerminalFields, Hydra.Evaluator.SQLiteJournal.RangeRows, Hydra.Evaluator.SQLiteJournal.local_reads, Hydra.Evaluator.SQLiteJournal.protected_reads")
For SQLite, assume each data row returned by the range query describes one permitted applied snapshot. Decoding its fields must recover the source, report length, exact byte slice and either an open status or a seal for the complete row count. Under this assumption both the local reader and the handler obtained by opening the protected journal satisfy the successful handler premise. The protected case uses the authority of that open.
:::

These checks still rely on SQLite's transaction, join and BLOB operations. A join on ordinal alone could return the right position from a different attempt.

:::theorem "grpc-evaluation-large-record-transport" (parent := "journal-evaluator-implementation") (uses := "sqlite-journal-range-reads") (tags := "open-obligation")
*Open obligation.* Establish readability for every record the deployment accepts under its advertised transport bounds. The SQLite fallback covers one report within its reconstruction budget and with bounded metadata. Larger source bindings and terminal outcomes still need their own range reads or admission limits. The ordinary page adapter still observes its report rows before applying the wire budget. Bounding that backing read and retaining progress across interrupted reconstructions remain open.
:::

:::definition "remote-evaluation-cursor" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, remote-evaluation-page-cursor") (lean := "Hydra.Evaluator.Remote.Cursor.acceptPage, Hydra.Evaluator.Remote.Progress, Hydra.Evaluator.Remote.Progress.delivery, Hydra.Evaluator.Remote.poll, Hydra.Evaluator.Remote.backend")
A poll checks the original source and attempt and delivers fresh reports from the validated page. The reader constructs each advance with its cursor and fresh reports together. The public Lean API exposes those observations through projections. The consumer keeps the terminal count while draining later pages. The convenience backend replays from ordinal zero and can stop on a local idle budget or cancellation. A coordinator using one-step polls has to recover both the position and the observations or obligations it recorded through that position.
:::

:::theorem "runtime-page-delivery" (parent := "journal-evaluator-implementation") (uses := "bounded-page-delivery-refinement, remote-evaluation-cursor") (lean := "Hydra.Evaluator.Remote.Poll.fresh, Hydra.Evaluator.Remote.Poll.observed, Hydra.Evaluator.Remote.Poll.response, Hydra.Evaluator.Remote.Poll.retained, Hydra.Evaluator.Remote.Poll.afterPage, Hydra.Evaluator.Remote.Poll.projection, Hydra.Evaluator.Remote.Poll.terminal, Hydra.Evaluator.Remote.Poll.cached, Hydra.Evaluator.Remote.Poll.failed, Hydra.Evaluator.Remote.Poll.retry, Hydra.Evaluator.Remote.Poll.interrupted")
When an open poll succeeds, the actual reader returned a page at the requested cursor. That page satisfies the session checks. The typed reply keeps the reader's page intact. The progress value carries exactly the ordered rows of this page. The cursor retains the first marker, even if a later page omits it. The bounded pull and page project to exactly the progress value's delivery list. A poll that reaches the terminal count ends that list with the retained count and outcome, without certifying coverage. A positive-limit poll of a drained cursor can replay that observation locally.

A propagated I/O exception comes from the reader and can include a decoding error. A successful retry at the same cursor fits the page session. Suppose the first row of the initial poll denotes a job and the next poll at the returned cursor raises an I/O exception. The model inbox has received no end marker from the first poll. That job remains visible under every later delivery.
:::

Two readers can agree on the attempt, source and ordinal yet supply different bytes for the next row. The checks do not compare unread rows with an independent history. The caller supplies the input provenance and report interpretation. Linking them to a real producer, establishing journal continuity, and relating the model inbox to application callbacks and dispatch remain open.

# Durable shard discovery

:::group "shard-discovery-implementation"
Durable shard discovery
:::

:::definition "iets-shard-placement" (parent := "shard-discovery-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Evaluator.ShardPlanner.Geometry, Hydra.Evaluator.ShardPlanner.Geometry.owner_append, Hydra.Evaluator.ShardPlanner.Inventory.plan_valid, Hydra.Evaluator.ShardPlanner.Inventory.validate_offer")
The Iets adapter enumerates bounded hash buckets and retains the exact geometry for each offer. A path keeps its owner when its prefix has reached partition depth. Placement reuses the common finite snapshot planner with compatible evaluator offers. The validator checks its original offers and charge vectors. The result advises assignment. Issued grants and coverage are separate observations.
:::

:::definition "remote-evaluation-chunks" (parent := "shard-discovery-implementation") (uses := "iets-shard-placement, evaluation-shard-session") (lean := "Hydra.Controller.ParallelEvaluation.profileFor, Hydra.Controller.ParallelEvaluation.attributionFor, Hydra.Controller.ParallelEvaluation.run, Hydra.Controller.ParallelEvaluation.runAssigned, Hydra.Controller.ParallelEvaluation.Result.allSuccessfulSeals")
The bounded driver takes authorized Iets chunks for a common input and context. Each worker profile binds the snapshot, context, geometry, authority, and origin store. A legacy profile also includes the invocation. An attributed Start can reuse its static profile across operations, with each journal carrying the distinct durable operation token. A callback can consume one worker's attributed reports while independent readers poll. Journal closure accounts for the end of each observed report sequence. Coverage requires its own evidence and a deployment binding to the effective evaluator context.
:::

:::definition "iets-controlled-v2-launch" (parent := "shard-discovery-implementation") (uses := "iets-journal-route-binding, iets-evaluation-backend") (lean := "Hydra.Evaluator.IetsContext.Contract.context, Hydra.Evaluator.IetsContext.fromDescriptor, Hydra.Evaluator.IetsContext.Launch.matches_exact, Hydra.Evaluator.IetsContext.Launch.prepare")
The opt-in binds the expected source and evaluator NAR hashes and the pinned `nix-store` executable in a v2 profile. Configure the controller with `Contract.snapshot`, `Contract.context`, and `rawArgs`. Configure each `hydra-evaluator-worker` with an existing directory at the absolute `controlledScratch` path and the matching profile. Start requires the retained operation and exact profile bytes. A malformed context in the reserved namespace refuses the profile. Before spawning a fresh attempt, the worker verifies both NARs with its local daemon and requires a source with no external store references. It reads a regular UTF-8 source file of at most 64 KiB without NUL bytes and passes the verified text as the evaluator expression.

The worker starts Iets with a fixed directory, a clean process environment, restricted pure evaluation, offline mode, and IFD disabled. The supported subset is self-contained expressions. Relative imports, external fetches, flake resolution, arbitrary evaluator arguments, and aggregate membership require a different launch contract. The deployment supplies trusted pinned Nix and Iets packages, stable store contents, and authorized access to the journal and origin store. This check supplies no evidence about unreported names.
:::

:::theorem "iets-controlled-prelaunch-observation" (parent := "shard-discovery-implementation") (uses := "iets-controlled-v2-launch, absence-requires-coverage") (lean := "Hydra.Evaluator.IetsJournal.observeTerminal_process_error, Hydra.Evaluator.IetsJournal.TerminalOutcome.validReportCount, Hydra.Evaluator.IetsJournal.prelaunch_lookup_unknown")
If controlled input preparation fails before Iets is spawned, the attempt records a preparation refusal with zero reports. Its terminal observation leaves every reported-name query unknown. A spawn or process I/O error leaves the journal open. The direct-evaluator pool can settle the failed attempt and release its original hold through the usual exact grant and release policy.
:::

:::theorem "iets-journal-route-binding" (parent := "shard-discovery-implementation") (uses := "remote-evaluation-chunks, durable-evaluation-operation-attribution") (lean := "Hydra.Controller.ParallelEvaluation.Input.profileBindingFrom_sound")
When reconnecting recovers a worker profile, attributing that profile to the configured operation gives exactly the retained journal binding.
:::

## Which child reports can the parent accept?

:::definition "sqlite-shard-frontier" (parent := "shard-discovery-implementation") (uses := "scoped-shard-frontier, shard-settlement-receipt") (lean := "Hydra.Controller.ShardAuthority.SQLite.openRegistry, Hydra.Controller.ShardAuthority.SQLite.Registry.ensurePartition, Hydra.Controller.ShardAuthority.SQLite.initialPartition_exact, Hydra.Controller.ShardAuthority.SQLite.initialPartition_perm, Hydra.Controller.ShardAuthority.SQLite.Registry.submit, Hydra.Controller.ShardAuthority.SQLite.Registry.snapshot")
The SQLite registry for one immutable parent compares the exact operation and current child epoch. In one transaction it can retire the predecessor, install all declared successors, and retain a receipt. It calls the supplied scope and settlement checker before comparing the current assignment at the write.

Dynamic initialization installs the root obligation. Static initialization commits the immutable parent, partition descriptor, and peer obligations together. The deployment establishes that the peers partition the whole request. Lean proves that normalization retains exactly the supplied nonempty inventory with distinct keys and produces the same descriptor for every ordering. Exact retries recover the initial binding after a peer retires and a new controller opens the ledger.

The shared SQLite client sends batches of at least 64 KiB through standard input, with the same connection settings and exit checks as short batches. The Linux fixture accepts and replays a positive and a partial-failure seal with exact bindings larger than the process argument limit.
:::

:::definition "sqlite-shard-positive-receipts" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-frontier, canonical-shard-report-citation") (lean := "Hydra.Controller.ShardAuthority.SQLite.Report, Hydra.Controller.ShardAuthority.SQLite.Registry.acceptReport, Hydra.Controller.ShardAuthority.SQLite.Registry.reports")
A fresh positive requires the exact current scope, assignment, and a validated producer ordinal. The write retains both the physical report receipt and the first citation for the segmented job name. An exact historical retry recovers that citation after an assignment change. A compatible replacement keeps the first citation and a conflicting fact is refused.
:::

:::definition "shard-report-realization-materialization" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-positive-receipts, remote-evaluation-chunks, realization-registration-replay") (lean := "Hydra.Controller.ShardAuthority.Materialize.workerIdentity, Hydra.Controller.ShardAuthority.Materialize.checkReport, Hydra.Controller.ShardAuthority.Materialize.accept, Hydra.Controller.ShardAuthority.Materialize.intentFor, Hydra.Controller.ShardAuthority.Materialize.reconcile")
The Iets event adapter checks the persisted parent input and exact assigned journal at the cited ordinal. It compares the normalized positive fact and separately returns diagnostics to the caller. The retained citation gives the original journal, ordinal, and origin store even when a replacement produces the same positive fact.

Selected realizations can register as soon as the positive commits. Each registration uses the parent attempt, segmented job name, and whole selected request, with the first citation as immutable evidence. If a registration reply is lost or the consumer stops before registration, a later sweep reuses the retained citation and the same selection policy. Scope, epoch, and the durable binding to the producer are supplied by the provisioning authority.
:::

:::theorem "shard-report-receipt-session" (parent := "shard-discovery-implementation") (uses := "shard-settlement-receipt, canonical-shard-report-citation") (lean := "Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.cite, Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.observe, Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.exchange_trace, Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.project_trace")
The interpretation maps a SQLite report to its logical parent, scope, assignment, ordinal, job name, and fact. A new or replayed SQLite receipt gives the returned canonical citation, which the controller uses to register selected work. The checked interpretation reuses the two-role choreography and projects a finite caller trace after hiding authority effects and replacements.
:::

:::theorem "shard-report-replacement-cut" (parent := "shard-discovery-implementation") (uses := "shard-report-receipt-session") (lean := "Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.replacement_across_cut")
An authorized predecessor submits the first positive report for a name and sees a connection cut. The same call and cut are possible before and after commit. If a replacement takes effect before the retry, the uncommitted report is refused and the committed report recovers its original citation. Neither retry changes the resulting authority state. Using the earlier journal check as the commit guard would accept the uncommitted predecessor report. The model uses the parent's current assignment at the effect. The {bpref "durable-shard-runtime-refinement"}[durable adapter correspondence] remains open.
:::

:::definition "sqlite-shard-parent-seal" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-positive-receipts, remote-evaluation-chunks, absence-requires-coverage") (lean := "Hydra.Controller.ShardAuthority.JournalBinding.Identity, Hydra.Controller.ShardAuthority.Sealing.replay, Hydra.Controller.ShardAuthority.Sealing.Observation.certify, Hydra.Controller.ShardAuthority.Sealing.openDecisionStore")
A successful seal requires every obligation to be settled, a full replay for each assignment, and a supplied root coverage certificate. Replay takes the exact attempt and source from the identity retained with the assignment. The deployment resolves that identity to the configured journal authority. Each page compares its producer attempt and source binding, including a terminal page with zero reports. The policy interprets the producer outcome and diagnostics. The SQLite adapter compares replayed positives with the accepted physical receipts and holds the first terminal receipt. An unresolved frontier defers sealing. An abandoned obligation permits a partial-failure receipt with no absence claims. The coverage policy must also account for first positive citations retained from superseded producers.

A completed request can have a definite unmet eligibility requirement. Its terminal receipt retains a reason and the same exact replay citations required for coverage. A missing route, incomplete journal, or replay exceeding the configured bound supplies no such receipt.
:::

:::theorem "shard-parent-seal-observations" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-parent-seal, scoped-discovery-coverage") (lean := "Hydra.Controller.ShardAuthority.Sealing.Observation.certify_requires_settlement, Hydra.Controller.ShardAuthority.Sealing.Observation.certify_reconciles_positives, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_denotes, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_absent_iff, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_unsatisfied_unknown")
Each obligation in a checked coverage candidate has an exact settled assignment and a journal replay whose positive reports agree with the retained physical receipts at that assignment. The observation's executable lookup denotes the corresponding partial discovery. It reports absence exactly when there is no retained positive at the name and the successful seal's certificate covers the name. A terminal receipt for unmet eligibility keeps every unreported name unknown.
:::

## Restarting discovery within a replay budget

:::definition "iets-shard-headless-run" (parent := "shard-discovery-implementation") (uses := "iets-journal-route-binding, shard-report-realization-materialization, shard-parent-seal-observations") (lean := "Hydra.Controller.ShardAuthority.IetsRun.openSQLite, Hydra.Controller.ShardAuthority.IetsRun.Service.claim, Hydra.Controller.ShardAuthority.IetsRun.Service.stream, Hydra.Controller.ShardAuthority.IetsRun.Service.reconcile, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren, Hydra.Controller.ShardAuthority.IetsRun.Service.close")
Open a controller for an immutable parent and guarded shard frontier. A deployment can install its static partition and claim each chunk with the exact compiled producer identity. After reopening, the controller recovers the profile, operation, attempt, and artifact origin from retained assignments and resolves them through the configured journal connector. The streaming driver resumes the assigned part of the frontier. Each positive is checked at its committed ordinal and can register realizations before either the producing journal or the parent closes.

Closure replays each settled journal using the same binding and positive projection. After exact replay, a root policy can certify coverage or explain why the completed request did not satisfy its finite selection. The latter retains the checked producer citations and certifies no name absence. Streams bound reader concurrency, page sizes, and idle polling, and retain the materialized prefix. The deployment supplies endpoint deadlines, the effective evaluator context, and the durable selection and coverage policies.
:::

:::definition "iets-shard-replay-budget" (parent := "shard-discovery-implementation") (uses := "iets-shard-headless-run, sqlite-shard-parent-seal") (lean := "Hydra.Controller.ShardAuthority.Sealing.ReplayBudgetExceeded, Hydra.Controller.ShardAuthority.Sealing.replayWithin, Hydra.Controller.ShardAuthority.IetsRun.Service.close")
Closure scans settled child journals sequentially within a per-child row budget. Whole replay asks for at most one row beyond the remaining allowance to detect exhaustion when the terminal marker is unavailable. A checked page that exceeds this budget reports the affected shard, budget, and observed lower bound, while the parent remains open. The worker's exact attempt and the original report ledger remain assigned to the run.

The web gateway uses a runtime replay allowance independent of the retained trigger and evaluator profile. Ordinary finite requests with a positive allowance use durable checkpoints. Mixed replay retains the earlier whole-journal bound and holds its checked inventory frames until closure.
:::

:::definition "iets-durable-replay-checkpoint" (parent := "shard-discovery-implementation") (uses := "iets-shard-replay-budget, sqlite-shard-positive-receipts") (lean := "Hydra.Controller.ShardAuthority.ReplayCheckpoint.openSQLite, Hydra.Controller.ShardAuthority.ReplayCheckpoint.Store.verify, Hydra.Controller.ShardAuthority.Sealing.Observation.checkpointReplay, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.complete_append")
An ordinary Iets manifest checks terminal success and a conjunction of per-report conditions. That conjunction composes across consecutive report ranges. The checkpoint compares the exact parent, retired assignment and settlement, replay policy version, journal identity, and terminal count. Each bounded range compares its normalized positives with the immutable physical receipts and canonical facts in the same SQLite transaction that advances the next ordinal. Verified progress remains pending until every child reaches its terminal count and the parent policy can decide the request.

After reopening, an ordinal-zero probe observes any expired prefix and checks the retained marker and source before a resumed read. A missing route, changed binding, or compaction leaves the request uncertified. The ordinary gateway can finish a journal larger than its allowance through successive passes. It retains only the new page of producer events at a time. The existing parent closure still reads the positive ledger and frontier together. The general SQLite and journal correspondence remains open.
:::

:::definition "iets-report-ownership" (parent := "shard-discovery-implementation") (uses := "iets-shard-headless-run, iets-durable-replay-checkpoint") (lean := "Hydra.Controller.ParallelEvaluation.reportInScope, Hydra.Controller.ParallelEvaluation.runAssigned, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.allowsReport")
A nonfatal diagnostic for an unrelated branch can pass the manifest check. It still belongs to the shard that owns its path, even above the split depth. Live delivery checks the whole page before callbacks. Full replay and incremental replay independently check the same ownership rule before accepting a supplied settlement as evidence for a terminal decision. Only a diagnostic at the empty path can come from any shard. It blocks a finite request because the empty path is a prefix of every required name.

Finish ongoing checkpointed runs before upgrading. Version 2 of the ordinary manifest replay policy refuses progress recorded under version 1, which could skip this diagnostic ownership check. Unsealed parents with version 1 checkpoints cannot resume under version 2. Existing parent receipts retain their original meaning.
:::

## Which requests does the inventory cover?

:::definition "iets-finite-request-coverage" (parent := "shard-discovery-implementation") (uses := "iets-job-reports, shard-parent-seal-observations") (lean := "Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.named, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.create, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.complete, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.certify")
An operator can bind a finite manifest of required names before launching the shards, optionally fixing their normalized positive facts. Each required name needs a first retained citation and a matching physical positive from a settled assignment. Sealing checks that those physical positives appear in exact journal replays. A failed child, fatal diagnostic, or diagnostic at a prefix of a required name prevents this certificate. Check prefixes across the whole manifest because a shallower error may hide a name assigned to another shard.
:::

:::definition "numbered-iets-replacement" (parent := "shard-discovery-implementation") (uses := "iets-shard-headless-run, canonical-shard-report-citation") (lean := "Hydra.Controller.ShardAuthority.Replacement.attempt, Hydra.Controller.ShardAuthority.Replacement.claim")
A headless controller can replace a producer in a retained fixed Iets partition. It numbers journal attempts by chunk and comparison epoch, including the initial claim. Each operation submits that exact attempt to the existing SQLite comparison and receipt interface. Returning to an earlier worker creates a fresh journal key. All claim writers must follow the same numbering, and every reachable producer journal must reserve the invocation for this parent. Deployments sharing a journal authority therefore need disjoint invocation ranges or a shared allocator. Earlier accepted reports retain their first realization citation. Physical capacity and quiescence remain separate from the claim. The web deployment still uses configured producer placement.
:::

:::theorem "numbered-iets-attempt-injectivity" (parent := "shard-discovery-implementation") (uses := "numbered-iets-replacement") (lean := "Hydra.Controller.ShardAuthority.Replacement.attemptNumber_injective, Hydra.Controller.ShardAuthority.Replacement.attempt_injective, Hydra.Controller.ShardAuthority.Replacement.initial_attemptNumber, Hydra.Controller.ShardAuthority.Replacement.attempt_exists_iff, Hydra.Controller.ShardAuthority.Replacement.attempt_invocation")
Within one fixed partition, equal allocated attempt numbers identify the same chunk and compared epoch. The initial comparison uses the existing static numbering. A wire attempt retains the parent invocation and exists exactly when the calculated number fits its unsigned 64-bit field.
:::

:::theorem "iets-finite-request-observations" (parent := "shard-discovery-implementation") (uses := "iets-finite-request-coverage") (lean := "Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.certify_requires_positive, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.lookup_ne_absent, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.complete_refuses_requested_prefix")
Each covered name has a canonical positive, and agrees with its expected fact if the manifest fixed one. A seal backed by this certificate cannot answer absence. An ignored named diagnostic must be outside the ancestry of every requested name. Unlisted names remain unknown unless a positive citation was independently accepted.
:::

:::theorem "iets-finite-selection-unsatisfied" (parent := "shard-discovery-implementation") (uses := "iets-finite-request-observations, shard-parent-seal-observations") (lean := "Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.unsatisfied_refuses_certificate, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.unsatisfied_none_iff, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_unsatisfied_unknown")
For the bound manifest, exactly one of a positive certificate or an unmet required name follows from a fixed report inventory. The controller records a terminal selection failure only after every child has settled and exact journal replay agrees with the accepted physical ledger. An unavailable or misrouted journal, an incomplete read, and exhaustion of the replay bound leave the decision pending. The terminal receipt records the unmet request and replay citations. Lookup preserves accepted positives and leaves unreported names unknown.
:::

:::theorem "iets-worker-inventory-coverage" (parent := "shard-discovery-implementation") (uses := "iets-shard-placement, absence-requires-coverage") (lean := "Hydra.Evaluator.IetsInventory.decode, Hydra.Evaluator.IetsInventory.decodeCollector, Hydra.Evaluator.IetsInventory.Frame.excludes_elim, Hydra.Evaluator.IetsInventory.Frame.coverage_sound")
The public `eval-jobs` stream contains jobs and diagnostics. In the pinned probe, a missing path, a scalar attribute, and a derivation hidden by the recursion policy produced identical public streams and successful exits. The private worker channel emits a separate branch inventory containing child names. The checker binds an inventory to its exact producer and queried segmented path. At the split boundary the list includes only children assigned to that worker. For each covered descendant, the proof identifies a missing next segment from the branch's actual child names, conditional on the trusted worker having enumerated its slice. An omitted name outside that slice, a listed but uninspected child, and a diagnostic supply no structural exclusion.
:::

Run `python3 lean-tests/IetsInventoryProbe.py IETS .lake/iets-inventory` with the pinned executable. Check those observations with `lake env lean --run lean-tests/IetsInventory.lean .lake/iets-inventory`.

The optional `iets-with-branch-inventory` package patches that same pin. Its `--emit-branch-inventory` option compares the worker's segmented path with the collector's outstanding branch command before exporting the response as versioned JSONL. It uses the emitter shared by jobs and diagnostics. Lean checks the encoded partition geometry against the configured partition and attributes rows to the producer supplied by the trusted journal resolver. Set `--collector` on the probe to exercise that option. The mode requires worker-backed traversal and excludes aggregate rewriting.

## Checking mixed and overlapping inventories

:::definition "iets-mixed-inventory-journal" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, shard-parent-seal-observations") (lean := "Hydra.Evaluator.IetsInventoryJournal.capture, Hydra.Evaluator.IetsInventoryJournal.replay, Hydra.Evaluator.IetsInventoryJournal.Sealed.project, Hydra.Evaluator.IetsInventoryJournal.Projection.omission")
The mixed journal captures every row's original bytes under one sequence of ordinals. Replay checks the exact attempt and profile binding and requires a managed terminal's embedded attribution to agree before interpreting its outcome. It retains jobs and diagnostics alongside inventories and uses the terminal's exclusive count before projecting. Projection requires a successful exit and rejects duplicate or contradictory paths. A finite lookup follows retained branch inventories to a covered missing edge. An unobserved ancestor, an omitted child outside the inventory's slice, or a diagnostic ancestor leaves the query without an exclusion.
:::

:::definition "iets-live-inventory-capture" (parent := "shard-discovery-implementation") (uses := "iets-mixed-inventory-journal, iets-report-stream") (lean := "Hydra.Evaluator.Iets.runRaw, Hydra.Evaluator.IetsInventoryLive.prepare, Hydra.Evaluator.IetsInventoryLive.capture")
The headless launcher prepares the opt-in collector and binds its journal authority, attempt, executable, exact arguments, partition, and attested context before spawn. It rejects options that can override the selected traversal. The same serial process reader used for ordinary reports forwards mixed rows into the durable journal, including the original line terminators. Exact retry recovers the existing attempt. A conflicting binding, including a different journal authority, cannot reuse it. Exhausting the row budget leaves the committed prefix without a terminal marker.

The live adapter uses the direct owned-process launcher. Combining it with managed execution and exposing its structural exclusions through the web workflow require additional correspondence. The deployment supplies the trusted collector and attests the effective inputs and environment.
:::

:::definition "iets-mixed-profile-admission" (parent := "shard-discovery-implementation") (uses := "iets-live-inventory-capture, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.IetsInventoryProfile.ofDescriptor, Hydra.Evaluator.IetsInventoryProfile.Mode.executionReader, Hydra.Evaluator.Profiles.Service.start, Hydra.Controller.RemoteEvaluationWork.Descriptor.create, Hydra.Controller.RemoteEvaluationWork.settle")
An attributed worker profile can select the direct mixed collector through a versioned descriptor. The profile fixes the journal authority and partition. The retained grant carries the exact profile bytes and operation token, and the worker starts only after the matching journal begin. The grant's terminal probe uses this same encoding, so a leading inventory occupies ordinal zero even while an attempted Start reply is lost. It checks the original terminal attribution before consulting the separate quiescence policy. Ordinary reports keep their existing decoder. A direct mixed launch and a managed launch use distinct profile modes and terminal envelopes.
:::

:::theorem "iets-mixed-inventory-observations" (parent := "shard-discovery-implementation") (uses := "iets-mixed-inventory-journal") (lean := "Hydra.Evaluator.IetsInventoryJournal.Sealed.rows_count, Hydra.Evaluator.IetsInventoryJournal.Sealed.row_identity, Hydra.Evaluator.IetsInventoryJournal.Omission.sound")
The replay includes exactly the terminal count of physical rows, each with its original ordinal and the resolved producer attribution. An omission cites a checked retained inventory. Under that inventory's same-invocation interpretation, the queried descendant has a genuinely missing edge. The SQLite fixture checks retention, bounded replay, refusals, and partial slices using patched collector output. It also tests foreign attempt and source fields inside otherwise matching managed terminal pages. The default web workflow still uses finite positive requirements.
:::

After the collector probe, run `lake env lean --run lean-tests/IetsInventoryJournal.lean SQLITE .lake/iets-inventory.sqlite3 .lake/iets-inventory` with the pinned SQLite executable.

:::theorem "iets-overlapping-inventory-agreement" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, iets-mixed-inventory-journal, scoped-membership-agreement") (lean := "Hydra.Evaluator.IetsInventory.Frame.agrees_iff_eqOn, Hydra.Evaluator.IetsInventory.Frame.pairwise_agrees_iff_exists_represents, Hydra.Controller.ShardAuthority.Sealing.replayWith, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
Two inventories of the same segmented branch must agree on child membership wherever both enumerate it. The finite comparison decides equality on that common scope. For a family of frames grouped at the branch, the comparisons pass precisely when they admit one common child set on the covered slices. The controller obtains each frame from the same complete replay that checked the settled assignment's producer and source. Disjoint child scopes at the split can list different names. The web gateway still uses positive requirements and leaves unreported names unknown.

The mixed shard SQLite fixture checks agreeing root inventories, disjoint root slices, and contradictory complete journals. The contradiction leaves the parent uncertified even when an accepted positive satisfies the finite request.
:::

:::theorem "iets-inventory-positive-consistency" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, canonical-shard-report-citation") (lean := "Hydra.Evaluator.IetsInventory.Frame.compatibleWithJob_iff, Hydra.Evaluator.IetsInventory.Frame.compatibleWithJob_of_tree, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
In one coherent attribute tree, traversal stops at a job and every edge to a job exists. A branch observed at or below a positive job path conflicts with that leaf. An enumerated ancestor also conflicts if its covered slice omits an edge to the job. The controller checks the retained first citations, including positives from superseded attempts and names outside the finite selection. A conflict leaves the parent uncertified and preserves the original citations.

The SQLite fixture checks a positive leaf that another shard describes as a branch, and convergent replacement inventories that omit a retained positive. Both cases pass a comparison of inventory frames alone. Compatibility is necessary for a joint interpretation. The deployment still has to establish the effective inputs and a common tree for the observations.
:::

:::theorem "iets-inventory-ancestor-consistency" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, iets-mixed-inventory-observations") (lean := "Hydra.Evaluator.IetsInventory.Frame.excludes_elim, Hydra.Evaluator.IetsInventory.Frame.coverage_sound, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
An observed descendant branch requires each edge on its path in the common tree. An ancestor inventory contradicts that observation when its slice covers an omitted edge along the path. The controller checks the exact segmented prefixes of each observed branch across settled journals. A missing ancestor frame or a frame outside the edge's slice leaves the corresponding membership unresolved.

The patched collector emits each ancestor frame before scheduling its children. A faithfully captured complete journal in the static partition therefore retains the ancestors of its observed branches. The SQLite boundary also accepts structurally valid replay sequences with unobserved ancestors. Its fixture supplies such a descendant and a contradictory covered omission from another journal. The conflict keeps the parent uncertified for finite requests with or without retained positives. An unrelated early positive and its realization registration survive. The controls cover both an omitted edge outside the slice and an unobserved ancestor.
:::

:::theorem "iets-unrestricted-discovery-coverage" (parent := "shard-discovery-implementation") (uses := "iets-discovery-refinement, durable-shard-runtime-refinement, iets-mixed-inventory-observations, iets-live-inventory-capture, iets-overlapping-inventory-agreement, iets-inventory-positive-consistency, iets-inventory-ancestor-consistency") (tags := "open-obligation")
*Open obligation.* Establish which unreported names a partitioned Iets walk has covered for one effective input. The direct opt-in capture retains matched inventories from the same invocation. A deployment must authenticate worker configuration and justify how unresolved ancestors, skipped nodes, and aggregate membership affect each claim. The finite manifest policy certifies explicitly requested positive facts. Provisioning must still attest the source closure and resolved inputs and match the actual worker configuration. In a pinned pure run with fixed-hash inputs and IFD disabled, changing inherited `IETS_OFFLINE` turned a positive row into a named diagnostic without changing the successful process exit.
:::

:::theorem "durable-shard-runtime-refinement" (parent := "shard-discovery-implementation") (uses := "durable-shard-delegation, shard-report-realization-materialization, shard-parent-seal-observations") (tags := "open-obligation")
*Open obligation.* Relate concurrent SQLite acceptance, settlement, and seal histories to guarded discovery, including restart and replies lost at commit boundaries. The deployment must attach each retained journal identity to its configured authority and establish that all workers use the bound effective input and evaluation context. Configuration files, inherited environment, evaluator options, and resolved store data contribute to that premise. The Iets coverage policy must provide one coherent discovery across replacements, including a diagnostic at an ancestor of names assigned to another shard. Show that selection and replay preserve every request required by the parent policy. The SQLite and NixOS fixtures exercise parts of this correspondence with explicit inputs and policies.
:::

## Resuming shards through the gateway

:::definition "web-shard-orchestration" (parent := "shard-discovery-implementation") (uses := "iets-durable-replay-checkpoint, iets-finite-request-observations, realization-registration-replay") (lean := "Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Web.Jobsets.Sharded.evaluation")
A configured static partition uses the same durable web trigger and realization registry as a single evaluator. Registration retains its plan and operation token. Each child gets an exact journal attempt and the first accepted positive retains its own origin store for realization. A restart reconstructs the original plan, retries the same starts, and recovers registrations without waiting for all shards. An exact parent seal supports the terminal evaluation status. Finite coverage is limited to the required positive names and supplies no assertion of unrestricted absence.
:::

:::definition "web-shard-listener-reattachment" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, iets-journal-route-binding") (lean := "Hydra.Web.Jobsets.ShardConfig.Plan.resolve, Hydra.Web.Jobsets.ShardConfig.Plan.resolve_preserves_producer, Hydra.Web.Jobsets.Sharded.coordinate")
The scoped gateway configuration resolves a current listener by retained journal authority, profile, and artifact origin. The current reader parallelism controls processing of the retained partition. The original address still identifies the route that can submit a fresh Start for an existing run. At a different address, the gateway can attach only by observing the exact attempt and source already in that journal. Shared evaluator admission also checks the original grant. An empty or mismatched journal leaves the attempt pending.

Existing trigger encodings retain their original address and parallelism fields. Fresh triggers record the current admission route. Listener reattachment requires continuity of the original durable journal. Relocating an attempt that never reached the original journal, replacing its journal authority, and fencing obsolete launch routes require separate coordination.
:::

:::definition "web-mixed-shard-orchestration" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, iets-mixed-profile-admission, iets-mixed-inventory-observations, iets-overlapping-inventory-agreement, iets-inventory-positive-consistency, iets-inventory-ancestor-consistency") (lean := "Hydra.Web.Jobsets.ShardConfig.Plan, Hydra.Controller.ParallelEvaluation.readerFor, Hydra.Controller.ParallelEvaluation.Row.report?, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren, Hydra.Evaluator.IetsInventoryJournal.checkStructure")
A static web plan can retain an `inventoryRowLimit` and use evaluator profiles configured for mixed capture. Paging and settlement count every physical row. The streaming callback and positive reread use the producer's original ordinal, including after one or more inventories. Recovery uses the same retained row mode, operation token, profile, and grant. The ordinary plan encoding is preserved when the option is absent.

Closure checks structural consistency within each journal, agreement on overlapping inventories, and compatibility of each inventory with observed descendant branches and retained positive paths. A contradictory inventory leaves closure uncertified and preserves any previously accepted positives and realization registrations. The web workflow still uses positive requirements and leaves unreported names unknown.
:::

:::theorem "web-shard-runtime-refinement" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, durable-shard-runtime-refinement") (tags := "open-obligation")
*Open obligation.* Relate repeated gateway commands, static partition claims, and evaluator calls to the exact parent and child histories throughout recovery. The configured mode fixes placement per run and can use {bpref "shared-shard-evaluator-admission"}[shared shard admission] to account for each admitted producer. Dynamic replacement needs to fence old assignments and account for earlier attempts and any overlapping physical work. Settlement depends on the deployment's whole-attempt execution evidence.
:::

# Evaluator admission and report processing
%%%
tag := "evaluation-dispatch-adapters"
%%%

## Reserved remote evaluation

:::group "evaluation-admission-implementation"
Remote evaluation admission
:::

:::definition "reserved-remote-evaluation" (parent := "evaluation-admission-implementation") (uses := "atomic-reservation-and-grant, evaluation-dispatch-work, durable-evaluation-operation-attribution, start-operation-correlation, evaluation-settlement-evidence") (lean := "Hydra.Controller.RemoteEvaluationWork.Descriptor.create, Hydra.Controller.RemoteEvaluationWork.begin, Hydra.Controller.RemoteEvaluationWork.settle, Hydra.Controller.RemoteEvaluationWork.Endpoint.grpc")
An evaluator offer can use the same immutable attempt descriptor for placement, the guarded grant, and launch. The controller checks the original grant and its current held dispatch before sending Start. The dispatch can change while the request is in flight. Superseding the assignment or losing the reply leaves the hold charged. Report readers can observe open prefixes independently of the Start reply. The controller compares the exact attributed journal marker and asks the execution boundary for quiescence before resolving and releasing that grant. A superseded attempt can release its own hold after quiescence while its stale outcome leaves the current decision unchanged. If Start never arrives, an empty journal alone cannot rule out a later launch.
:::

:::definition "named-capacity-evaluator-dispatch" (parent := "evaluation-admission-implementation") (uses := "reserved-remote-evaluation, sqlite-named-capacity-ledger") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.interpret, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.begin, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.settle")
A caller can open a named capacity scope and pass its exact prepared grant call to the evaluator admission library. The interpreter extracts the work descriptor for the journal and Start arguments. Receipt lookup and the current dispatch check still compare the complete binding, including demand and original work. Settlement obtains the assignment from that exact grant and presents its original call and attributed terminal marker to the quiescence boundary.

A native evaluator fixture charges the named resources before Start, withholds the grant and Start replies, and recovers the same running attempt in an independent process. A changed demand producing the same work fails the receipt check. A current dispatch with the changed descriptor fails before Start. The gated producer emits a report before exit, and its seal leaves the named resources charged until a separate positive quiescence observation. An exact settlement retry leaves the original release unchanged.

The packaged queue records grants that can be consumed by the {bpref "headless-named-evaluation-consumer"}[headless evaluator]. The {bpref "web-named-queue"}[scheduled gateway] uses this queue. Other gateway modes retain their own admission policies.
:::

:::definition "headless-named-evaluation-consumer" (parent := "evaluation-admission-implementation") (uses := "named-capacity-evaluator-dispatch, headless-named-capacity-admission, durable-window-cursor") (lean := "Hydra.Completion.ResourceReservedSQLite.heldPage, Hydra.Controller.DurableQueue.SQLiteCursor.openEvaluationSweep, Hydra.Controller.NamedEvaluationConsumer.run")
`hydra-scheduler execute-evaluations` opens the initialized named queue storage. A bounded scan over the evaluation request range recovers the exact original calls of charged assignments. Its durable consideration cursor is scoped to the configured evaluator roster. A pass advances through temporarily unavailable work and wraps when it reaches the end. The cursor carries no launch permission. Separate consumers can see the same grant and retry the same attributed Start.

Each observation checks the held grant's exact receipt with the provisioned route. A verified terminal seal can settle an older assignment after positive quiescence. An open attempt can use Start only after a fresh exact current dispatch check. A restarted controller retries the same grant with its original attempt and operation token. A successor grant needs a fresh attempt. The evaluator journal serves positive reports independently while its producer runs. The optional {bpref "named-report-checkpoint"}[report sweep] runs independently of the held scan and can continue after settlement.

The route trusts an ordinary preparation rejection as evidence that the evaluator did not start. The reserved cancellation marker requires a separate {bpref "prelaunch-receipt"}[receipt] in this consumer. A managed producer requires the retained whole-process observation. A deployment can explicitly trust direct successful producer exit for a route whose execution boundary covers all of its work. A direct command failure or a missing observation retains the charge.
:::

### Sealing an unused attempt and dispatching a replacement

:::definition "prelaunch-receipt" (parent := "evaluation-admission-implementation") (uses := "prelaunch-authority, prelaunch-omissions, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.Journal.Prelaunch, Hydra.Evaluator.Journal.PrelaunchResult, Hydra.Evaluator.Prelaunch.Request.validate, Hydra.Evaluator.Prelaunch.encodedOutcome, Hydra.Evaluator.Prelaunch.apply")
An optional journal operation binds and seals an unused evaluator attempt in one decision. It arbitrates with producer admission at the same authority. A fresh seal or an exact replay establishes that this operation won. An ordinary binding is occupied even when the journal contains zero reports and identical terminal bytes. A conflicting binding or changed decision supplies no permission. The operator must protect the origin of the decision together with the binding and terminal.
:::

:::theorem "prelaunch-request-identity" (parent := "evaluation-admission-implementation") (uses := "prelaunch-receipt") (lean := "Hydra.Evaluator.Prelaunch.Request.eq_of_source, Hydra.Protocol.EvaluationPrelaunch.apply_validated")
Two validated requests with the same attempt and attributed source are equal. Applying a validated request calls the supplied operation with precisely that attempt, source and encoded terminal. The operator separately determines who may invoke the operation at this journal.
:::

:::definition "prelaunch-journals" (parent := "evaluation-admission-implementation") (uses := "prelaunch-receipt, prelaunch-promotion") (lean := "Hydra.Evaluator.SQLiteJournal.prelaunch, Hydra.Evaluator.PostgresJournal.prelaunch")
SQLite uses a write transaction over the attempt and its provenance record. PostgreSQL arbitrates on the unique attempt key and retains provenance in the attempt row. Both preserve earlier ordinary seals. Copying just the reports, source and terminal can preserve the visible page while changing an exact retry from replayed to occupied. The {ref "prelaunch-checks"}[journal checks] exercise recovery and promotion under controlled writers. An installation still needs one writable history and protection of each decision before acting on it.
:::

:::theorem "authority-indexed-evaluator" (parent := "evaluation-admission-implementation") (uses := "journal-authority-binding, reserved-remote-evaluation, prelaunch-receipt") (lean := "Hydra.Controller.RemoteEvaluationWork.Protected, Hydra.Evaluator.JournalAuthority.Reader, Hydra.Evaluator.JournalAuthority.Receipt, Hydra.Controller.RemoteEvaluationWork.Checked, Hydra.Controller.RemoteEvaluationWork.Checked.bound_of_protected")
Suppose a descriptor requires a protected journal or names one in the reserved namespace. Every checked route for that descriptor contains a protected endpoint whose identity equals the authority in the descriptor. The reader, Start receipt and prelaunch receipt share that identity as a type index. A legacy endpoint cannot supply this case.

Consider two journals containing identical attempts and reports. The sequence Start, then read, can be legal even if the read goes to the other journal. Ordering alone cannot prove agreement on the journal. The endpoint type requires agreement when composing operations. The adapter still has to obtain a reply from the designated history and correlate it with the actual request.
:::

:::definition "protected-evaluator-rpcs" (parent := "evaluation-admission-implementation") (uses := "authority-indexed-evaluator, evaluation-recovery-wrong-authority") (lean := "Hydra.Controller.RemoteEvaluationWork.Endpoint.grpcProtected, Hydra.Evaluator.Grpc.Start.startAtAuthorityOn, Hydra.Evaluator.Grpc.Endpoint.responseBefore, Hydra.Evaluator.Grpc.readerAtAuthority")
The gRPC adapter sends the expected identity on Start and on every page and report chunk. The evaluator checks the identity before admission. The client checks the returned identity before accepting the reply. Changing listeners during a large report therefore requires the replacement to serve the same authority. The protected gateway reader uses this path even when it only polls an earlier request.

Authority-qualified Start and Prelaunch use the {bpref "native-grpc-endpoints"}[bounded unary client]. Their receive loops use the same wire-byte allowance as the connection, with a final step to check completion. A fragmented reply can take more than 200 reads within the original deadline and byte limit. Ordinary Start retains its existing unary client.

Protected calls never fall back to unqualified methods. A protected listener refuses an ordinary Start. Unqualified read methods remain available for ordinary clients. Server wiring and the wire adapter are trusted to pair each observation with its real origin. Lean's index cannot authenticate the server or detect a copied journal.
:::

:::definition "prelaunch-grpc" (parent := "evaluation-admission-implementation") (uses := "prelaunch-request-identity, evaluation-prelaunch-session, protected-evaluator-rpcs") (lean := "Hydra.Evaluator.Grpc.Start.register, Hydra.Evaluator.Grpc.Start.handlerFor, Hydra.Evaluator.Grpc.Start.prelaunchOn, Hydra.Evaluator.Profiles.Service.profileBinding?, Hydra.Transport.Grpc.unaryBody")
The opt-in native RPC carries the logical authority, attempt, configured profile binding and operation token. The evaluator checks its provisioned identity and profile. The Prelaunch method on the evaluator listener accepts one uncompressed request in the generated field order with canonical encoding. The caller checks the echoed binding and disposition. These wire restrictions belong to this adapter.

After a lost reply the caller can repeat the exact operation. An older listener or a missing profile can prevent recovery. Matching the configured name cannot detect a replacement serving unrelated data. Restrict access to controllers entrusted with deciding supersession.
:::

:::definition "prelaunch-dispatch" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, prelaunch-grpc, prelaunch-journals, evaluation-prelaunch-race") (lean := "Hydra.Completion.ResourceReservation.Store.winnerWhileHeld, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.settleSuperseded, Hydra.Controller.NamedEvaluationConsumer.Route.enablePrelaunch, Hydra.Controller.NamedEvaluationConsumer.advance, Hydra.Controller.RemoteEvaluationWork.Seal.quiescent")
To seal a superseded attempt with no journal entry, or to recover the reserved cancellation marker, the headless consumer first checks the exact original hold. It requires a later winner with a different operation and a different pair of journal authority and attempt. A missing dispatch alone cannot justify sealing. Only a winning receipt, a matching zero-report reread and a stale resolution permit release through this path. An ordinary seal follows the separate termination policy. An ordinary preparation failure with the reserved marker can leave the hold charged indefinitely.

This route assumes exclusive allocation of each journal attempt across grants and registries. Every Start, including a delayed one, must reach the same protected history as the reads and cancellation requests. An unqualified Start on a different listener with the same profile would defeat cancellation. The protected route therefore requires the journal identity even when the profile, operation token and attempt all match.
:::

:::definition "evaluation-replacement-command" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, protected-evaluator-rpcs, evaluation-recovery-session, evaluation-replacement-grant, evaluation-attempt-freshness") (lean := "Hydra.Controller.NamedEvaluationConsumer.validReplacement, Hydra.Controller.NamedEvaluationConsumer.replace, Hydra.Controller.NamedEvaluationConsumer.replaceFile")
`hydra-scheduler replace-evaluation` requests a successor for a headless evaluation. For a fresh proposal the command checks the original receipt and hold, assignment, current dispatch and open journal. It preserves the invocation, authority, claimant, profile binding and resource demand. It advances the attempt number and requires a different operation and token from the predecessor. Reusing a profile requires the deployment to keep the effective inputs stable. The atomic grant compares the assignment and charges the successor against all holds still present. The command never releases the predecessor. An exact retry can recover the successor receipt without repeating the fresh proposal checks. The regular consumer checks current dispatch again before Start.

The old producer may still report. The deployment must preserve its charge until separate evidence permits release. The grant transaction does not recheck that the predecessor is still charged. Adjacent token inequality does not establish global uniqueness. Browser selections remain tied to the original grant and the command excludes them. The current report sweep selects initial grants only. Applying a policy to the successor's reports and deciding which earlier positives remain eligible require the {bpref "evaluation-replacement-reports"}[report admission rule] at the point of registration.
:::

## Sharing evaluation capacity across gateways

:::definition "shared-gateway-evaluation" (parent := "evaluation-admission-implementation") (uses := "reserved-remote-evaluation, remote-jobset-registration-recovery") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.openSQLite, Hydra.Web.Jobsets.EvaluationAdmission.Pool.producer, Hydra.Web.Jobsets.EvaluationAdmission.Producer.start, Hydra.Web.Jobsets.EvaluationAdmission.Producer.observeTerminal")
The gateway can share one SQLite quota for evaluator producers across its configured journal authorities. The registry binds the admission policy and authority roster before accepting triggers. Evaluation and realization quotas use separate reservation namespaces. The gateway submits configured placements and periodically retries capacity refusals. The direct profile trusts an ordinary successful exit for its configured process. The gateway trusts an attributed preparation rejection as evidence that the producer never started. This policy does not recover a seal-if-unused receipt. For either managed exit, {bpref "managed-local-evaluator-join"}[local cgroup evidence] is required to release capacity. A logical terminal remains visible while unconfirmed physical work stays charged.
:::

:::definition "postgres-gateway-evaluation" (parent := "evaluation-admission-implementation") (uses := "shared-gateway-evaluation, postgres-routed-transaction") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.postgresPolicy, Hydra.Web.Jobsets.EvaluationAdmission.openPostgres, Hydra.Web.Jobsets.PostgresMode.statement, Hydra.Completion.ReservedPostgres.openEvaluationWith")
The PostgreSQL adapter provisions an independent reservation namespace for evaluator requests. Its startup transaction binds the producer authority roster, slot quota, lifecycle policy, and writer scope along with the gateway's completion mode. Existing participants compare the same policy before accepting triggers. Every operation, including receipt recovery and settlement, uses the configured PostgreSQL transaction provider. The same evaluator protocol supplies exact terminal evidence. The deployment preserves each authority's journal and execution boundary independently of writer handoff.
:::

:::theorem "managed-provider-arguments" (parent := "evaluation-admission-implementation") (lean := "Hydra.Evaluator.ManagedIets.Provider.argv, Hydra.Evaluator.ManagedIets.Provider.argv_injective")
For a fixed provider, equal managed argument vectors imply equal configured options in the same order and equal source arguments. The provider matters. Iets with no options produces the same vector as `nix-eval-jobs` with a single `eval-jobs` argument and the same source. The receipt therefore records the provider separately. Equality of vectors says nothing about how an executable interprets them.
:::

:::definition "managed-local-evaluator-join" (parent := "evaluation-admission-implementation") (uses := "reserved-remote-evaluation, iets-report-stream, managed-provider-arguments") (lean := "Hydra.Evaluator.Profiles.Profile.managedProvider, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.execute, Hydra.Evaluator.IetsJournal.decodeObservedTerminal, Hydra.Controller.RemoteEvaluationWork.settle")
The Linux opt-in binds the local execution mode to the exact attributed profile before it starts. The gateway records its managed policy in the SQLite quota binding, so a replica using the ordinary policy cannot attach to that registry. The `systemd-cgroup-v2` descriptor selects Iets unless it also names the `nixEvalJobs` executable. Only the Iets adapter prepends the `eval-jobs` subcommand. Both commands append `--eval-store daemon --option allow-import-from-derivation false --max-jobs 0` and the source after the configured options.

A transient service contains the producer and its descendants in a protected cgroup. The trusted helper forwards each report as it arrives. Its exit receipt includes the provider, executable, actual arguments, exit code and emitted report count. Capture commits each report through the existing journal callback. The observed count must match before capture can seal.

A successful manager reply for the drained cgroup lets the terminal marker carry an independent execution observation. The reader checks the exact attempt and full journal source, including the operation token, before returning that observation. With a verified report count and observed command exit, a lost manager reply can still yield the logical terminal while the hold remains charged. A truncated stream leaves the attempt open. The capability covers the local producer process tree. Daemon store operations and any work outside that cgroup use their own accounting.
:::

:::definition "detached-managed-evaluator-capture" (parent := "evaluation-admission-implementation") (uses := "managed-local-evaluator-join, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.ManagedIets.Detached.Authority.start, Hydra.Evaluator.ManagedIets.Detached.execute, Hydra.Evaluator.Profiles.Service.start")
The v2 managed profile delegates capture to an independent local systemd service. The evaluator's gRPC process submits the original attempt, profile, and operation token. The capture service rechecks the provider and executable against the managed profile. It owns the SQLite begin and enters the producer only on a fresh committed begin. Two detached services can receive competing submissions for one attempt, but only the first binding authorizes production.

The gRPC process first checks for the exact existing binding. After submission it waits for a bounded begin acknowledgement tied to that handoff. Losing the acknowledgement leaves the effect uncertain while the independent capture can proceed. A replacement endpoint can recover the exact attempt and stream the journal while the same capture owner continues writing it. Both transient services receive short paths to requests in the protected authority directory. Each service checks and consumes its exact request before acting, so a large legal profile need not fit a systemd command-line argument. An uncertain submission can leave a request file in the protected directory. Keep handoff files private and run matching helper versions throughout capture. The provider and full argument vector change the private command and receipt format. The quota registry binds the v2 profile policy, which preserves the interpretation of execution evidence across endpoint replacement.
:::

:::theorem "managed-evaluator-execution-boundary" (parent := "evaluation-admission-implementation") (uses := "detached-managed-evaluator-capture, worker-replacement-settlement") (tags := "open-obligation")
*Open obligation.* Relate each evaluator reservation to the exact process boundary and launch permission for its attributed producer attempt. Retirement prevents a delayed Start from launching after settlement. The worker preserves evidence of an unused retired permission or completion of every process in the charged boundary. A successor can recover that evidence and release only the original reservation, or keep both attempts charged when spare capacity permits overlap. The controller needs this correspondence through worker failure and replacement.
:::

:::definition "shared-shard-evaluator-admission" (parent := "evaluation-admission-implementation") (uses := "shared-gateway-evaluation, web-shard-orchestration") (lean := "Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Web.Jobsets.EvaluationAdmission.Pool.producer, Hydra.Web.Jobsets.EvaluationAdmission.Producer.start")
Each fixed shard uses a separate grant key containing its registered invocation and own attempt. The saved placement checks the producer authority, operation token, and compiled profile. Capacity refusal leaves that child pending. A reader can settle its own hold when the exact marker supplies the required execution evidence, before the rest of the partition finishes. A successor can replay an exact sealed child without sending another Start, including after release or while the hold awaits physical evidence. Parent closure depends on the separate shard settlement and coverage checks.
:::

## Publishing an evaluator's derivations

:::definition "producer-derivation-publication" (parent := "journal-evaluator-implementation") (uses := "detached-managed-evaluator-capture, iets-derivation-correspondence, nix-derivation-handoff, nix-publication-capture") (lean := "Hydra.Evaluator.DerivationPublication.Config.validate, Hydra.Evaluator.DerivationPublication.onAppend, Hydra.Evaluator.DerivationPublication.publish, Hydra.Evaluator.DerivationPublication.Result")
An operator can configure a managed evaluator to export the derivation closure of a selected job. A confirmed append or exact append replay gives the producer one opportunity to publish. It checks the requested outputs against the evaluator's derivation, copies the closure into the provisioned file cache using stock Nix, verifies the cache recursively and compares closure metadata. Each entry must carry the configured signer name. The operator controls the cache, key and origin store.

Publishing runs between records and can delay the next one. A shared polling budget limits the Nix commands. A failed check leaves the report intact and permits discovery to continue. A lost append reply can skip the export. By default the evaluator does not rescan the journal on restart. A successful check makes no promise about retention or visibility through the worker's route. The worker checks that route independently before launch. See the {ref "scheduled-web-checks"}[two-host test].
:::

:::definition "journal-authority-binding" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.JournalAuthority.Id, Hydra.Evaluator.JournalAuthority.SQLite.provision, Hydra.Evaluator.JournalAuthority.SQLite.openDatabase, Hydra.Evaluator.JournalAuthority.SQLite.transaction")
An operator provisions a new SQLite journal once. The evaluator records a fresh random identifier and returns it to the operator. Reopening a protected journal requires the same identifier. The service checks it again within each journal transaction, including calls by detached producers. A missing file cannot silently become an empty history for the same identifier.

The identifier names a history. Copying the database also copies its identifier. The deployment must preserve committed entries, exclude divergent writable copies and retire processes that ignore the identifier. A read-only repair may need the service to recover an interrupted write first.
:::

:::definition "producer-publication-repair" (parent := "journal-evaluator-implementation") (uses := "producer-derivation-publication, journal-authority-binding") (lean := "Hydra.Evaluator.DerivationPublication.Repair.Citation.decode, Hydra.Evaluator.DerivationPublication.Repair.Valid.authority_unique, Hydra.Evaluator.DerivationPublication.Repair.read, Hydra.Evaluator.DerivationPublication.Repair.run")
An operator can retry a missed export using `--repair-publication`. The citation and the reader share a journal identity in their types. One set of citation fields can validate for at most one identity. The command resolves the original managed profile’s executable, including the configured `nixEvalJobs` path when present. It checks the attributed source, attempt, operation and ordinal against the committed positive report. It compares the selected name, output and derivation with the cited declarations before repeating publication under the configured profile.

Repair can proceed while the evaluation remains open. It does not start another evaluation, advance the journal, establish the controller's selection or promise future availability. The {bpref "producer-publication-sweep"}[optional startup scan] can revisit committed reports without a caller supplying individual citations.
:::

:::definition "producer-publication-sweep" (parent := "journal-evaluator-implementation") (uses := "producer-publication-repair, journal-authority-binding") (lean := "Hydra.Evaluator.DerivationPublication.Repair.SQLite.sweep, Hydra.Evaluator.DerivationPublication.Repair.republish")
Enabling `repairPublicationOnStartup` requires a provisioned `prelaunchAuthority` and managed `derivationPublication`. Each validated serve invocation starts one background pass over the protected SQLite journal before binding the listener. It can therefore publish even if binding fails. The operator authorizes the current export policy for matching historical reports, including previously published entries. Keep the original profile, executable and store mapping stable.

The scan reads batches of up to 64 report coordinates through the initial maximum SQLite row identifier. Keep the history append-only and avoid `VACUUM` during the pass. Row identifiers only bound the scan. For each matching positive, the evaluator reconstructs a citation, rereads it through the protected reader and retries publication without changing the journal. A failed export leaves later reports eligible. An inventory read failure stops the scan. Concurrent appends beyond the cut and failed exports can require another startup or an explicit repair. The pass provides no delivery guarantee.
:::

## Realization registration from reports

:::definition "realization-registration-recovery" (parent := "recoverable-dispatch-implementation") (uses := "realization-citation-from-membership") (lean := "Hydra.Controller.RealizationHandoff.recover")
A recovery sweep reads committed citations and requests their registration through a supplied capability. The capability promises a stable logical key for exact retries, including after authority changes. A failed scope read stops the sweep. An uncertain registration reply remains local to that citation and can be retried from the committed source. Current demand and assignment authority govern subsequent dispatch.
:::

:::definition "sql-realization-registry" (parent := "recoverable-dispatch-implementation") (uses := "selection-registration-interface, realization-registration-replay") (lean := "Hydra.Controller.SQLiteRealizationRegistration.openRegistration, Hydra.Controller.PostgresRealizationRegistration.openRegistration")
Both adapters own a configured exclusive request-ID interval. A transaction compares the exact origin and evidence and either recovers the existing key or allocates a fresh one. Conflicting evidence and exhaustion preserve prior bindings. Their inventory exposes registered requests, including requests awaiting a first grant. Other completion writers must respect the configured interval. PostgreSQL calls must reach the same logical registry or a successor preserving its acknowledged prefix.
:::

### Selecting and checkpointing named reports

:::theorem "named-report-selection-coverage" (parent := "evaluation-admission-implementation") (uses := "report-registration-checkpoint, accepted-report-prefix") (lean := "Hydra.Controller.NamedEvaluationMaterialization.mem_selectedOutputs_iff, Hydra.Controller.NamedEvaluationMaterialization.First, Hydra.Controller.NamedEvaluationMaterialization.Required, Hydra.Controller.NamedEvaluationMaterialization.pageIntents, Hydra.Controller.NamedEvaluationMaterialization.mem_pageIntents_iff, Hydra.Controller.NamedEvaluationMaterialization.configure, Hydra.Controller.NamedEvaluationMaterialization.selected_iff_required, Hydra.Controller.NamedEvaluationMaterialization.checkpoint_required_recoverable, Hydra.Controller.NamedEvaluationMaterialization.Required.same_ordinal, Hydra.Controller.NamedEvaluationMaterialization.no_empty_checkpoint_of_required")
Fix the accepted prefix, producer rules and evidence function. The configured batch selects exactly the required intents on one page. Each comes from a name absent from the prefix and earlier rows of this page, with a positive answer containing a configured output. An unresolved path still counts. Every requirement for the same name cites the same first ordinal, even across different outputs. If any intent is required, clearing the input batch's intents cannot authorize a checkpoint with an empty secured set.

Given the guarded checkpoint and a path from the ready phase to its working state, each required intent has a recorded binding or retained reconstruction evidence. This model checks exact answers. Establishing the prior prefix and relating the runtime comparison of reordered output maps to the model remain open.
:::

:::theorem "selection-from-open-prefix" (parent := "evaluation-admission-implementation") (uses := "named-report-selection-coverage") (lean := "Hydra.Controller.ReportMaterialization.Core.selectRow, Hydra.Controller.ReportMaterialization.Core.AcceptedReport.intent, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.Offers, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offers_iff, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.after_prefix, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offers_after_prefix_iff, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offered_iff_required, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.repeat_positive")
Start with an open report table, framed rows and selection rules for this producer. After any successful sequence of classification steps, the table retains its input observation and remembers all earlier names, including diagnostics. The next row offers a realization intent exactly when it first binds a name to a job containing a requested output. The output path can still be unknown. The intent cites that row's ordinal, attempt, segmented name and output. Its evidence uses the original input observation and that job.

This decision needs neither a seal nor a successful suffix. A repeated positive answer with the same job observation leaves the table unchanged. A different observation gives a conflict. Over a successfully classified page, the offered intents and required intents agree by membership. Their order, the number of deliveries, attribution of the supplied input to the actual journal, and successful registration require separate arguments.
:::

:::definition "named-report-checkpoint" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, selection-from-open-prefix, iets-report-materialization, report-registration-lost-reply, named-sqlite-replay") (lean := "Hydra.Controller.NamedEvaluationMaterialization.openSweep, Hydra.Controller.NamedEvaluationMaterialization.SQLite.openJournal, Hydra.Controller.DurableQueue.SQLiteCursor.openReportSweep, Hydra.Evaluator.Remote.pollFresh, Hydra.Controller.ReportMaterialization.Core.registerRows")
The optional sweep visits retained first grants even after evaluator capacity is released. It fixes the selection policy in the ledger and checks the enrollment's selections when supplied. Scheduled browser enrollments require those selections. Each selected grant can supply one bounded page per visit. The reader checks the attempt, attributed source, next offset, contiguous ordinals and consistency with the retained terminal marker.

The journal retains the first report bytes and ordinal for each segmented name. Before advancing the offset it requires receipts for every selected output introduced on the page. A lost registration reply can leave a committed intent. Replaying from the old offset recovers its original key. The ledger records page progress and any newly observed terminal marker together, marking completion once the acknowledged prefix reaches the terminal count.

The {bpref "named-sqlite-replay"}[SQLite replay argument] reconstructs the ordered requests from successful page appends under a first-answer lookup premise. Recovery of the same keys requires immutable producer reports and protected registration and ledger histories. The registration and checkpoint transactions are separate. Their correspondence to the model and eventual visitation of outstanding grants under churn remain open.
:::

### Retrying materialization from an open journal

:::definition "iets-report-materialization" (parent := "recoverable-dispatch-implementation") (uses := "report-materialization-contract, remote-evaluation-cursor") (lean := "Hydra.Controller.ReportMaterialization.Core.step, Hydra.Controller.ReportMaterialization.step")
The shared materializer takes a journal reader, a report interpretation, a job observation, and the caller's selection and evidence functions. It registers selections from the first accepted binding with the original source and ordinal. At a new ordinal, a positive answer with an equal job observation leaves the first answer and its registrations intact. An overlap at an existing ordinal must reproduce the exact journal record. The shared evaluator adapter supplies the parsed job and retains the original report line in the cursor. Its job observation compares the derivation and output mapping independent of the order of the output names.

A successful step returns the advanced cursor and table after the registry confirms all selected requests in the page. An uncertain reply can leave committed records whose exact keys a caller can recover by replay.

The gateway can schedule each request as soon as the registry returns its exact receipt. A contradiction later in the same page leaves the checkpoint unchanged. An earlier confirmed request retains its attribution and remains eligible for guarded dispatch. Once the producer's terminal marker is observable, the contradiction rejects report accounting for the run independently of the producer's exit. General {bpref "jobset-gateway-transport-refinement"}[gateway correspondence] remains open.
:::

:::theorem "open-report-materialization" (parent := "recoverable-dispatch-implementation") (uses := "protected-journal-pull, iets-report-materialization, ordered-runtime-retry, ordered-runtime-selection") (lean := "Hydra.Controller.ReportMaterialization.Streaming.OpenPull, Hydra.Controller.ReportMaterialization.Streaming.OpenPull.poll, Hydra.Controller.ReportMaterialization.Streaming.recover, Hydra.Controller.ReportMaterialization.Streaming.receipt_at")
Retry a one-report Iets step from the same open checkpoint with fixed selection rules and evidence function. Both raw reads must agree with successful unmarked pulls at the same authority setting, attempt and next ordinal. Assume the protected source matches the encoded input and the retained report decodes successfully. Each poll then appends that event and advances one position without a seal.

Suppose a registration returns an IO error and the retry succeeds. The registry and callback observations must respect the registration model, with a positive registration of the interrupted intent and its key preserved through retry. The interrupted output belongs to a newly observed job matching a rule. The retry returns the preceding registration pairs in order, then that exact intent and key. The prefix locates the callback even if the same output appears again.
:::

The missing reply alone cannot establish whether this caller allocated the key. The proof assumes agreement between the raw reader and the pull. It leaves input identity, a durable checkpoint write, dispatch and the separate {bpref "named-report-checkpoint"}[named sweep] to their adapters.
