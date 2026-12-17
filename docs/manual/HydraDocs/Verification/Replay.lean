import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Remote evaluation and report replay" =>
%%%
tag := "check-journal-replay"
%%%

`evaluator-journal` passed two scenarios on separate NixOS guests with a {bpref "grpc-evaluation-journal-page"}[native Lean client and server] and a {bpref "sqlite-evaluation-journal"}[SQLite journal].

:::table +header
* * Scenario
  * Observation
* * A gated producer commits an Iets-format report. The controller dies after granting realization of one output, before saving its cursor.
  * A new controller rereads the page, recovers the exact dispatch and grant receipt and distinguishes an empty running page from termination. No build runs.
* * The producer exits unsuccessfully and the server restarts.
  * Resuming at the replacement’s saved position recovers the failure and earlier positive work descriptor.
* * Pinned Iets supplies the reports.
  * The same endpoint delivers a typed job and diagnostic.
:::

A pinned SQLite probe recovered the exact report after killing the writer just after commit. Independent Lean and standard protobuf peers exercise attempt and position mismatches, gaps, failed status and missing status. Durable registration and retention still depend on deployment guarantees.

# Bound pages and reassemble large reports
%%%
tag := "check-report-ranges"
%%%

:::table +header
* * Request
  * Required result
* * Small report followed by two 2 MiB reports, 4 MiB protobuf budget
  * Return ordinals 0 and 1. Requests for two starting at 1 or 2 return only that ordinal. Preserve attempt, source, position, ordinals, bytes and completed seal count 3.
* * One oversized report or an empty sealed journal with oversized source metadata, page-only peer
  * `RESOURCE_EXHAUSTED`
* * Valid diagnostic JSON above 4 MiB in SQLite (`EvaluatorReportChunks.lean`)
  * A page-only peer returns `RESOURCE_EXHAUSTED`. Five {bpref "grpc-evaluation-report-chunks"}[range reads] restore exact bytes, ordinal, source and seal. Paging resumes at the next ordinal.
* * Seal a zero-report journal whose open page filled the 4 MiB frame.
  * A peer serving report ranges alone returns `NOT_FOUND`. {bpref "grpc-evaluation-terminal-ranges"}[Terminal ranges] recover the original source and seal.
* * Interrupt a 4 MiB outcome while a report remains unread.
  * A fresh {bpref "grpc-evaluation-record-ranges"}[component read] restarts at source byte zero and recovers that row and seal. Sealing during a separate 4 MiB source read leaves the returned page open.
:::

The evaluator uses stored gzip and the controller Nix-pinned gzip. To prevent the observed pipe deadlock, the dependency patch uses Lean’s `IO.Process.binOutput` to drain stdout and stderr while writing input.

* The pure session distinguishes complete empty reports from unfinished reads. It rejects repeated prefixes, empty nonprogressing suffixes and changed authorities or ordinals.
* The gRPC client rejects changed source or length, a missing suffix and loss or alteration of an initial seal. A qualified report read retries an unavailable suffix once at the same byte offset. A fresh pull starts at zero. An initially open observation stays open if later ranges agree on a seal. Contradictory later counts fail the pull.
* The {bpref "attributed-shard-first-page"}[shard reader] gets one job on an open page. The loopback worker serves the seal only after the callback runs. Omitting the operation from Start fails the journal precondition.

*Retention assumption.* A scripted peer splices two diagnostics with identical source, length and seal. The client accepts valid Iets bytes matching neither original. Reconstruction requires the authority to {bpref "retained-report-chunk-reconstruction"}[preserve each ordinal’s bytes].

The full `EvaluatorReportChunks.lean` source fixture from `af07392ae` passed with the pinned Lean interpreter and SQLite 3.54.1. It recovered a 16,777,267-byte diagnostic over 17 authorized ranges. The {bpref "replacement-report-prefix-comparison"}[replacement comparison] used two protected journals. After removing the predecessor database, it read the successor’s matching three-report prefix over h2c and left its extra report unread.

# Drain a backlog after evaluator release
%%%
tag := "check-report-backlog"
%%%

In `lean-laws`, `RemoteEvaluationAdmission.py` loses the first committed realization registration reply. A fresh scheduler recovers the same key. The grant for operation 42 is already held while the producer journal is open. The consumer retains the first {bpref "named-report-checkpoint"}[terminal marker] even when a later snapshot omits it.

Starting at ordinal 4, three fresh scheduler processes each commit one page of 32 reports. Before each page the fixture registers another realization against a separate resource, reconciles until its grant is held and visits one held realization in a fresh process. Operations 43, 44 and 45 arrive in order. The saved round ends at 43, so the visits are 42, 43 and 42 again. Missing worker routes expose these visits without launching a builder. All four assignments stay charged. The third page registers the selected report at ordinal 99.

The continuous scheduler commits the remaining twelve pages. The fixture requires at least one inventory batch with multiple pages and at most eight pages per batch. It compares all 484 retained rows with the journal and checks the original registration key, the unchanged grant and the late selection at ordinal 483.

A separate replay from identical SQLite snapshots compared 15 `--once` runs with two continuous batches of eight and seven pages. Both retained the same report bytes, offsets, intent keys and evidence, grant states and terminal marker. The number of batches can vary with the {ref "headless-admission-deployment"}[poll interval] and read latency.

## Reading a sealed release journal

The bounded SQLite reader used for evaluator RPCs fills the requested page from the remaining ordinals of the current decimal width, then from longer ordinals. Both index seeks share the transaction that reads the seal and applies the original byte budget. On the earlier archived release journal, both queries produced the same SHA-256 digest over the concatenated output of 2,617 requests for 32 rows each. In one local run, executing the batch in the pinned SQLite CLI and hashing the output took 6.99 seconds with the original query and 0.93 seconds with the two seeks. Both 32-row accounting runs accepted the complete 83,739-row journal and its seven projected selections. Their evaluator launch modes differed, so these runs provide no end-to-end speed comparison.

The web accounting path keeps 32 rows per request. In a 65-row loopback control, a conflicting report at ordinal 7 caused rejection before the malformed row at ordinal 40 was read. At width 256, the page decode reached both rows and accounting returned retryable pending. Wider pages preserved successful accounting on the healthy journal, while changing which failure the caller saw.

## Auditing the retained release inventory

A read-only audit of the two archived full Nixpkgs release runs counted 79,331 distinct jobs and 4,408 distinct nonfatal diagnostics per invocation. The auditor used the segmented names from the sealed producer journals and checked each configured `out` selection against exactly one producer row and its retained registration.

The two name inventories have equal multiplicities. For example, `findutils` on `x86_64-linux` moved from ordinal 9,155 to 9,156 with the same derivation and outputs. Six other jobs changed derivation or outputs, and diagnostic text differed. Replay still needs the exact ordinal and payload.

Stock Nix independently evaluated the seven configured selectors, `ivm` on `x86_64-linux` and `tarball` at both recorded source pins and input arguments. All 18 derivations, systems and output maps matched the corresponding producer reports. Each archive contained one nonfatal report for the deliberate failure, whose evaluation also failed in stock Nix. The additional two selectors were compared to producer rows only. Completeness of Iets discovery and standing coverage across future cuts remain open.

# Distinguish an unavailable reader from a refused start

:::table +header
* * Local peer (`lean-laws`)
  * Client or server observation
* * Read the HTTP/2 preface but withhold SETTINGS.
  * The report client reaches its {bpref "grpc-evaluator-deadlines"}[deadline] and closes the socket.
* * Record Start and delay the reply past timeout.
  * After reply release, exact retry on a fresh connection recovers the existing admission.
* * `EvaluatorGrpcDeadline.lean` sends uncompressed `Start`, `StartAtAuthority` and `Prelaunch` replies in over 200 fragments each, awaiting a PING acknowledgement per fragment.
  * The client recovers the scripted existing admission and occupied prelaunch decision.
* * Send two valid messages for distinct attempts to unary {bpref "legacy-start-trace"}[Start], then one on the same connection.
  * The server rejects the pair before any managed callback and invokes it once for the single request.
* * Return conflicting admissions with successful RPC status.
  * The client rejects the pair. A single reply omits the binding and still requires evidence of the matching invocation.
:::

These framing checks use no producer or persistent journal.

# Checking journal identity

`lean-laws` checks {bpref "journal-authority-binding"}[journal identity] at elaboration and runtime.

:::table +header
* * Boundary
  * Check
* * `JournalAuthorityTypes.lean`
  * {bpref "authority-indexed-evaluator"}[Types] permit endpoint changes within one authority. They reject cross-authority readers, Start, Prelaunch, receipts and publication citations, and replacement through an ordinary endpoint. No database or network runs.
* * `JournalAuthority.lean`
  * An open handle rejects a different SQLite history at its path. After writer death with an uncommitted insert on disk, read-only repair refuses access until writable rollback. Page reads, chunks and reopening each recover the earlier commit.
* * `EvaluationPrelaunch.py`
  * {bpref "protected-evaluator-rpcs"}[Protected Start] leaves misdirected journals untouched.
* * Two distinct journals share executable and profile. The alternate protected listener and an ordinary listener both produce successful terminals matching attempt and attributed source.
  * Neither rerouting nor disabling protection releases the blocked original’s charge.
:::

Adapters must bind handles to physical journals. A copied identity cannot distinguish forks. Operators must fence stale writers.

# Sealing an unused evaluation
%%%
tag := "prelaunch-checks"
%%%

An ordinary zero-report terminal can match cancellation byte for byte. In `DurableEvaluator.lean` distinct attempts produce identical web diagnostics. Only exact retry at the authority distinguishes the winner.

:::table +header
* * Race or failure
  * Required observation
* * First producer binding versus unused-attempt seal in {bpref "prelaunch-journals"}[SQLite and PostgreSQL]
  * Recover either winner across lost replies and restarts. Check rollback and conflicting bindings.
* * PostgreSQL promotion with standby replay paused and winning replies discarded
  * Distinguish log receipt from application. Exclude the old journal role, stop the writer and verify replay through the protected position before promotion. Both decisions survive. Exclusion persists after restart.
* * {bpref "prelaunch-dispatch"}[Headless scheduler] delays an authorized Start, installs a successor and loses the successful seal reply.
  * After evaluator restart recover the seal, release only the old grant and prevent delayed launch.
* * `EvaluationPrelaunch.py` stops the listener after the seal commits and before the scheduler receives a reply.
  * Use {bpref "retained-prelaunch-readback"}[retained receipt recovery] to release only the superseded hold before restarting the listener. Preserve the newer charge. An identical ordinary marker keeps its charge.
* * Scheduler creates the seal itself.
  * An identical ordinary marker and a successor sharing the old attempt each retain their charge. A winning Start launches once on the original listener and needs separate release evidence.
:::

The same promotion test discards the reply to an independent {ref "check-grant-retry"}[worker launch claim] committed during the replay pause. The standby receives the log while still showing the held slot without its claim. After replay, a fresh worker must recover both active bindings, refuse another start and keep the original slot charged. Only the successor records the supplied quiescence evidence and releases that slot. The restarted old writer retains its earlier claim and rejects the client role.

This test fences a shared database role and changes endpoints explicitly. It checks separate decisions on one writer. It stops at evaluator admission and supplies worker evidence without running a physical build.

# Replacing an interrupted producer

`EvaluationRecovery.py` starts one charged headless grant, kills the listener after report commit and keeps the producer blocked. Restart and exact Start retry preserve the open prefix without relaunch.

:::table +header
* * Same-journal {bpref "evaluation-replacement-command"}[replacement] condition
  * Result
* * Before begin, unreachable listener, changed predecessor or reused attempt, operation or token
  * Refuse replacement.
* * Two CPU units per attempt, two available in total
  * Preserve the first grant and refuse the second.
* * Four units in total, two concurrent identical submissions
  * Return one new assignment. The second producer reports with both holds charged. The driver unblocks the first separately.
* * Trusted direct success on the new attempt
  * Release only its charge. Retry returns the same assignment. The first journal stays open.
:::

This headless operation neither transfers a browser citation nor establishes old-producer quiescence.
