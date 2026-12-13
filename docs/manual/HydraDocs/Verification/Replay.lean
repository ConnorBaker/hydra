import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Remote evaluation and report replay" =>
%%%
tag := "check-journal-replay"
%%%

The `evaluator-journal` check runs a {bpref "grpc-evaluation-journal-page"}[native Lean server and client] on separate NixOS guests with a {bpref "sqlite-evaluation-journal"}[SQLite report journal]. A controlled producer commits an Iets-format report and remains open behind a gate. A controller reads it and commits a realization grant.

The test kills that controller before it saves the read position. A fresh process rereads the page, verifies the exact prior dispatch and grant receipt, and distinguishes an empty running page from termination. The fixture checks one selected output and records a grant without running a build.

The producer later records a failed exit. The server restarts, and the consumer resumes from the position saved by the replacement controller. It recovers the terminal outcome and the earlier positive work descriptor. A separate scenario captures reports from pinned Iets and consumes the typed job and diagnostic through the same native endpoint. Both scenarios passed in the two-guest VM test.

Focused checks with pinned SQLite kill a writer after commit and recover the exact report in a new process. Independent Lean and standard protobuf peer probes exercise attempt and position mismatches, report gaps, and failed or missing status. Correspondence for durable registration and report retention depends on the deployment's guarantees.

# Bound pages and reassemble large reports

The page-budget case requests a small report followed by two 2 MiB reports. The 4 MiB protobuf budget admits exactly the first two. Separate reads starting at ordinals 1 and 2 each request up to two reports and must return just the report at that ordinal. The verifier compares the attempt, source, starting position, ordinals and report bytes and requires the completed seal to retain its count of three. A single oversized report and an empty sealed journal with oversized source metadata must each return `RESOURCE_EXHAUSTED`.

The evaluator uses the library's stored gzip encoder and the controller uses Nix-pinned gzip. The fixture exposed a pipe deadlock in the original dependency. The tracked patch drains stdout and stderr while writing input with Lean's `IO.Process.binOutput`.

`EvaluatorReportChunks.lean` retains a valid JSON diagnostic larger than 4 MiB in SQLite. A page-only peer returns `RESOURCE_EXHAUSTED`. With {bpref "grpc-evaluation-report-chunks"}[range reads] the native client reconstructs the exact bytes at the original ordinal in five reads, preserves the source and seal and resumes ordinary paging at the next ordinal.

A pure session check distinguishes a complete empty report from an unfinished read. It rejects a repeated prefix, an empty suffix that makes no progress and changes of authority or ordinal. Over gRPC the client must reject a changed source or length, loss or alteration of a seal present on the first range and a missing suffix. Each retry starts at byte zero. If the first range has no seal, the observation stays open even if a later range carries one.

# Distinguish an unavailable reader from a refused start

Even a read bound to a journal authority depends on that authority {bpref "retained-report-chunk-reconstruction"}[preserving the bytes] at each ordinal. A scripted peer serves a prefix from one diagnostic and a suffix from another with the same source, length and seal. The client accepts the combination. It parses as a valid Iets report with bytes different from either original.

The `lean-laws` localhost fixture exercises {bpref "grpc-evaluator-deadlines"}[evaluator deadlines]. A peer reads the report client's HTTP/2 preface and sends no SETTINGS. The client reports a timeout and closes its socket. A second peer records a Start request and withholds its reply until the caller times out. The exact retry obtains the existing admission on a fresh connection after the first reply was released.

In `EvaluatorGrpcDeadline.lean`, a peer fragments the uncompressed replies to `Start`, `StartAtAuthority` and `Prelaunch` and waits for a PING acknowledgement after each fragment. Each reply requires more than 200 fragments. The native client must recover the existing admission and the occupied prelaunch decision. The peer supplies these decisions to test reply handling.

On the {bpref "legacy-start-trace"}[original Start route], a unary request containing two valid messages for different attempts must fail before the managed callback runs. One message on the same connection must invoke it exactly once. The client must reject two conflicting admission replies even with a successful RPC status. These framing checks need no producer or persistent journal. The reply omits the binding, so the caller still needs evidence that the response came from the matching invocation.

# Checking journal identity

The `lean-laws` fixtures check {bpref "journal-authority-binding"}[journal identity] at two boundaries. The {bpref "authority-indexed-evaluator"}[type checks] in `JournalAuthorityTypes.lean` ask Lean to accept a change of endpoint at the same authority and reject substitutions across authorities.

The fixture tries exchanging the reader, Start, Prelaunch, a receipt and a publication citation. It also tries to replace an evaluation through an ordinary endpoint. These are elaboration checks. They run no database or network operations. The adapter still has to associate a handle with the right physical journal.

`JournalAuthority.lean` changes the SQLite file behind an open handle. Operations against the wrong history must fail. It also kills a writer with an uncommitted insert on disk. The read-only repair path must refuse the read until a writable connection rolls back the insert. Page reads, chunk reads and reopening the journal each exercise recovery. The earlier committed report must survive. A copied identity cannot distinguish two forks of the same history. The operator still has to fence stale writers.

The {bpref "protected-evaluator-rpcs"}[native RPC checks] in `EvaluationPrelaunch.py` provision two distinct journals with the same executable and profile, plus an ordinary listener. A misdirected Start must leave the other journals untouched. The controls then run matching producers on both alternative listeners. Each has a successful terminal for the same attempt and attributed source while the original producer remains blocked. Neither rerouting the scheduler nor disabling the protected calls may let those foreign successes release a charge.

# Sealing an unused evaluation
%%%
tag := "prelaunch-checks"
%%%

The {bpref "prelaunch-journals"}[SQLite and PostgreSQL adapters] race a producer's first binding against a seal of the unused attempt. The checks cover both winners, rollback, conflicting bindings, restarts and lost replies. An ordinary zero-report terminal can have the same bytes as a cancellation. In `DurableEvaluator.lean` the two attempts have distinct identities, but both terminal observations contain zero reports and give the same web diagnostic. Only an exact retry at the authority distinguishes the winning operation.

The PostgreSQL promotion fixture pauses standby replay, discards each winning reply and verifies the difference between receiving and applying the log. It excludes the old journal role, stops the writer and checks replay through the protected position before promotion. Both original decisions must survive. After the former server restarts its journal role must remain excluded. The test controls writer access and changes the endpoint explicitly. The Start fixture stops at journal admission, before running a physical producer.

The {bpref "prelaunch-dispatch"}[headless scheduler check] delays an authorized Start, installs a successor and discards the successful seal reply at the controller boundary. After evaluator restart the scheduler must recover the original decision, release only the old grant and prevent the delayed request from launching.

A second case creates the seal through the scheduler itself. An ordinary identical marker and a successor sharing the old attempt both retain their charges. When Start wins, the test counts one launch on the original listener and requires separate evidence for release.

# Replacing an interrupted producer

`EvaluationRecovery.py` seeds one charged headless grant, starts a controlled producer and kills the evaluator listener after a report commits. The producer stays blocked. Restarting the listener and retrying Start must preserve the open prefix without another launch. A request to {bpref "evaluation-replacement-command"}[replace the evaluation] must fail before the original begin, while the listener is unreachable, with a changed predecessor or with reused attempt, operation or token.

Each attempt demands two CPU units. A pool of two must refuse replacement without changing the first grant. With four, two concurrent submissions of the same request must recover one new assignment. The scheduler starts a second producer. The test observes its first report while both holds remain charged, then unblocks the original producer separately.

It trusts direct success for the new attempt. Only that charge may be released. Repeating the request after completion must return the same assignment. The first journal stays open. This checks explicit headless replacement, without transferring a browser citation or proving the old producer quiescent.
