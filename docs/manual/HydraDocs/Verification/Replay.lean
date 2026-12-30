import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Remote evaluation and report replay" =>
%%%
tag := "check-journal-replay"
%%%

`evaluator-journal` verifies open-page replay after controller crash, failure recovery after worker restart, and typed Iets report delivery over {bpref "grpc-evaluation-journal-page"}[native Lean gRPC] and a {bpref "durable-jobset-evaluator-adapter"}[SQLite journal].

# Bound pages and reassemble large reports
%%%
tag := "check-report-ranges"
%%%

`EvaluatorReportChunks.lean` exercises 4 MiB frame limits, oversized diagnostic reassembly (including 16,777,267 bytes across 17 authorized ranges), terminal ranges for zero-report sealed journals, and component ranges for oversized metadata. The gRPC client rejects changed source/length, missing suffixes, and altered seals; the pure session rejects repeated prefixes and nonprogressing reads ({bpref "qualified-acknowledged-range"}[range contract]).

# Drain a backlog after evaluator release
%%%
tag := "check-report-backlog"
%%%

`RemoteEvaluationAdmission.py` loses a committed registration reply and checks that the same realization key and grant survive replay. A busy SQLite read while waiting for the producer seal is inconclusive, not permission to retry a write. The fixture must observe the completed 484-report attempt within the original wait.

Starting at ordinal 4, three `--once` passes each commit 32 reports while held visits rotate through operations 42, 43 and 42. A continuous consumer drains the remaining twelve pages. The fixture checks all fifteen frontiers, all retained report bytes against the journal, the terminal marker and the selected reports at ordinals 99 and 483.

The comparison of fifteen `--once` passes with continuous consumption and the audit of two archived release journals (79,331 jobs and 4,408 nonfatal diagnostics per invocation) were [separate experiments](https://github.com/ConnorBaker/hydra/blob/da46767d27ff93d5b35275ccc3f2b09fbc0a6553/docs/manual/HydraDocs/Verification/Replay.lean#L69-L79), not assertions of this fixture.

# Framing, identity, and replay checks

* `EvaluatorGrpcDeadline.lean` covers HTTP/2 preface timeouts, delayed Start retries, >200-fragment replies, and rejection of multi-message unary replies ({bpref "managed-start-recovery"}[Start recovery]).
* `JournalAuthorityTypes.lean`, `JournalAuthority.lean`, and `EvaluationPrelaunch.py` verify authority pinning, rollback refusal on uncommitted inserts, and isolation between distinct journals sharing a profile.

# Sealing an unused evaluation
%%%
tag := "prelaunch-checks"
%%%

SQLite and PostgreSQL fixtures race first binding against unused-attempt sealing across lost replies, paused standby replay, and listener shutdowns, verifying {bpref "headless-named-evaluation-consumer"}[retained receipt recovery] releases only superseded holds.

# Replacing an interrupted producer

`EvaluationRecovery.py` verifies same-journal {bpref "headless-named-evaluation-consumer"}[replacement] refuses before begin or on insufficient capacity, allocates one successor assignment under concurrent identical submissions, and releases only the successor's charge on trusted direct success.
