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

`RemoteEvaluationAdmission.py` tests lost registration reply recovery, held-grant revisits across 15 `--once` vs. continuous multi-page sweeps (484 rows, identical digests/keys/markers), and bounded dual-seek SQLite paging over archived 83,739-row release journals (79,331 jobs, 4,408 diagnostics).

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
