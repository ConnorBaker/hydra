# PostgreSQL progress and lock-order register

Track a **wait edge**, not just a screenshot. PostgreSQL detects a database lock cycle and aborts a participant (`40P01`). A single waiter, a client waiting for a free connection, or a writer that committed but lost the reply can stay stuck without such an error. A UI label is the last *recorded* observation. None of these tests identifies the cause of a particular production incident.

R1–R6 and L1–L7 checked 2026-12-29 on PostgreSQL 18.7, native Linux/aarch64. Rust baseline [NixOS/hydra `39e041e29`][upstream]; Lean before these changes [ConnorBaker/hydra `6a0612919`][before]. The Rust SQL, queue-runner state logic, schema and Perl cancellation helper used below agree at both pins. Keep IDs stable across merges. For each patch record issue/PR, reviewed commit, affected callers, before/after schedules, DB version and backports **here**. No upstream issues or PRs have been filed by this work.

| ID | Owner / target | Observation | Status and next check |
|---|---|---|---|
| R1 | Upstream runner + web | Finished counter vs cancellation | SQL cycle reproduced. Open: lock complete sets, check affected rows. |
| R2 | Upstream evaluator | Current flags vs ordered finish | SQL cycle reproduced under a legal reverse scan. Open: lock each batch in key order. |
| R3 | Upstream builder + runner | “Sending inputs” after “Building” | Reordered writes reproduced, **no cycle**. Open: sequence per attempt. |
| R4 | Upstream runner + evaluator | Finished counter vs repoint | SQL cycle reproduced; propagated-step control changes outcome. Open: pair with R1/R5. |
| R5 | Upstream runner + evaluator | Late completion after repoint | SQL guard gap reproduced. Open: pin the observed derivation/occurrence. |
| R6 | Upstream runner | Pool pressure and error cleanup | Static leads only. Verify client/task lifecycle separately. |
| L1 | Lean budget | Setup replay vs admission or schema evolution | `40P01` reproduced; fixed order and regression in this branch. Offline upgrade only. |
| L2 | Lean grouped queue | Enrollment vs expansion | `40P01` reproduced outside the writer fence; bounded cursor refusal and resumable retry in this branch. |
| L3 | Lean SQL clients | Reader assigned to a busy client | Missed deadline reproduced; admission repaired. Not SQL deadlock. |
| L4 | Lean worker | Singleton held by another writer | Ordinary wait demonstrated. Monitor; no general write deadline. |
| L5 | Lean worker | Claim reply lost before local task creation | Retained capacity reproduced. Open: physical exclusion and recovery. |
| L6 | Lean evaluator | Interrupted input staging after Begin | Occupied attempt reproduced with simulated provider. Open: supervision and fencing. |
| L7 | Lean grouped queue | Pre-expansion ticket cannot finish | Cutover and stale-plan controls repaired. Cross-database correspondence remains open. |
| L8 | Lean PostgreSQL unit pools | Speculative replay read vs maintenance | `40P01` in **rejected prototypes**. Retain the pool-first locked tag check, skip only the generation write/lock on recorded calls. |
| L9 | Lean SQLite queue | Drained worker after last-unit refusal | Recurrent pending call without a SQL blocker. Explicit, pinned retirement now supported; not automatic failover. |
| L10 | Lean PostgreSQL launch pool | Live grant vs reopening the same pool | Parent `40P01` reproduced on stock tables; bind launch mode **before** tag/index DDL. |

## Capture before intervention

Use a separate read-only connection on the relevant primary, under existing monitoring privileges. Sample again in a fresh transaction. Save the application, PID, database and server log including SQLSTATE, deadlock detail and transaction boundaries. Redact sensitive values. Check **both** managed and evaluator databases. A blocker can be idle in a transaction or itself blocked; an idle pooled connection outside a transaction is different. A blocker PID of zero can denote a prepared transaction; check `pg_prepared_xacts` separately.

```sql
SELECT datname, pid, application_name, state, xact_start, wait_event_type,
       wait_event, pg_blocking_pids(pid) AS blockers
FROM pg_stat_activity
WHERE pid <> pg_backend_pid() AND datname = current_database()
ORDER BY xact_start NULLS LAST, pid;
```

For legacy Hydra, correlate `(build, stepnr, machine, drvpath, busy, status)` in `buildsteps` with the scheduled queue, machine jobs, builder and Nix logs. Check whether the **same step** advanced. For Lean, keep the original trigger, invocation, attempt, authorized journal, request/generation, grant operation, claimant, assignment and execution occurrence. Compare dispatch, hold, launch record, physical join, journal frontier, seal and delivery separately. Never publish tokens or service credentials in a ticket.

- `40P01` is not `40001` (serialization failure), `55P03` (`NOWAIT` or lock timeout) or `57014` (query canceled, including statement timeout). A snapshot after a deadlock victim was chosen can show no waiters. Check [PostgreSQL lock compatibility and deadlocks](https://www.postgresql.org/docs/18/explicit-locking.html), [monitoring](https://www.postgresql.org/docs/18/monitoring-stats.html) and [blocking PIDs](https://www.postgresql.org/docs/18/functions-info.html).
- A plain `psql` connection or monitoring `SELECT` does not clear a busy row or notify the scheduler. Record the *actual* command, affected rows, whether a prior transaction ended or a new attempt started. Changing a row may also fire a [notification trigger][notify]; this does not diagnose or safely repair the underlying operation.
- Bound waits to suit each deployment. Confirmed transaction abort permits a retry **from the top**, after checking the original identity and effects outside that transaction. A lost reply can hide a commit: read back or use the documented exact replay. Do not edit busy flags, grants, leases or receipts to make counters look right. A timeout is not physical termination evidence.

## Rust / upstream patch queue

### Reproduce without a running Hydra

From this fork’s root as a non-root user:

```bash
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix develop .#lean -c python3 -I scripts/check-postgres-progress.py
```

[The diagnostic](../../scripts/check-postgres-progress.py) starts a disposable local PostgreSQL cluster with a private socket, no TCP and no inherited PostgreSQL connection settings. It loads the actual schema with triggers enabled, extracts the Rust SQL literals, and gates the second lock request on `pg_blocking_pids`. It models the single-build DBIx cancellation update, not the whole web request. It runs **SQL schedules**, not the queue runner, provider, evaluator transaction, database pool or Rust retry loop. The diagnostic expects today's counterexamples. When changing a caller or query, retain the old schedule as a baseline, update the extraction and add a check of the actual patched caller. No elapsed time is a performance result.

At the pins above, both success and failure **UPDATE suffixes** produce one `40P01` in each of R1, R2 and R4, versus a wait and **no** `40P01` in each of six ordered controls. The additional R4 foreign-key control waits without a cycle. The test checks per-ID final states and the trigger counter, not a fixed choice of victim. In the recorded run the peer was the victim each time. R2 retries the current-flag SQL after abort; R4 deliberately does not replay an isolated suffix across a changed binding.

### R1 — a trigger is a lock acquisition

[Success][success] and [failure][failure] sort by ID, then update builds one by one. The [finish][finish] and [failure][fail-update] updates change `finished` from 0 to 1. The [row trigger][counter] immediately updates one `NrBuilds('finished')` row **C** in the same transaction. With unfinished builds **B1** and **B2** sharing work:

1. Completion A updates B1, taking B1 then C.
2. [Cancel][cancel-call] B updates B2, holds B2, waits on C via the [same transition][cancel].
3. A asks for B2. Sorting A’s loop did not prevent `C → B2 → C`.

**Patch candidate:** before any related child writes or finished transitions, prelock the entire affected set in ascending ID order inside each retry, e.g. `SELECT id … ORDER BY id FOR NO KEY UPDATE` for non-key updates. Include bulk cancellation/restart, failure and previous-failure paths in the audit. Recheck eligibility under lock, preserve idempotent conditional updates and make cancellation return the actual affected count, not a preceding count. Measure rows locked and contention on C. Do not turn the control into a global table lock.

### R2 — ordered input does not order a bulk update

[Current-flag selection][flags] sorts IDs, but `UPDATE … WHERE id = ANY($2)` takes rows in the executor’s order. A holds B1. B visits B2 then waits on B1. A wants B2. The test inserts 2 before 1, checks heap order and a sequential plan, and supplies **sorted** `[1,2]`. This is a possible plan, not a measured frequency. The [follow-up][followup] is outside ingestion and retries the work.

**Patch candidate:** lock each chunk in ascending order and update it in the **same transaction**, preserving the guard and bounded batches. An autocommit pre-read does not hold the locks. Test both flag directions, concurrent replacement of the current evaluation and an abort between chunks. Recheck index plans for sparse and dense memberships.

### R4 and R5 — repoint is not just another finish

[Membership][inherit] may inherit a build whose derivation changed. [Repoint][repoint] already prelocks in ID order, inside [the evaluation transaction][ingest]. In R4, A finishes B1, holding C. B locks unfinished B2 and finished B3, then needs C to reset B3. A needs B2. **Both callers can use ascending build IDs and still deadlock.** Failure is especially path-sensitive: a prior [propagated step][step-insert] can take `KEY SHARE` on B2 through its [foreign key][fk]. That blocks the evaluator’s `FOR UPDATE` earlier; adding that insertion to the failure suffix removed this cycle. Do not infer every failure path reaches it.

R5 requires no overlap. Repoint B2 from `a` to `new2`, leaving `finished=0`. A completion captured for `a` can still update by `(id, finished=0)`. The same query with a matching-old-path predicate does not. This proves a **missing discriminator in the SQL**, not that the full caller committed an incorrect build. Upstream deliberately reuses some equal outputs. Specify whether a result, dependency failure, trace, notification or log may transfer to the new derivation. A path alone cannot distinguish A→B→A or restarts.

**Patch candidate:** combine R1 prelocking with a checked occurrence/binding and explicit treatment of stale or skipped writes. Recompute the eligible set on retry, including downstream notifications, products and metrics. Test repoint-first, completion-first, rollback, repeated paths and actual propagated failures. Keep repoints in ingestion: moving the list into a post-commit in-memory follow-up reopens a crash gap.

### R3 and R6 — symptoms without a database cycle

- **R3.** The [builder][phase] reports an input phase and later building. Wire [`SeningInputs = 2`][wire] maps via [conversion][convert] to [`SendingInputs = 20`][model], rendered as [“Sending inputs”][ui]. The [schema comment][comment] saying 4 is stale. The [RPC][rpc] spawns the update before replying; the [SQL][step] rejects terminal rows but does not order nonterminal writes. `30 → delayed 20` leaves 20 with zero blockers; a late 20 after terminal 0 cannot reopen it. Order reports by execution and sequence or serialize per step. Don't assume numeric ordering models retries. Test dropped, repeated, late and terminal reports. No production transfer hang was reproduced.
- **R6.** [Dispatch][dispatch] retains a connection while [resolution][resolve] can request another, and [submission][submit] also checks out a connection. [Finalization][finalize] can fail before machine cleanup; [guard cleanup][guard] and the scheduled queue are not the same as a machine’s occupied jobs. Inspect outstanding checkouts, returning paths and machine slots under a bounded pool and failed finalization. These are **static investigation leads**, not a demonstrated leak or a PostgreSQL wait cycle.

### Rebase checklist

Keep the historical [evaluation retry][eval-retry], [shorter current-flag transactions][flags-history], [runner retries][retry-history] and [ordering][order-history] in view. [Rust evaluator retry][eval-rust], [atomic repoint][repoint-history] and [batched flags][batch-history] changed the boundaries. The [shared retry helper][retry] handles `40P01` and `40001` for up to ten attempts; it does not remove a cycle or cover an unobserved commit. Re-run against the full schema, not a trigger-disabled fixture. Track the upstream reviews alongside [the previous diff](upstream-39e041e29.md).

## Lean / fork patch and regression register

The following checks use the actual Lean adapters on private databases, not the legacy schema. Run the `lean-laws` PostgreSQL shards as described in [Verification](../manual/HydraDocs/Verification.lean). Source links below refer to this branch. The tests exercise particular interleavings, not a proof of global deadlock freedom.

### L1 — group budget row before grants DDL

On the parent, replaying [`provisionPool`][budget] took a grants-table `ShareLock` for `CREATE INDEX IF NOT EXISTS` before the singleton `group_evaluation_pool` row. Even when the indexes existed, `acquireHold` held the row first and needed `RowExclusiveLock` for a fresh insert. On an old schema, `enrollLane` needed `AccessExclusiveLock` to add `stage_tokens` after the row. Both controlled overlaps returned `40P01` with replay holding `ShareLock`.

Keep the transaction-scoped schema advisory lock; create/seed the pool, lock and validate its row, **then** take dependent DDL locks. [SharedGroupEvaluationBudget](../../lean-tests/gateways/SharedGroupEvaluationBudget.lean) gates replay behind admission, enrollment and drained upgrade, rejects premature DDL locks, checks persisted accounting and tests standalone upgrade too. The fixed order adds a setup statement, not a per-grant retry. Do not run mixed-version writers or simultaneous upgrades. [Lease revocation][veto] uses a lane `NOWAIT` veto and independent readback before relinquishing a managed lease; do not nest those transactions.

### L2 — cursor versus managed pool

[Enrollment][enrollment] takes registration cursor `FOR SHARE` → caller scope → managed pool → allocator → binding. [Expansion][expansion] takes pool → fleet → held/registration cursor. In a separate lane transaction: evaluator pool → report policy → trigger cursor. Holding the caller scope let an enrolling session take the registration cursor and wait. Expansion took the pool and waited on the cursor. Releasing the scope completed the cycle on the parent (`40P01`). This deliberately violates the required writer fence.

Cursor acquisition now uses `NOWAIT`. [GroupExpansion](../../lean-tests/control/GroupExpansion.lean) requires `55P03` and the right busy relation for each cursor. **Only the registration cycle was demonstrated.** A destination conflict rolls back that transaction. A later lane conflict can leave the destination and earlier lanes committed. Keep writers fenced, restore access, and retry the identical plan. No second epoch advance. Table locks and unrelated waits are not bounded by row `NOWAIT`.

### L3 — client capacity, not backend locks

The old ninth pooled reader was assigned to a particular busy connection. An absolute read deadline could expire unnoticed even if another reader returned. [SlotTracker][tracker] now checks out any idle slot, with a condition variable for ordinary calls and capped caller-side backoff outside the mutex for [expiring reads][read]. Timed checkout creates no background request. An asynchronous timer alone needed a regular Lean worker that could itself be blocked. [PostgresFfi](../../lean-tests/substrates/PostgresFfi.lean) holds eight readers, checks writer independence, expiry before release and reuse of just the released backend. No fairness or hard wall-clock guarantee; ordinary writers, CLI, DNS, shutdown and external services have separate progress requirements.

### L4 and L5 — waiting for a writer versus losing its reply

[Worker Start][start] runs optional preflight outside its mutex, between the pending check and the guarded start. A [managed claim][claim] then uses the [pool guard][pool], generation, slot and occurrence before launching the task. The mutex spans SQL: a nonresponding writer can stall unrelated worker calls. No reverse edge from SQL to this mutex is established.

[ManagedClaimWait](../../lean-tests/control/ManagedClaimWait.lean) distinguishes the following cases:

- L4: a configured lock timeout gives `55P03`, no claim, no launch. Without that timeout the named writer waits on the exact blocker while controller reads succeed. After blocker commit the **same call** runs once; its duplicate observes existing work. A join permits retirement and release.
- L5: mask a fresh claim reply **after commit**, before the worker receives it. Both observed writers become idle. There were zero action callbacks for that occurrence, yet live retry and reopening the worker cannot spend that claim. A sweep returns busy and another request cannot take its capacity. That is deliberate exclusion, not a safe automatic recovery. Preserve the exact occurrence; require independent join or the supported, properly fenced replacement and termination evidence. Do not make a timeout a negative acknowledgment. The fixture simulates reply loss and reopening, not host failure.

### L6 and L7 — recovery cuts

- L6: [evaluation staging][stage] runs **after** a fresh [Begin][capture]. A local protected SQLite experiment with a gated fake copy returned a sealed rejection on reported error. Killing capture during copy instead retained an unsealed zero-report attempt. Restart with the original token returned `existing` without a second copy; prelaunch was occupied. This is not an actual Nix transfer or SQL deadlock. Separately, [worker input retention][retention] is preflight, not a transaction spanning the transfer. Inspect the two lifecycles separately. See [operator recovery](../manual/HydraDocs/Deployment/Queue.lean) and `journal-batch-overlap`.
- L7: [EvaluatorOutageProgress](../../lean-tests/gateways/EvaluatorOutageProgress.lean) covers four pending winners across expansion, including an unticketed transfer, an open ticket and an already delivered child. Request 21 becomes terminal **after** expansion; the fixture then withholds migration evidence and tests a changed frontier. Validate every supplied lane before the first mutation. Only an exact source fleet may create a migration; replay requires its exact retained plan. [Repair][repair] checks the live policy, recorded alternatives, frozen prefix and ticket before delivering the original child. An accepted ticket survives cancellation. Missing migration evidence or a wrong prefix cannot justify releasing a ticketed winner. Preflight is not a fence or a proof the operator supplied all lanes. Current and historical zero-frontier commands must check the replacement binding. A replayed reservation is not a new launch; a changed operation or token must fail. History lookup stops after 64 completed predecessor edges. Keep the [open recovery contracts](recovery-contracts.md) visible.

### L8 — a read before the pool lock can invert maintenance order

2026-12-30, PostgreSQL 18.7, relative to `c5bde5aaa`. **Not a deadlock observed in the parent or a production diagnosis.** The [early-replay experiment](observation-boundaries.md#1-best-coordination-candidate-return-a-recorded-unit-slot-answer-before-capacity-arbitration) saved four nested SQL statements on a hit, but that count omitted locks retained on a miss. Two tests on disposable unit pools (`READ COMMITTED`, same registration and one slot):

1. Session A takes `ACCESS EXCLUSIVE` on `slot_pool`. Session B replays a tagged call. The grants-first prototype holds `AccessShareLock` on `recoverable_grants` and `slot_grants` while waiting on A. Confirm the edge with `pg_blocking_pids` and `pg_locks`; A requests `ACCESS EXCLUSIVE` on `slot_grants` → `40P01`. Starting A on `slot_grants` and requesting `recoverable_grants` gives the other inversion. Pool-first SQL avoids these particular edges on the tested engine; text order is not a general ordering guarantee.
2. Even a pool-first join fails on a **miss**. A takes `EXCLUSIVE` on `slot_pool` (or locks its singleton row). B's plain join succeeds with no result but holds access-share locks until commit. B then needs the stronger pool lock, waits on A, and A's `ACCESS EXCLUSIVE` on `slot_grants` closes the cycle. A speculative subtransaction with rollback on absence passed these schedules but adds work and exception paths to fresh calls.

[Chosen code](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Reserved.lean#L59): retain the original pool row lock **before** testing the tag, even for replay. Do not acquire a generation lock for an already tagged immutable receipt on the ordinary protected writer. Under the same barriers the parent and this variant allowed A to take the next relation `NOWAIT`; a fresh miss waited with no tag-table lock. [Permanent regression](../../lean-tests/compute/PostgresLaunchRecovery.lean#L83): two fresh contenders must be waiting at the pool when A locks the tag table, then exactly one wins. Replaying each winner must take neither `RowShareLock` nor `RowExclusiveLock` on `recoverable_requests`. A separate preceding reserve can still wait there. Keep schema changes and privilege maintenance outside live writer traffic. This does not prove global deadlock freedom.

### L9 — no eligible *call* despite an eligible alternative

[Reproduction and controls](../../lean-tests/gateways/NamedProposalRetirement.lean): C takes the last unit between selection and preparation of A. A's reservation is refused, not a recorded rejection. Release C, drain A, leave B eligible for the same generation. The caller preparation still blocks B in later sweeps. No SQL lock has to be held. Restoring A or [explicitly fencing the exact proposal](../manual/HydraDocs/Deployment/Queue.lean#L24) can permit progress. Protect the registration origin, activation and one writable grant history. Never delete a preparation, clear a hold or infer that an unanswered writer cannot commit.

### L10 — launch-store reopen vs a fresh unit grant

PostgreSQL 18.7, 2026-12-30, [parent `c5bde5aaa`](https://github.com/ConnorBaker/hydra/commit/c5bde5aaa8b426bc448d0f76707c2df1098610bc). This is **not L8**: it used the shipping [launch opener](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Launch.lean#L375) and a normal grant. No injected trigger, database-policy change, or intentional out-of-order writer is needed. No link to a specific incident or to the upstream Rust implementation has been established.

1. Initialize `hydra_reserved_launch_completion` with one slot, one pending generation and the ordinary fixed launch authority. Hold the generation row `FOR UPDATE` in a third transaction to expose the interleaving. Run `reserve_slot_grant` for a fresh first call. Observe the grant waiting on the generation after taking the pool lock.
2. Reopen the same pool with `RecoveryPostgres.openWith`. In the parent, `CREATE INDEX IF NOT EXISTS slot_grants_held` retained a `ShareLock` on `slot_grants`, **even with the index present**. The later `ALTER TABLE slot_pool ADD COLUMN IF NOT EXISTS …` waited for `AccessExclusiveLock` behind the grant’s `RowShareLock`. The provisioning advisory lock only serializes other installers.
3. Release the generation. The grant's insert needs `RowExclusiveLock` on `slot_grants`. `pg_blocking_pids` showed both directions and PostgreSQL chose a `40P01` victim. Both the existing-index and dropped-index controls reproduced it. The holding generation transaction is gone before the cycle forms.

[Fix](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Reserved.lean#L18): include the launch-mode binding after creating the singleton table, **before** the dependent tag table, index and triggers. Keep all setup in the same schema-serialized transaction. Repeating both schedules, the opener waited without the tag lock, both calls committed and exact replay left one charge. [Regression](../../lean-tests/compute/PostgresLaunchRecovery.lean#L83): block the pool, observe both competing grants and the real reopen waiting there, require immediate exclusive access to the tag table, then release and check successful reopening and one winner. Upgrade all openers together. Old binaries can still take the bad order and reinstall old functions. No claim of global deadlock freedom or safe live schema migration.

[upstream]: https://github.com/NixOS/hydra/tree/39e041e2986c3a6ab4d95927ec85ccd58c564e22
[before]: https://github.com/ConnorBaker/hydra/tree/6a06129193cc1cc6adb9e1254525a544221f56cc
[eval-retry]: https://github.com/NixOS/hydra/commit/f9d828bb4c326aadd13443662671d26a39c4a529
[flags-history]: https://github.com/NixOS/hydra/commit/95317c8aa07f9d9f03f46edfbf3e5bedb4eb14b7
[retry-history]: https://github.com/NixOS/hydra/commit/daee95fac59b0c565a666a92dcd105184db8d8c3
[order-history]: https://github.com/NixOS/hydra/commit/c1d041ba28565dd080c75b4218edf12f5c978a60
[eval-rust]: https://github.com/NixOS/hydra/commit/80c26b993460825ca4fbe8ad4003d563b4b7408c
[repoint-history]: https://github.com/NixOS/hydra/commit/e288def60319d62079bd8b41776cbfb9cb4ca2ab
[batch-history]: https://github.com/NixOS/hydra/commit/c2b843cfd531d564ad6d73c10fa2daee7983dae5
[notify]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra/sql/hydra.sql#L231-L244
[success]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-queue-runner/src/state/mod.rs#L2113-L2138
[failure]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-queue-runner/src/state/mod.rs#L2413-L2492
[finish]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/crates/db/src/connection/builds.rs#L277-L306
[fail-update]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/crates/db/src/connection/builds.rs#L199-L229
[counter]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra/sql/hydra.sql#L659-L682
[cancel-call]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra/lib/Hydra/Controller/Build.pm#L541
[cancel]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra/lib/Hydra/Helper/Nix.pm#L525-L538
[flags]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-evaluator/src/queries.rs#L255-L307
[followup]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-evaluator/src/evaluate.rs#L76-L99
[inherit]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-evaluator/src/ingest.rs#L151-L173
[repoint]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-evaluator/src/queries.rs#L317-L342
[ingest]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-evaluator/src/ingest.rs#L308-L314
[step-insert]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/crates/db/src/connection/steps.rs#L282-L312
[fk]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra/sql/hydra.sql#L307-L308
[phase]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-builder/src/state.rs#L525-L590
[wire]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/proto/v1/streaming.proto#L194
[convert]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/crates/proto/src/lib.rs#L603-L609
[model]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/crates/db/src/models.rs#L34-L44
[ui]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra/root/common.tt#L288-L300
[comment]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra/sql/hydra.sql#L266-L273
[rpc]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-queue-runner/src/server/grpc.rs#L484-L502
[step]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/crates/db/src/connection/steps.rs#L68-L79
[dispatch]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-queue-runner/src/state/mod.rs#L934-L955
[resolve]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-queue-runner/src/state/step_info.rs#L85-L101
[submit]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-queue-runner/src/state/mod.rs#L1154-L1175
[finalize]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-queue-runner/src/state/mod.rs#L1976-L1992
[guard]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/hydra-queue-runner/src/state/mod.rs#L784-L814
[retry]: https://github.com/NixOS/hydra/blob/39e041e2986c3a6ab4d95927ec85ccd58c564e22/subprojects/crates/db/src/retry.rs#L10-L52
[budget]: ../../packages/control/queue/implementations/postgres/HydraQueuePostgres/GroupEvaluationBudget.lean#L251-L311
[veto]: ../../packages/control/queue/implementations/postgres/HydraQueuePostgres/GroupEvaluationBudget.lean#L585-L648
[enrollment]: ../../packages/control/queue/implementations/postgres/HydraQueuePostgres/RegistrationAdmission.lean#L480-L540
[expansion]: ../../packages/control/queue/implementations/postgres/HydraQueuePostgres/NamedEvaluationMaterialization/GroupExpansion.lean#L331-L591
[tracker]: ../../packages/substrates/sql/api/HydraSqlApi/SlotTracker.lean#L48-L85
[read]: ../../packages/substrates/sql/implementations/postgres-ffi/HydraSqlPostgresFfi/Pool.lean#L79-L84
[start]: ../../packages/compute/worker/core/HydraWorker/ExecutionAuthority/Core.lean#L279-L309
[claim]: ../../packages/control/elasticity/implementations/postgres/HydraElasticityPostgres/Managed.lean#L172-L240
[pool]: ../../packages/control/elasticity/implementations/postgres/HydraElasticityPostgres/WarmPool.lean#L125-L190
[stage]: ../../packages/compute/evaluation/implementations/nix-cache/HydraEvaluationNixCache/Profiles.lean#L204-L236
[capture]: ../../packages/compute/evaluation/api/HydraEvaluationApi/Capture.lean#L53-L68
[retention]: ../../packages/compute/worker/implementations/nix-execution/HydraNixExecution/LaunchScope/InputRetention/Managed.lean#L61-L84
[repair]: ../../packages/control/queue/implementations/postgres/HydraQueuePostgres/NamedEvaluationMaterialization/Reconcile.lean#L539-L606
