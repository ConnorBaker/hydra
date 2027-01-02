# PostgreSQL progress and lock-order register

Track a **wait edge**, not just a screenshot. PostgreSQL detects a database lock cycle and aborts a participant (`40P01`). A single waiter, a client waiting for a free connection, or a writer that committed but lost the reply can stay stuck without such an error. A UI label is the last *recorded* observation. None of these tests identifies the cause of a particular production incident.

**Checked 2026-12-30.** The [five upstream diffs and reproduction guide](upstream-postgres/README.md) target [NixOS/hydra `cbe8d62e5`][draft-base]. They are **not installed** in this fork or upstream. No issue or PR filed. The original source links below use [`39e041e29`][upstream]; the relevant queries, callers and schema match the new pin. The comparison used PostgreSQL 17.12 and 18.7 on Linux/aarch64. No diagnosis of an operator's live transfer is implied.

Lean: L1–L7 investigated against [`6a0612919`][before], L1–L3/L7 repairs and L4–L6 observations recorded in [`3474ff389`][first-fix]; L8–L10 against [`c5bde5aaa`][second-parent], changes in [`08e063336`][second-fix]. L11–L13 against `dc3f39c40` are process-local. PostgreSQL 18.7 except for explicitly identified non-PostgreSQL cases. Keep IDs stable; record any issue, submission, reviewed commit, backport, and rerun here.

**2027-01-01 follow-up, parent `56441ee33`:** L5 and L6 operator and recovery controls; L14 claim confirmation. The five legacy patches are unchanged, still addressed to their stated upstream base.

| ID | Owner / target | Observation | Status and next check |
|---|---|---|---|
| R1 | Upstream runner + web | Finished counter vs cancellation | Counter and reverse-order bulk cycles reproduced. Drafts [01][p1] + [05][p5]; upgrade both peers. |
| R2 | Upstream evaluator | Current flags vs ordered finish | Set and clear reproduced. [02][p2] orders each bounded update, not the entire evaluation. |
| R3 | Upstream builder + runner | “Sending inputs” after “Building” | Reordered writes, **no cycle**. [03][p3] guards one live step row. |
| R4 | Upstream runner + evaluator | Finished counter vs repoint | Counter cycle reproduced. [01][p1] orders captured sets; not a remedy for R5. |
| R5 | Upstream runner + evaluator | Late completion after repoint | Both SQL suffixes accept a stale ID. **Open; no patch** pending a reuse policy. |
| R6 | Upstream runner | Pool pressure and error cleanup | [04][p4] narrows checkouts. Listener capacity and machine cleanup remain open. |
| R7 | Upstream web | Joined cancellation overwrites a committed decision | Actual DBIx helper reproduced. [05][p5] retains the outer predicate and returns affected rows. |
| L1 | Lean budget | Setup replay vs admission or schema evolution | `40P01` reproduced; fixed order and regression in this branch. Offline upgrade only. |
| L2 | Lean grouped queue | Enrollment vs expansion | `40P01` reproduced outside the writer fence; bounded cursor refusal and resumable retry in this branch. |
| L3 | Lean SQL clients | Reader assigned to a busy client | Missed deadline reproduced; admission repaired. Not SQL deadlock. |
| L4 | Lean worker | Singleton held by another writer | Ordinary wait demonstrated. Monitor; no general write deadline. |
| L5 | Lean worker | Claim reply lost before local task creation | Protected same-actor prevention and settlement supported. No automatic inference of death. |
| L6 | Lean evaluator | Interrupted input staging after Begin | Permanent occupied, refusal, command failure and replacement tests. Supervision and fencing still open. |
| L7 | Lean grouped queue | Pre-expansion ticket cannot finish | Cutover and stale-plan controls repaired. Cross-database correspondence remains open. |
| L8 | Lean PostgreSQL unit pools | Speculative replay read vs maintenance | `40P01` in **rejected prototypes**. Pool-first. Only eligible `READ COMMITTED` writers skip the generation write/lock on a recorded tag. |
| L9 | Lean SQLite queue | Drained worker after last-unit refusal | Recurrent pending call without a SQL blocker. Explicit, pinned retirement now supported; not automatic failover. |
| L10 | Lean PostgreSQL launch pool | Live grant vs reopening the same pool | Parent `40P01` reproduced on stock tables; bind launch mode **before** tag/index DDL. |
| L11 | Lean process-local gateway | Split jobset edits, pause or restart across replacement | One state transition per edit; bind registration to current pause and retained owner. No SQL involved. |
| L12 | Lean process-local gateway | Repeat cancellation reports a second affected build | Count the actual local status transition. Not physical termination; separate from R7. |
| L13 | Lean local queue view | Pause and priorities sampled before a machine callback, builds afterwards | Sample machines outside the lock, then project all local fields from one state. |
| L14 | Lean launch writers | Wrong occurrence accepted on an injected insertion | Reject substituted or suppressed tuples inside the transaction. Not a stock deadlock. |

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

In the original (no flags) run, both success and failure **UPDATE suffixes** produce one `40P01` in each of R1, R2 and R4, versus a wait and **no** `40P01` in each of six ordered controls. The additional R4 foreign-key control waits without a cycle. The test checks per-ID final states and the trigger counter, not a fixed choice of victim. R2 retries the current-flag SQL after abort; R4 deliberately does not replay an isolated suffix across a changed binding.

### R1 — a trigger is a lock acquisition

[Success][success] and [failure][failure] sort by ID, then update builds one by one. The [finish][finish] and [failure][fail-update] updates change `finished` from 0 to 1. At the end of that statement the [row trigger][counter] updates one `NrBuilds('finished')` row **C** in the same transaction. With unfinished builds **B1** and **B2** sharing work:

1. Completion A updates B1, taking B1 then C.
2. [Cancel][cancel-call] B updates B2, holds B2, waits on C via the [same transition][cancel].
3. A asks for B2. Sorting A’s loop did not prevent `C → B2 → C`.

**[01][p1] and [05][p5].** Before related child writes or finished transitions in a completion transaction, prelock the entire affected set in ascending ID order inside each retry, e.g. `SELECT id … ORDER BY id FOR NO KEY UPDATE` for non-key updates. 01 consumes that selection inside each retry, including failure propagation sources and previous failure. It does not move earlier step finalization into that transaction. A reverse-order [evaluation][eval-cancel] or [admin][admin-cancel] cancellation can still hold B2 and want B1 as the runner takes B1 then B2. Both real helpers reproduced this under the `--web` control. 05 orders cancellation too. With an old runner, the first counter cycle is still possible. [Bulk restart][restart], [priority bump][bump] and deletion remain separate audit targets, not verified fixes.

### R2 — ordered input does not order a bulk update

[Current-flag selection][flags] sorts IDs, but `UPDATE … WHERE id = ANY($2)` takes rows in the executor’s order. A holds B1. B visits B2 then waits on B1. A wants B2. The test inserts 2 before 1, checks heap order and a sequential plan, and supplies **sorted** `[1,2]`. This is a possible plan, not a measured frequency. The [follow-up][followup] is outside ingestion and retries the work.

**[02][p2]** constructs the update's input array from an ordered `FOR NO KEY UPDATE` selection within the **same statement**. An autocommit pre-read would not retain the locks. Both flag directions passed with reversed heap order. An intervening change to the desired value was not written a second time. A separate two-batch control rolled back the second statement: the prefix stayed visible and retry wrote just the suffix. This does not prove atomic replacement across chunks or callers. See [plan costs](upstream-postgres/README.md#costs-and-rebase-checks).

### R4 and R5 — repoint is not just another finish

[Membership][inherit] may inherit a build whose derivation changed. [Repoint][repoint] already prelocks in ID order, inside [the evaluation transaction][ingest]. In R4, A finishes B1, holding C. B locks unfinished B2 and finished B3, then needs C to reset B3. A needs B2. **Both callers can use ascending build IDs and still deadlock.** Failure is especially path-sensitive: a prior [propagated step][step-insert] can take `KEY SHARE` on B2 through its [foreign key][fk]. That blocks the evaluator’s `FOR UPDATE` earlier; adding that insertion to the failure suffix removed this cycle. Do not infer every failure path reaches it.

R5 requires no overlap. Repoint B2 from `a` to `new2`, leaving `finished=0`. A completion captured for `a` can still update by `(id, finished=0)`. The failure suffix did too, even after the draft prelock. A matching-old-path predicate refused both after A→B. This proves a **missing discriminator in the SQL**, not that the full caller committed an incorrect build. Upstream deliberately reuses some equal outputs. Specify whether a result, dependency failure, trace, notification or log may transfer to the new derivation. A path alone cannot distinguish A→B→A or restarts. Both path-guarded suffixes accepted an A→B→A SQL control. [Equal-output inheritance][fod] is intentional for some fixed-output builds; it does not automatically justify transferring failures or notifications.

**R5 remains open.** Combine R1 prelocking with a checked occurrence/binding and explicit treatment of stale or skipped writes. Recompute the eligible set on retry, including downstream notifications, products and metrics. Test repoint-first, completion-first, rollback, repeated paths and actual propagated failures. Keep repoints in ingestion: moving the list into a post-commit in-memory follow-up reopens a crash gap.

### R3 and R6 — symptoms without a database cycle

- **R3.** The [builder][phase] reports an input phase and later building. Wire [`SeningInputs = 2`][wire] maps via [conversion][convert] to [`SendingInputs = 20`][model], rendered as [“Sending inputs”][ui]. The [schema comment][comment] saying 4 is stale. The [RPC][rpc] spawns the update before replying; the [SQL][step] rejects terminal rows but does not order nonterminal writes. `30 → delayed 20` leaves 20 with zero blockers; a late 20 after terminal 0 cannot reopen it. [03][p3] keeps reporting detached. Awaiting an unbounded status write could block the builder. For this producer, nonterminal updates on a single live `(build,stepnr)` advance `1→10→20→30→40→50` with omissions allowed; 35 is reserved for waiting to receive. Reject duplicates and lower phases on that row. A new step number may start low. Reused rows, unguarded peers, missing reports or a future backward transition would require a stronger protocol. This is not evidence of a production transfer hang.
- **R6.** [Dispatch][dispatch] retains a connection while [resolution][resolve] can request another, and [submission][submit] also checks out a connection. [Finalization][finalize] can fail before machine cleanup; [guard cleanup][guard] and the scheduled queue are not the same as a machine’s occupied jobs. [04][p4] defers checkout until after resolution, releases before recursive work, reuses the dispatch client through `Connecting` and drops the reader before [cancellation cleanup][monitor]. A separate diagnostic used the actual SQLx pool and helpers, not full dispatch. With a single available permit, a second checkout was pending. Releasing it on normal and injected SQL-error exits let cleanup reacquire the same backend. A [listener][listener] alone can consume a one-slot pool. Machine cleanup after a finalization error remains a **static lead**, not a demonstrated leak or PostgreSQL cycle.

### R7 — cancelled after completion, or reporting a cancellation that did not happen

`--web` holds the runner’s uncommitted update of B1 and starts the real `cancelBuilds` helper. Once the helper is blocked on the runner, commit. No cycle is needed.

* Single-build and admin calls report the **earlier count** of one even when the guarded update changed zero. Both retain the intervening success or failure. [The controller][cancel-call] treats a count of one as confirmation.
* For [evaluation membership][eval-cancel], DBIx places `finished = 0` **only inside** the ID subquery. The update can reuse that selection after its wait. Both a committed success (`0`) and a committed failure (`1`) became cancelled (`4`). `NrBuilds` still agreed: the row was finished throughout. Counting finished builds cannot detect this.
* [05][p5] selects through the original resultset, locks the selected builds in ascending order and also checks `finished = 0` on the update itself. All six cases retained the decision and reported zero. This is the count for **one execution**, not a durable receipt after reply loss. Membership is a statement snapshot, not an occurrence fence.

### Rebase checklist

Keep the historical [evaluation retry][eval-retry], [shorter current-flag transactions][flags-history], [runner retries][retry-history] and [ordering][order-history] in view. [Rust evaluator retry][eval-rust], [atomic repoint][repoint-history] and [batched flags][batch-history] changed the boundaries. The [shared retry helper][retry] handles `40P01` and `40001` for up to ten attempts; it does not remove a cycle or cover an unobserved commit. Re-run against the full schema, not a trigger-disabled fixture. Track the upstream reviews alongside [the previous diff](upstream-39e041e29.md).

## Lean / fork patch and regression register

These are different adapters and schemas. See [Verification](../manual/HydraDocs/Verification.lean) for the aggregate check. In `checks.aarch64-linux.lean-laws.shards`, use [postgres-core](../../lean-tests/default.nix#L700) for L1–L5 and L7, [postgres-named](../../lean-tests/default.nix#L241-L243) for launch recovery (L8/L10), [control-sqlite](../../lean-tests/default.nix#L565) for L9 and [core](../../lean-tests/default.nix#L398-L404) for L6. L14 checks the [generic launch](../../lean-tests/default.nix#L242-L243), [supervisor](../../lean-tests/default.nix#L916-L917) and [activation reset](../../lean-tests/default.nix#L955) paths. These interleavings do not prove global deadlock freedom.

### L1 — group budget row before grants DDL

On the parent, replaying [`provisionPool`][budget] took a grants-table `ShareLock` for `CREATE INDEX IF NOT EXISTS` before the singleton `group_evaluation_pool` row. Even when the indexes existed, `acquireHold` held the row first and needed `RowExclusiveLock` for a fresh insert. On an old schema, `enrollLane` needed `AccessExclusiveLock` to add `stage_tokens` after the row. Both controlled overlaps returned `40P01` with replay holding `ShareLock`.

Keep the transaction-scoped schema advisory lock; create/seed the pool, lock and validate its row, **then** take dependent DDL locks. [SharedGroupEvaluationBudget](../../lean-tests/gateways/SharedGroupEvaluationBudget.lean) gates replay behind admission, enrollment and drained upgrade, rejects premature DDL locks, checks persisted accounting and tests standalone upgrade too. The fixed order adds a setup statement, not a per-grant retry. Do not run mixed-version writers or simultaneous upgrades. [Lease revocation][veto] uses a lane `NOWAIT` veto and independent readback before relinquishing a managed lease; do not nest those transactions.

### L2 — cursor versus managed pool

[Enrollment][enrollment] takes the [registration cursor](../../packages/control/queue/implementations/postgres/HydraQueuePostgres/RegistrationAdmission.lean#L57-L63) `FOR SHARE` → caller scope → managed pool → allocator → binding. [Expansion][expansion] takes pool → fleet → held/registration cursor. In a separate lane transaction: evaluator pool → report policy → trigger cursor. Holding the caller scope let an enrolling session take the registration cursor and wait. Expansion took the pool and waited on the cursor. Releasing the scope completed the cycle on the parent (`40P01`). This deliberately violates the required writer fence.

Cursor acquisition now uses `NOWAIT`. [GroupExpansion](../../lean-tests/control/GroupExpansion.lean) requires `55P03` and the right busy relation for each cursor. **Only the registration cycle was demonstrated.** A destination conflict rolls back that transaction. A later lane conflict can leave the destination and earlier lanes committed. Keep writers fenced, restore access, and retry the identical plan. No second epoch advance. Table locks and unrelated waits are not bounded by row `NOWAIT`.

### L3 — client capacity, not backend locks

The old ninth pooled reader was assigned to a particular busy connection. An absolute read deadline could expire unnoticed even if another reader returned. [SlotTracker][tracker] now checks out any idle slot, with a condition variable for ordinary calls and capped caller-side backoff outside the mutex for [expiring reads][read]. Timed checkout creates no background request. An asynchronous timer alone needed a regular Lean worker that could itself be blocked. [PostgresFfi](../../lean-tests/substrates/PostgresFfi.lean) holds eight readers, checks writer independence, expiry before release and reuse of just the released backend. No fairness or hard wall-clock guarantee; ordinary writers, CLI, DNS, shutdown and external services have separate progress requirements.

### L4 and L5 — waiting for a writer versus losing its reply

[Worker Start][start] runs optional preflight outside its mutex, between the pending check and the guarded start. A [managed claim][claim] then uses the [pool guard][pool], generation, slot and occurrence before launching the task. The mutex spans SQL: a nonresponding writer can stall unrelated worker calls. No reverse edge from SQL to this mutex is established.

[ManagedClaimWait](../../lean-tests/control/ManagedClaimWait.lean) distinguishes the following cases:

- L4: a configured lock timeout gives `55P03`, no claim, no launch. Without that timeout the named writer waits on the exact blocker while controller reads succeed. After blocker commit the **same call** runs once; its duplicate observes existing work. A join permits retirement and release.
- L5: mask a fresh claim reply **after commit**, before the worker receives it. The fixture rechecks that the **two L4 backend PIDs** are idle, not that every writer is idle or that L5 independently identified the committing PID. There were zero action callbacks for that occurrence (preflight can repeat), yet live retry and reopening the worker cannot spend that claim. A sweep returns busy and another request cannot take its capacity. That is deliberate exclusion, not a safe automatic recovery. Preserve the exact occurrence; require permanent prevention before entry, independent join or the supported, properly fenced replacement and termination evidence. Do not make a timeout a negative acknowledgment. The fixture simulates claim reply loss and reopening, not host failure. Compare [missing Start reply after launch](../../lean-tests/control/ManagedWarmStart.lean#L99-L135) and [evidenced replacement](../../lean-tests/control/ManagedWarmGroup.lean#L323-L346).

- L5 follow-up, **explicit retirement, same admitted actor and protected filesystem**. The fixture reopens the supervisor and revokes the exact dispatch. Its journal is now retired but settlement stays busy. The boundary permanently prevents that occurrence from entering; only after recording this evidence does the ordinary supervisor return the unit. A separate grant simulates the opposite ordering with two real calls: read permission before revocation, then attempt entry on the file boundary after revocation. This is not a resumed claim or a suspended Nix executor. The supervisor without a local task cannot settle until the whole action joins. In each case another grant can subsequently take the unit, a second settlement at that same worker returns no additional unit and the original generation remains logically pending. This is **not** permission to resume an old claim, infer termination from silence, bypass a terminal-decision policy or assume exclusion across independent filesystems. No automatic recovery is established.

**L5 operator, parent `56441ee33`.** [Exact prevention](../../services/managed-warm-worker-postgres/HydraManagedWarmWorkerPostgresMain.lean) is limited to the original, admitted, persistent supervisor. See [operation and exclusions](../manual/HydraDocs/Deployment/Queue.lean#L126). A write can commit without a reply at prevention, retirement, quiescence or release. Replay checks the original actor, entire dispatch, physical decision and original hold, never just a zero update count or the current winner. A stale actor must not spend another supervisor’s authority. After quiet but before release the gate can change: the same-directory admitted supervisor can reconcile the retained evidence. An independent filesystem or a lost decision record is not covered. No automatic inference of death or authorization to kill a running producer.

### L6 and L7 — recovery cuts

- L6: [evaluation staging][stage] runs **after** a fresh [Begin][capture]. An exploratory local SQLite experiment with a gated fake copy returned a sealed rejection on reported error. Killing capture during copy instead retained an unsealed zero-report attempt. Restart with the original token returned `existing` without a second copy; prelaunch was occupied. This was not an actual Nix transfer or SQL deadlock. The Linux `core` shard now runs [StagingRecovery](../../lean-tests/gateways/StagingRecovery.lean) with a [gated provider](../../lean-tests/gateways/StagingRecovery.py). A live copy and an interrupted capture have the same protected open prefix. Waiting or replay cannot launch again. Without headroom a distinct replacement is refused; with headroom it can succeed while the old hold remains. A late staging refusal settles only the predecessor. The same exit status from the producer is not a staging refusal and supplies no join. The automatic grouped routing profile separately retains Start refusal as a failover input; ordinary waiting is not a health probe. Separately, [worker input retention][retention] is preflight, not a transaction spanning the transfer. Inspect the two lifecycles separately. See [operator recovery](../manual/HydraDocs/Deployment/Queue.lean) and `journal-batch-overlap`.
- L7: [EvaluatorOutageProgress](../../lean-tests/gateways/EvaluatorOutageProgress.lean) covers four pending winners across expansion, including an unticketed transfer, an open ticket and an already delivered child. Request 21 becomes terminal **after** expansion; the fixture then withholds migration evidence and tests a changed frontier. Validate every supplied lane before the first mutation. Only an exact source fleet may create a migration; replay requires its exact retained plan. [Repair][repair] checks the live policy, recorded alternatives, frozen prefix and ticket before delivering the original child. [Terminal release](../../packages/control/queue/implementations/postgres/HydraQueuePostgres/NamedEvaluationMaterialization/Reconcile.lean#L732-L761) follows that check. An accepted ticket survives cancellation. Missing migration evidence or a wrong prefix cannot justify releasing a ticketed winner. Preflight is not a fence or a proof the operator supplied all lanes. Current and historical zero-frontier commands must check the replacement binding. A replayed reservation is not a new launch; a changed operation or token must fail. History lookup stops after 64 completed predecessor edges. Keep the [open recovery contracts](recovery-contracts.md) visible.

### L8 — a read before the pool lock can invert maintenance order

2026-12-30, PostgreSQL 18.7, relative to `c5bde5aaa`. **Not a deadlock observed in the parent or a production diagnosis.** The [early-replay experiment](observation-boundaries.md#1-best-coordination-candidate-return-a-recorded-unit-slot-answer-before-capacity-arbitration) saved four nested SQL statements on a hit, but that count omitted locks retained on a miss. Two tests on disposable unit pools (`READ COMMITTED`, same registration and one slot):

1. Session A takes `ACCESS EXCLUSIVE` on `slot_pool`. Session B replays a tagged call. The grants-first prototype holds `AccessShareLock` on `recoverable_grants` and `slot_grants` while waiting on A. Confirm the edge with `pg_blocking_pids` and `pg_locks`; A requests `ACCESS EXCLUSIVE` on `slot_grants` → `40P01`. Starting A on `slot_grants` and requesting `recoverable_grants` gives the other inversion. Pool-first SQL avoids these particular edges on the tested engine; text order is not a general ordering guarantee.
2. Even a pool-first join fails on a **miss**. A takes `EXCLUSIVE` on `slot_pool` (or locks its singleton row). B's plain join succeeds with no result but holds access-share locks until commit. B then needs the stronger pool lock, waits on A, and A's `ACCESS EXCLUSIVE` on `slot_grants` closes the cycle. A speculative subtransaction with rollback on absence passed these schedules but adds work and exception paths to fresh calls.

[Chosen code](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Reserved.lean#L59): retain the original pool row lock **before** testing the tag, even for replay. For a recorded tag the protected `READ COMMITTED` writer may skip the generation lock. [Permission and row-security checks](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Reserved.lean#L66-L80) retain the original path if access is incomplete, filtering is active on the skipped tables, or isolation is stronger. Under the same barriers the parent and this variant allowed A to take the next relation `NOWAIT`; a fresh miss waited with no tag-table lock. [Permanent regression](../../lean-tests/compute/PostgresLaunchRecovery.lean#L84-L155): two fresh contenders must be waiting at the pool when A locks the tag table, then exactly one wins. Replaying each winner must take neither `RowShareLock` nor `RowExclusiveLock` on `recoverable_requests`. A separate preceding reserve can still wait there. Keep schema changes and privilege maintenance outside live writer traffic. This does not prove global deadlock freedom.

### L9 — no eligible *call* despite an eligible alternative

[Reproduction and controls](../../lean-tests/gateways/NamedProposalRetirement.lean): C takes the last unit between selection and preparation of A. A's reservation is refused, not a recorded rejection. Release C, drain A, leave B eligible for the same generation. The caller preparation still blocks B in later sweeps. No SQL lock has to be held. In the [original experiment](observation-boundaries.md#L65), restoring **A** settled A. In the regression, retiring A and restoring **B** let B win ([steps](../../lean-tests/gateways/NamedProposalRetirement.lean#L205-L215)). Use the [exact retirement procedure](../manual/HydraDocs/Deployment/Queue.lean#L24) when authorized. Protect the registration origin, activation and one writable grant history. Never delete a preparation, clear a hold or infer that an unanswered writer cannot commit.

### L10 — launch-store reopen vs a fresh unit grant

PostgreSQL 18.7, 2026-12-30, [parent `c5bde5aaa`](https://github.com/ConnorBaker/hydra/commit/c5bde5aaa8b426bc448d0f76707c2df1098610bc). This is **not L8**: it used the shipping [launch opener](https://github.com/ConnorBaker/hydra/blob/c5bde5aaa8b426bc448d0f76707c2df1098610bc/packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Launch.lean#L375-L380) and a normal grant. No injected trigger, database-policy change, or intentional out-of-order writer is needed. No link to a specific incident or to the upstream Rust implementation has been established.

1. Initialize `hydra_reserved_launch_completion` with one slot, one pending generation and the ordinary fixed launch authority. Hold the generation row `FOR UPDATE` in a third transaction to expose the interleaving. Run `reserve_slot_grant` for a fresh first call. Observe the grant waiting on the generation after taking the pool lock.
2. Reopen the same pool with `RecoveryPostgres.openWith`. In the parent, `CREATE INDEX IF NOT EXISTS slot_grants_held` retained a `ShareLock` on `slot_grants`, **even with the index present**. The later `ALTER TABLE slot_pool ADD COLUMN IF NOT EXISTS …` waited for `AccessExclusiveLock` behind the grant’s `RowShareLock`. The provisioning advisory lock only serializes other installers.
3. Release the generation. The grant's insert needs `RowExclusiveLock` on `slot_grants`. `pg_blocking_pids` showed both directions and PostgreSQL chose a `40P01` victim. Both the existing-index and dropped-index controls reproduced it. The holding generation transaction is gone before the cycle forms.

[Fix](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Reserved.lean#L18): include the launch-mode binding after creating the singleton table, **before** the dependent tag table, index and triggers. Keep all setup in the same schema-serialized transaction. Repeating both schedules, the opener waited without the tag lock, both calls committed and exact replay left one charge. [Regression](../../lean-tests/compute/PostgresLaunchRecovery.lean#L84-L155): block the pool, observe both competing grants and the real reopen waiting there, require immediate exclusive access to the tag table, then release and check successful reopening and one winner. Upgrade all openers together. Old binaries can still take the bad order and reinstall old functions. No claim of global deadlock freedom or safe live schema migration.

### L11 and L12 — local state, not database incidents

[Parent `dc3f39c40`](https://github.com/ConnorBaker/hydra/commit/dc3f39c40bab6116be8ebb65212924229bb8c3a2), process-local jobset service. Neither an SQL cycle nor evidence about a production stall.

* **L11.** Two edits can commit runtime settings A then B and publish metadata B then A. A clone can likewise copy two versions. Even sequential delete/recreate leaked the old evaluated names. A native control yielded immediately after the first mutex release of a public request. A build restart checked the run, then another caller deleted and recreated its jobset (or project); restart launched the replacement. Separately, an unforced trigger sampled “not paused” for an absent name, then launched a scope first created **after** pause. The [local service](../../packages/gateways/web/implementations/local/HydraWebLocal/Jobsets.lean) now keeps one live configuration and report roster per slot. The same cuts refuse a crossed restart and do not launch the absent name. An edit in place still permits restart with the current settings. Separate reads can straddle an edit; the policy does not stop earlier launches.
* **L12.** Cancel an active build twice while the worker is held. Its status changed once but the parent reported `affected = 1` twice. The [local control regression](../../lean-tests/gateways/ScopedJobsetService.lean) requires 1 then 0 and checks the late result does not resurrect a cancelled build. The [HTTP fixture](../../lean-tests/gateways/JobsetGateway.lean) requires 200 with zero affected on an already successful build. These counts report local decisions, not task delivery, physical stop or resource release.

### L13 — a queue view that never existed

The local `globalQueue` read retained the old pause flag and priorities while waiting for a machine sample. Pause, then force the first run while that sample is pending: the read reported **unpaused with run 1**, although run 1 appeared only after pause. This also reproduced after unifying the jobset directory. A mutex shared by writers does not by itself join two reads.

[Local operations](../../packages/gateways/web/implementations/local/HydraWebLocal/Jobsets.lean) now sample machines without holding the state lock, then read the directory and its administrative state together. The [regression](../../lean-tests/gateways/ScopedJobsetService.lean) suspends the machine callback through an ordinary or forced start and a priority change. It checks one provider call, the resulting entry, priority and pause reason. Worker load remains a separate observation. Neither remote catalog reads nor separate queries acquire a common snapshot.

### L14 — returned actor did not identify the inserted occurrence

**Fault injection, not a stock-schema deadlock or production incident.** On `56441ee33`, a disposable PostgreSQL `BEFORE INSERT` trigger that changed only `occurrence` caused both the [warm writer][claim] and the [generic launch function](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Launch.lean) to return a fresh permission for the requested occurrence while storing another. Reproduced through libpq and psql. The warm UID and generic `FOUND` checks did not distinguish the rows.

The shared insertion now checks `RETURNING` against the approved key, canonical assignment, state, boundary, occurrence, absent quiet evidence and (for warm claims) actor. A mismatch or an eligible suppressed insertion with no retained key aborts before a fresh reply. Preserve pool → generation → slot ordering on the warm path; no transaction spans worker execution. [Warm regression](../../lean-tests/control/ManagedClaimWait.lean), [activation reset](../../lean-tests/control/HostGroupFencedActivation.lean), [status and evidence](../../lean-tests/compute/PostgresLaunchRecovery.lean). A consumed permission remains spent, not reissued. Arbitrary additional or deferred trigger effects are not verified.

Keep writers fenced while upgrading. Replace warm clients together. The generic status and managed named provisioners install the new function when run. Do **not** use the generic installer on a warm fleet. Existing managed evidence pools only check the function signature, not its body; reopening one is **not** an upgrade. Require independent verification of the installed function before relying on the check. Do not modify data to force a fresh claim, upgrade live, or assume custom triggers, restricted columns and filtered histories are equivalent.

### Fixture lifetime — a separate, unattributed interpreter fault

In the ARM Linux `postgres-core` guest, Lean 4.37.1 printed the last `HostGroupElection` assertion and exited by signal 11 before the next test. The print precedes PostgreSQL pool cleanup. No core was retained. Six isolated runs and four under a debugger passed on the two packages tested. This is not a database deadlock or evidence of a particular production fault.

One instrumented run against `dc3f39c40` found two unfinished listener tasks just before pool cleanup. All observed connection handlers had already completed. The same fixture with explicit joins passed, which does **not** identify the cause of the signal. Cancellation merely requests cooperation. The [finite loopback helper](../../packages/control/test-support/HydraTestSupport/Net.lean) now closes the listener, joins the acceptor and only then joins every accepted handler in `HostGroupElection`, `HostGroupFencedActivation` and `PrejoinCrossVersionReplay`. Clients must disconnect and handlers must terminate; this is not an unbounded server or a guarantee about all runtime tasks. Preserve failure logs and obtain a faulting-thread trace if the signal recurs.

[draft-base]: https://github.com/NixOS/hydra/tree/cbe8d62e55e0075b50e710b504bab70e9ebc825a
[first-fix]: https://github.com/ConnorBaker/hydra/commit/3474ff3891372a5967c8906f34f722e16f546544
[second-parent]: https://github.com/ConnorBaker/hydra/commit/c5bde5aaa8b426bc448d0f76707c2df1098610bc
[second-fix]: https://github.com/ConnorBaker/hydra/commit/08e063336ffcc8efcdc5af5af2ddf753cf3ad8e6
[p1]: upstream-postgres/01-finish.patch
[p2]: upstream-postgres/02-current.patch
[p3]: upstream-postgres/03-phase.patch
[p4]: upstream-postgres/04-pool.patch
[p5]: upstream-postgres/05-cancel.patch
[eval-cancel]: https://github.com/NixOS/hydra/blob/cbe8d62e55e0075b50e710b504bab70e9ebc825a/subprojects/hydra/lib/Hydra/Controller/JobsetEval.pm#L122-L127
[admin-cancel]: https://github.com/NixOS/hydra/blob/cbe8d62e55e0075b50e710b504bab70e9ebc825a/subprojects/hydra/lib/Hydra/Controller/Admin.pm#L35-L40
[restart]: https://github.com/NixOS/hydra/blob/cbe8d62e55e0075b50e710b504bab70e9ebc825a/subprojects/hydra/lib/Hydra/Helper/Nix.pm#L542-L576
[bump]: https://github.com/NixOS/hydra/blob/cbe8d62e55e0075b50e710b504bab70e9ebc825a/subprojects/hydra/lib/Hydra/Controller/JobsetEval.pm#L153-L161
[fod]: https://github.com/NixOS/hydra/blob/cbe8d62e55e0075b50e710b504bab70e9ebc825a/subprojects/hydra-tests/evaluator/evaluate-fod-repoint.t#L13-L24
[monitor]: https://github.com/NixOS/hydra/blob/cbe8d62e55e0075b50e710b504bab70e9ebc825a/subprojects/hydra-queue-runner/src/state/mod.rs#L1368-L1396
[listener]: https://github.com/NixOS/hydra/blob/cbe8d62e55e0075b50e710b504bab70e9ebc825a/subprojects/crates/db/src/lib.rs#L102-L112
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
[start]: ../../packages/compute/worker/core/HydraWorker/ExecutionAuthority/Core.lean#L277-L314
[claim]: ../../packages/control/elasticity/implementations/postgres/HydraElasticityPostgres/Managed.lean#L172-L217
[pool]: ../../packages/control/elasticity/implementations/postgres/HydraElasticityPostgres/WarmPool.lean#L125-L190
[stage]: ../../packages/compute/evaluation/implementations/nix-cache/HydraEvaluationNixCache/Profiles.lean#L53-L98
[capture]: ../../packages/compute/evaluation/api/HydraEvaluationApi/Capture.lean#L53-L68
[retention]: ../../packages/compute/worker/implementations/nix-execution/HydraNixExecution/LaunchScope/InputRetention/Managed.lean#L61-L84
[repair]: ../../packages/control/queue/implementations/postgres/HydraQueuePostgres/NamedEvaluationMaterialization/Reconcile.lean#L539-L606
