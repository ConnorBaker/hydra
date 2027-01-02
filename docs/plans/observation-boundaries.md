# What must agree, and what can disappear?

Research against [`3474ff389`](https://github.com/ConnorBaker/hydra/commit/3474ff3891372a5967c8906f34f722e16f546544). **Historical baseline; no runtime change in the original study.** The examples below distinguish a proof about existing Lean definitions, an observed execution, and a candidate for an adapter. The [incident register](postgres-progress.md) tracks the separate PostgreSQL repairs and upstream work.

**Decision:** Keep outstanding work, admissible evidence and jointly permitted allocations in the policy. Specify an eventual answer only for a caller to whom we promise one. Do not add a global acquisition order, a lock language or a particular fairness algorithm to the meaning of a build. A provider can use locks, optimistic comparison, a single owner, or disjoint spending rights. It must establish that its *combined effects and replies* implement the policy. A caller may care that a deadline was missed without caring which connection was busy.

## Implementation follow-up (2026-12-30, parent `c5bde5aaa`)

* **Outstanding work.** The caller retains a prepared call until it learns a decision. The generation can still be served by a different admissible operation after **explicit** permanent retirement wins. The [named SQLite queue](../manual/HydraDocs/Deployment/Queue.lean#L24) now supports this intervention. No automatic withdrawal on route failure, refusal, timeout or a read returning nothing. Retiring a preparation neither cancels a job nor releases an assignment. [Regression](../../lean-tests/gateways/NamedProposalRetirement.lean) includes a rival taking the last unit, the recurring stall, exact versus missing permission, both priority orders, restart and off-page recovery.
* **Recorded history.** Adopted the weaker [locked tag shortcut](postgres-progress.md#l8--a-read-before-the-pool-lock-can-invert-maintenance-order), **not** the 5→1 prototype below. After writer admission, the pool lock and positive slot tag, the protected `READ COMMITTED` writer reads the immutable classification directly. Full access to the skipped operations is checked; active filtering or partial privileges on the skipped relations, or stronger isolation, select the original path. The first experimental permission check differed for restricted writers (request INSERT, request UPDATE, nested EXECUTE, filtered pool). Test the full caller path and reject those differences. At 32 tagged replays, nested SQL statements per call were **5→3**, explicit `FOR UPDATE` queries **2→1**. Fresh win **13→13**, capacity refusal **3→3**. Privilege tests add work. Neither network trips nor asymptotic costs change. No live DDL/ACL changes, arbitrary triggers or lost history are supported.
* **Exact confirmation.** Basic and assignment-guarded PostgreSQL resolution now share the locked implementation and require one matching `RETURNING` tuple. [Mutation controls](../../lean-tests/compute/PostgresRecoverableResolution.lean) cover suppression and changes to identity, assignment and decision. No update-first fallback. For a first commit, [the sequential law](../../packages/storage/authority/laws/HydraAuthorityLaws/Execution/GrantRecovery.lean#L69) requires the exact target **and** preservation of all other keys. The adapter checks the target; the provider still owes the frame, truthful execution and durable commit.

The original measurements and counterexamples below refer to the original revision. The pointer, budget and fleet candidates remain experiments.

## The test for removing a distinction

At the same input and policy, can two proposed representations produce different answers, including after a later operation? Ask for the smallest distinguishing continuation. Include what **other** callers can see together. Account for outstanding effects even if their replies were lost. If the contract permits several choices, substitution need not reproduce a particular interleaving; it must still meet any promised service and failure isolation. In particular:

| Caller | Must retain | Does not prescribe |
|---|---|---|
| Jobset submitter | Scope, trigger identity, exact submission, original invocation and launch binding. Same token with changed force conflicts. | Advisory lock, sequence, database location, or a successful worker start before replying. |
| Completion reader | Decision at the requested generation. | Which assignment currently owns the right to decide. |
| Worker / submitter retrying a grant | Exact comparison and receipt including refusals, **separate** current dispatch and current claimant/assignment checks. | A mutable winner column, or reacquiring capacity just to read history. |
| Capacity owner | Joint fit under shared limits and lane caps; retained physical holds including superseded attempts; justified release. | One global writer for independent pools, or a lock for each dimension. |
| Subscriber | The exact occurrence, inputs and acceptable release or receiver evidence when promised. | Permanent availability from a successful build, or one total order on unrelated notifications. |

The [gateway](../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Durable.lean#L276) checks an old submission **before** fresh input resolution. A changed configuration must not reinterpret it. Two preceding misses can race, so the [registry](../../packages/control/registry/implementations/storage-postgres/HydraRegistryPostgres/JobsetRunRegistry.lean#L39) still compares at insertion. With an exclusive last-seen cursor, merely allocating distinct IDs is insufficient: `10` allocated, `11` committed and scanned, then `10` committed can lose work. Order publication for the affected scan or change the cursor protocol. The particular PostgreSQL advisory lock is not the requirement.

### Two projections that determine ordinary completion state

**Proved in the [runnable appendix](#runnable-lean-appendix).** For two ordinary `GrantRecovery.State` values reachable from empty by finite legal steps, these observations at one cut determine the *whole* state:

1. Public status for every `(request, generation)`.
2. `lookupGrantReceipt` for every `(key, operation, exact request)`.

The second is the joint view of all possible exact calls, not what one credential may learn. It determines the records by testing each stored request. At a key the winner is exactly the operation with greatest **successful numeric assignment**, not greatest operation ID. The existing `grant_history` lemma gives the upper bound and stamp uniqueness; `assigned_iff` and the linked-state invariant give attainment, including after a terminal decision. Thus the records determine `latest` and the assignment, and the assignment plus status reconstruct the authority entry. This is not a claim that a table layout is minimal. It says nothing about arbitrary damaged rows, live slot ownership, publication or a series of inconsistent snapshots.

Neither view alone works. Empty and reserved-but-unassigned have no receipts but different statuses. An unreserved comparison can leave the public status `unknown` while recording a rejection. Reserve next: the original request replays rejection in one history and obtains assignment zero in the other. See [the transition](../../packages/storage/completion/api/HydraCompletionApi/GrantRecovery.lean#L187) and [the decoded projection](../../packages/storage/completion/laws/HydraCompletionLaws/RecoverableRows.lean#L33).

### What commutes

* Resolving distinct keys in the [plain history](../../packages/storage/completion/api/HydraCompletionApi/Completion.lean#L122) commutes in final state **and per-caller replies**. The local proof uses `Function.update_comm` and the unaffected key. Two identical resolutions of the same pending key give the same final state, but exchanging the callers exchanges `committed` and `alreadyCommitted`. State equality alone would miss this. A read between two updates may also distinguish orders.
* [Settlement and resolution](../../packages/storage/completion/laws/HydraCompletionLaws/Execution/ReservedEvidence.lean#L63) commute **after** physical settlement has been independently justified. This does not permit a claimant to spend or retire a slot earlier. A decision is not a join.
* A recorded [grant comparison survives legal extensions](../../packages/storage/authority/laws/HydraAuthorityLaws/Execution/GrantRecovery.lean#L228). Its current dispatch, capacity availability, writer authority and an empty lookup do not. Capacity refusal leaves the operation fresh; comparison rejection binds it permanently. A local pending submission can coexist with a committed remote receipt.
* Distinct allocation identities do not make grants independent. [Two individually valid claims](../../packages/storage/completion/api/HydraCompletionApi/Capacity.lean#L50) can overspend one unit together. Even disjoint resource names can compete for the same [lane count](../../packages/control/queue/core/HydraQueue/GroupEvaluationBudget.lean#L226). With disjoint rights, locally independent grants are possible, but stranded spare rights change refusal or waiting behavior. Borrowing or revoking rights needs its own evidence. During an atomic swap, predecessor and successor can share a componentwise maximum; ordinary simultaneous grants cannot assume that discount.

## Service: what rules out doing nothing?

[Registration](../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Durable.lean#L417) reports a durable invocation, not a successful wake, a grant or execution. It discards the wake callback's Boolean; that does not imply that a callback which never returns cannot block the reply. [Scheduled observations](../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Remote/Scheduled.lean#L171) distinguish waiting, assignment without confirmed execution, and terminal evidence.

[Finite refinement](../../packages/storage/authority/laws/HydraAuthorityLaws/Execution/Service.lean#L26) projects each permitted history, **then** takes prefixes. For a nonempty observer family an implementation showing only `[]` to each observer passes exactly when the fixed input has an admitted history (appendix). This is not the same as the empty set of traces, which satisfies inclusion vacuously. One admitted history must explain every cut of a given trace; different traces or observers need not share a witness. Use a joint observer for joint guarantees.

[Finite trace equality can hide a blocked request](../../packages/substrates/protocol/sessions/HydraSessions/Progress.lean#L59). Two smaller controls using [the existing connection operator](../../packages/foundation/semantics/HydraSemantics/BackendSubstitution.lean#L23) sharpen the boundary:

* A server whose only transition emits `true` and a client whose only transition receives `false` are individually enabled; their product is terminal. Matching projected protocols should exclude this mismatch. This is not an allegation about a deployed pair.
* A compatible client with an additional local loop can perform local events forever. The joint answer is enabled at every step, but the infinite run never takes it. That run is maximal, **not fair for this answer**. Component progress does not supply the missing premise for the connection.

[The response theorem](../../packages/storage/completion/laws/HydraCompletionLaws/Execution/BackendSubstitution/Refinement.lean#L79) needs pending states to remain enabled. Every miss must retain the obligation and not increase rank; a miss at its own opportunity must decrease rank. Recurring opportunities then suffice on an infinite run. The rank is proof machinery, not a field of a user's request. `Match.omega` alone can match an infinite private loop.

### A reachable per-generation stall without a database wait

**Executed** with the actual named SQLite queue and inline planner, both SQLite transports, synthetic jobs and an in-memory directory with the configured identity (not an independently pinned registration source). No worker launch. Reproduction recipe: use [the directory fixture](../../lean-tests/gateways/ExecutorDirectory.lean#L23) with one `build` unit, no paging, a rival job first in inventory and a second job with placements A and B. Neither the planner nor the pending rows are replaced.

1. Initially A and B are routable; rival C is not. The planner selects A. In the post-validation comparison callback, enable C and run a second real sweep. C wins the unit before A is prepared. Return the incumbent plan unchanged. The original pass prepares A and reports capacity refusal, **not** a durable rejected comparison.
2. Resolve and release C in the fixture. Drain A, keep B routable. Reopen for three passes. Each sees no receipt, defers A by policy and sends **zero ready requests** to the planner. The registered alternatives still include B. The authority remains pending without assignment, no dispatch, no holds, one free unit. Another generation gets service on B. Release it; the original generation repeats the same result. Restoring A settles the original operation. A control draining A **before** preparation instead allows B to win after the rival releases.
3. Why it can repeat: [the caller stays pending](../../packages/storage/authority/core/HydraAuthority/GrantProposal.lean#L103); [retry and exclusion](../../packages/control/admission/core/HydraAdmission/AdmissionLoop.lean#L107) use the original call and the generation key respectively. [Live offers](../../packages/control/admission/core/HydraAdmission/LiveAdmission.lean#L118) also skip pending generations. Named SQLite [rejects the unit withdrawal mode](../../packages/control/queue/implementations/sqlite/HydraQueueSQLite/DurableQueue/Config.lean#L51). Holding these inputs fixed, without delayed commits or another intervention, nothing in that pass clears A. Finite tests are not a proof of an infinite deployed run.

**Question at the original revision:** does the promise follow the exact prepared call, or the eligible generation across alternatives? For the latter, account for A’s outstanding call and rule out unauthorized late effects. If A must no longer win, [retiring it before reoffering B](../../packages/storage/authority/core/HydraAuthority/ProposalRetirement.lean#L336) is one sufficient discipline when retirement wins and the other guards hold. A missing receipt, timeout or deletion of the pending row does not establish retirement. If policy still permits either winner, [the assignment comparison](../../packages/storage/completion/api/HydraCompletionApi/AuthorizedCompletion.lean#L104) already prevents two first grants with expectation `none` in one history. A racing design would still have to preserve both callers’ evidence, settlement and progress if A wins. Neither alternative is a demonstrated failover guarantee for this named queue.

### Who owes each premise?

Start at a real [live reason](../../packages/storage/authority/laws/HydraAuthorityLaws/Execution/StandingObligation.lean#L119): active subscriber, occurred and unpaid exact occurrence, window open and not expired, support for this work. Not expired is not enough: at time 0 a reason open on `[1,2)` is not live. If continued service is promised, check each maximal connected history from that point until an evidenced policy departure or the *matching* promised event. Never infer fulfillment from mere refusal or another caller's progress.

* Policy selects supported occurrences, departure rules, possible failures, admissible input/evidence and the promised event (registration, grant, decision, usable artifact or delivery). A caller may explicitly choose a weaker promise.
* Hydra owes enrollment, exact identity through retries and transfer, fair inclusion of the promised class, preparation or justified retirement, and not losing the obligation while other work proceeds. A pagination proof needs positive advances on nonempty remainders. Do not assume a winning visit, repeated successful polls or a reachable worker as substitutes for these proofs.
* The environment supplies only the promised opportunities: e.g. periods of available compatible capacity, an accessible protected authority, transport or store responses under specified failures. Prove how Hydra uses them. If Hydra runs the scaler or retry loop, it cannot simply externalize that algorithm's duties.
* [The conditional scheduler theorem](../../packages/control/system-laws/HydraSystemLaws/Queue/DurableQueue/HeldService.lean#L274) does not link its policy `work`, selected occurrence, registration watch and candidate `reqWork`. Its nonexpired branch yields observed grant, pending dispatch and a hold under supplied service and preparation hypotheses, not execution. [The bounded result](../../packages/storage/authority/laws/HydraAuthorityLaws/Execution/SchedulerProgress.lean#L173) starts with a pending fresh call on a trace following the retry protocol. These are useful component results, not unconditional liveness. The [recovery obligations](recovery-contracts.md) remain open.

## What actually got smaller in the experiments?

Linux/aarch64, Lean 4.37.1, PostgreSQL 18.7, SQLite 3.54.1. **These are isolated experiments, not installed patches.** No timing comparisons. For the PostgreSQL function comparisons use the actual rendered [store](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Store.lean) and [unit reservation](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Reserved.lean) schema on a fresh disposable primary. Run one comparison at a time under `READ COMMITTED`. Synchronize waiters by observing the blocker with `pg_blocking_pids` before committing or rolling back the holder. Count nested statement calls with [`pg_stat_statements.track = all`](https://www.postgresql.org/docs/18/pgstatstatements.html), not network round trips, total work, or the cost of the containing service. Keep the original negative controls.

### 1. Best coordination candidate: return a recorded unit-slot answer before capacity arbitration

Inside `reserve_slot_grant`, **after** route and installation admission, first look for an existing comparison by request, generation and operation, joined to its slot tag (including released tags) and the singleton pool. Return [the existing exact classifier](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Store.lean#L81) on a hit. A claimant mismatch is not a descriptor conflict. A miss must enter the **entire original path**, including the recheck after acquiring the pool row. Do not return a historical answer from another installation or use it to launch a worker. Compare [the pure transition](../../packages/storage/completion/api/HydraCompletionApi/ReservedGrant.lean#L88) with the [writer gate](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Gate.lean#L184).

* One history per arm, 19 paired observations: replies and ordered snapshots of requests, comparisons, tags and pool matched. Checked a prior rejection, full quota, changed claimant, expectation and UTF-8 descriptor, replacement, stale resolution, terminal decision, inactive receipt and neighbor. Separate `ReservedPostgres.openWith` sequences through `routedTransactionWith`, a fixed locator and both libpq and psql checked dispatch decoding, simulated reply loss after successful return, retained/released capacity and refusal after closing the writer gate. No promotion or replica test.
* Holding the pool or generation row separately blocked the original replay. The candidate replied while the original waiter was still blocked. Fresh conflict schedules still serialized. With one slot, commit an identical operation after the second caller's miss: omitting the recheck yields `reservation-refused` instead of assignment 0. Rollback leaves the retry able to win. A different contender is refused only after the first commit. No double charge.
* Measured per recorded call: **5 → 1** nested statements, **2 → 0** explicit `FOR UPDATE` queries (32 repeats). One fresh successful grant: **13 → 14**. In a mix of *only* these two paths, saving four calls per replay at cost one per fresh win breaks even on **statement count** at 20% replay. Do not assume that mix or equality of statement costs. A caller may already [look up receipts](../../packages/control/admission/core/HydraAdmission/PreparedGrant.lean#L79) or [reserve before granting](../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/EvaluationAdmission.lean#L246); the latter uses a separate evaluator namespace. Measure actual redundant submissions and contention before changing the function.

### 2. Separate confirmation from optimization

The [original guarded assignment-only adapter](https://github.com/ConnorBaker/hydra/blob/3474ff3891372a5967c8906f34f722e16f546544/packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Store.lean#L66-L86) checked a locked row and returned `committed` after `UPDATE` without checking what changed. This is **not** the recoverable approval path, which already [checks a returned decision](../../packages/storage/completion/implementations/postgres/HydraCompletionPostgres/Store.lean#L161). The [gateway](../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Remote/Journal.lean#L256-L257) treats `committed` and `alreadyCommitted` as success.

**Control for hardening, not an incident:** inject a `BEFORE UPDATE OF state` row trigger on `hydra_completion.authorized_requests` that suppresses a write, substitutes `failed` for `succeeded`, or changes assignment 0 to 1. Both transports reported `committed` for the original call although readback showed pending, failed, or the wrong stamp. Keeping the original order and requiring a matching `RETURNING` row (key, assignment, decision) aborted all three and allowed clean retry. This is the smallest candidate to pursue separately. The stock schema has no such trigger. In a separate test both the original and the update-first prototype below missed an injected side effect on another generation. Checking the target alone cannot establish the rest of the history was unchanged.

**Alternative order:** try one conditional update of the exact pending assignment with verified `RETURNING`. On a miss classify under a new locked observation. If the row has become eligible, try the guarded write again while locked; a still-unconfirmed write must not produce success. Across 168 paired state/proposal combinations and six blocked commit/rollback schedules, answers and final rows matched, including the neighbor. On 32 keys per path, eligible proposals took **2 → 1** nested statements; exact terminal replay, conflict, absence and unassigned cases took **1 → 2**. A separate interposition exercised a first miss followed by eligibility. No general savings: the candidate is longer, and with a statement-level trigger even an update affecting **zero** rows can add an effect. A single data-modifying CTE with a fallback `SELECT` read the old pending tuple after waiting for a committed competitor; the correct responses were replay, conflict or stale. See PostgreSQL [snapshot rechecks](https://www.postgresql.org/docs/18/transaction-iso.html#XACT-READ-COMMITTED), [data-modifying WITH](https://www.postgresql.org/docs/18/queries-with.html#QUERIES-WITH-MODIFYING), [volatile functions](https://www.postgresql.org/docs/18/xfunc-volatility.html) and [triggers](https://www.postgresql.org/docs/18/trigger-definition.html).

### 3. Keep the winner as a checked index for now

In a separate PostgreSQL prototype, drop `winning_operation` and the two constraints mentioning it. Retain generation exclusion and unique successful assignment stamps. Find the winner by key and `assignment IS NOT NULL ORDER BY assignment DESC LIMIT 1` in a **fresh** query after acquiring the row. Do not use `max(operation)`, lexical order on SQLite's decimal text (`9` vs `10`), or descending order including null refusals.

* Stock and derived matched at 42 sequential cuts (reply, status, winner, comparisons, slot tags across two generations), and in both replacement/finish orders with commit or rollback of the leading transaction. With a replacement committed during the resolver's wait, deriving in the locking statement and omitting the final winner check instead let the old assignment commit. Retaining just that final check aborted instead of returning `stale`. These are intentional negative variants, not current defects.
* Removing one pointer update still took **13 → 13** observed nested statements on the successful grant and **3 → 4** on resolution. In an isolated synthetic 8,192-row lookup the existing index supplied one row with a backward scan; forcing sequential access fed 8,192 rows into a sort. [Index ordering](https://www.postgresql.org/docs/18/indexes-ordering.html) matters. A direct terminal update with no winner, outside the protocol, was also no longer rejected by the removed check. This slice is neither a migration nor an equivalence for the many other consumers, routing, or SQLite. A derived fact can be worth storing.

### 4. Avoid shifting failures to a different caller

* **Shared budget.** Under the same pool lock and enrolled-lane check, fetch the exact target (including inactive rows), loading the full held set only on a miss. For a decoded hit `State.acquire` only needs that row: restoring the original inventory in the replay result yields the original decision. This is not equality of the singleton and full databases. In 31 cases per arm, replay with 1,024 held grants went from **5 → 4** `ConnTx` calls, **1,027 → 4** returned rows and **72,771 → 215** non-null UTF-8 result bytes. Capacity refusals and fresh grants saved no calls. The compact version changed four results with another lane's malformed but schema-valid `demand = '{}'::jsonb`, even persisting a new caller token when the original failed closed. Three effects crossed lanes; the inactive target was in the malformed row’s own lane. Do not deploy without defining the corruption boundary and who validates it. Preserve lease modes, [paired checks](../../packages/control/queue/implementations/postgres/HydraQueuePostgres/NamedEvaluationMaterialization/Reconcile.lean#L47), and the [all-held check after restoration](../../packages/control/queue/implementations/postgres/HydraQueuePostgres/GroupEvaluationBudget.lean#L751).
* **Cold managed routes.** Only when enabled, each [cold hook](../../packages/control/elasticity/implementations/scheduler-postgres/HydraElasticitySchedulerPostgres/GroupFleet/Runtime.lean#L475) reads all routes for one claimant. With `R` distinct owners, [offer capture](../../packages/control/queue/implementations/postgres/HydraQueuePostgres/RegistrationAdmission/ManagedWarm.lean#L263) can read `R²` status rows in one planning batch. Sharing one advisory read reduces these to `R` but does not eliminate owner tasks. At 16 owners, **32 → 2** read transactions (schema + statuses), **256 → 16** status rows, **4,848 → 303** UTF-8 reply bytes in serial hook calls. Concurrent offer tests covered one and two owners. In a two-owner steady admission pass the difference was **42 → 40** read-only calls and seven write-mode calls in both. The prototype kept fresh authorization, post-reserve, replan and dormant-visit checks. Real SQL, synthetic producer, no worker RPC.
* Two independent reads can report `[ready, ready]` when the joint states were `[ready, disabled]`, `[disabled, disabled]`, `[disabled, ready]`. Conversely, in a replan, truncating the excluded owner's own advisory reply left the other owner grantable. Truncating the single shared reply prevented **any** grant. Those are different failure domains. Missing evidence is not `disabled`. Decide which independently available service the caller is owed before sharing the read; do not use the advisory sample for authorization.

## Basis for the analysis

These are tests of our assumptions, not general theorems imported about Hydra:

* [Herlihy and Wing, *Linearizability*](https://cs.brown.edu/people/mph/HerlihyW90/p463-herlihy.pdf): compare complete operation histories and preserve real-time precedence. Hydra's [decoded SQL proof](../../packages/storage/completion/laws/HydraCompletionLaws/Execution/Persistence.lean#L186) **assumes** suitable cuts and decoded transitions; it does not prove the database created them.
* [Clements et al., *The Scalable Commutativity Rule*, §3](https://pdos.csail.mit.edu/papers/commutativity:sosp13.pdf): keep caller identity, responses and distinguishing continuations. The two-operation checks here do not establish their full SIM condition or a scalability claim.
* [Bailis et al., *Coordination Avoidance*, §4](https://www.vldb.org/pvldb/vol8/p185-bailis.pdf) and [Hellerstein & Alvaro, *Keeping CALM*](https://arxiv.org/pdf/1901.01930): test invariant preservation at merge and stability under information growth. Neither licenses replacing an ordered answer by an eventually correct one. [Balegas et al. on bounded counters](https://arxiv.org/pdf/1503.09052) explain the rights-transfer alternative and the cost of rights stranded elsewhere.
* [Alpern and Schneider, *Defining Liveness*](https://www.cs.cornell.edu/fbs/publications/DefLiveness.pdf): distinguish forbidden finite behavior from eventual obligations. Whether a stopped state itself is observable matters. Our [finite](../manual/HydraDocs/Design.lean#L209) and [response](../manual/HydraDocs/Interfaces.lean#L193) claims use different premises.

## Runnable Lean appendix

From a prepared checkout in the pinned Lean shell, after building `HydraDocs`, run:

```bash
set -o pipefail
awk '/^```lean$/{show=1;next} /^```$/{show=0} show' docs/plans/observation-boundaries.md |
  lake env lean -DwarningAsError=true --stdin
```

This research check uses internal reachability lemmas via `import all`; it is not a new public API. `by_observations` quantifies over *all* requests in the abstract classifier. No privilege to inspect other claimants' requests follows.

```lean
module
import all HydraCompletionLaws.RecoverableRows
import all HydraAuthorityLaws.Execution.GrantRecovery
import HydraAuthorityLaws.Execution.Service

namespace Boundary
open Hydra Hydra.Completion GrantRecovery

theorem idle_iff {H I F : Type*} [Nonempty F] {E : F → Type*}
    (policy : Set H) (input : H → I) (view : ∀ f, H → Stream'.Seq (E f)) (u : I) :
    Service.Refines policy input view u (fun _ => {[]}) ↔ ∃ h ∈ policy, input h = u := by
  constructor
  · intro h
    obtain ⟨f⟩ := ‹Nonempty F›
    obtain ⟨_, ⟨x, ⟨inP, same⟩, _⟩, _⟩ := h f (Set.mem_singleton ([] : List (E f)))
    exact ⟨x, inP, same⟩
  · rintro ⟨x, inP, same⟩ f t ht
    obtain rfl := Set.mem_singleton_iff.mp ht
    exact ⟨view f x, ⟨x, ⟨inP, same⟩, rfl⟩, Stream'.Seq.take_zero⟩

variable {Op A W : Type} [DecidableEq Op] [DecidableEq A] [DecidableEq W]

theorem winner {s : State Op A W} (reach : Relation.ReflTransGen State.Step State.empty s)
    (k : Key) (op : Op) :
    s.latest k = some op ↔ ∃ req a, s.records (k, op) = some ⟨req, .granted a⟩ ∧
      IsGreatest {b | ∃ i q, s.records (k, i) = some ⟨q, .granted b⟩} a := by
  have link : s.Linked := (Relation.preserves_reflTransGen_iff (P := State.Linked)).mpr
    (fun _ _ step => State.Step.linked step) reach (fun _ => .none)
  constructor
  · intro found
    have h := link k
    rw [found] at h
    generalize cur : (s.authority k).assignment = current at h
    cases h with
    | some joined =>
      obtain ⟨req,rec⟩ := joined
      refine ⟨req, _, rec, ⟨op, req, rec⟩, ?_⟩
      rintro b ⟨id, q, grant⟩
      have hlt := (grant_history reach grant).1
      apply Nat.le_of_lt_succ; simpa [Authorized.State.assignmentCount, cur] using hlt
  · rintro ⟨req,a,stored,_,greatest⟩
    have hlt := (grant_history reach stored).1
    cases cur : (s.authority k).assignment with
    | none => simp [Authorized.State.assignmentCount, cur] at hlt
    | some b =>
      obtain ⟨i,q,latest,saved⟩ := (State.assigned_iff reach k b).mp cur
      have le : b ≤ a := greatest ⟨i,q,saved⟩
      have eq : a = b := Nat.le_antisymm (by apply Nat.le_of_lt_succ; simpa [Authorized.State.assignmentCount,cur] using hlt) le
      subst b
      rw [latest, (grant_history reach stored).2 i q saved |>.1]

/-- Removing latest changes no information on this reachable domain. -/
theorem same_latest {s t : State Op A W} (rs : Relation.ReflTransGen State.Step .empty s)
    (rt : Relation.ReflTransGen State.Step .empty t) (eq : s.records = t.records) : s.latest = t.latest := by
  funext k; apply Option.ext; intro op; rw [winner rs, winner rt, eq]

theorem entry_pair (a b : Authorized.Entry) (obs : a.observe = b.observe)
    (stamp : a.assignment = b.assignment) : a = b := by
  cases a <;> cases b <;> simp_all [Authorized.Entry.assignment, Authorized.Entry.observe]

theorem two_views {Op A W : Type} [DecidableEq Op] [DecidableEq A] [DecidableEq W]
    {s t : State Op A W} (rs : Relation.ReflTransGen State.Step .empty s)
    (rt : Relation.ReflTransGen State.Step .empty t) (obs : s.authority.history = t.authority.history)
    (eq : s.records = t.records) : s = t := by
  have latest := same_latest rs rt eq
  have auth : s.authority = t.authority := by
    funext k
    apply entry_pair _ _ (congrFun obs k)
    apply Option.ext
    intro a
    rw [State.assigned_iff rs, State.assigned_iff rt, latest, eq]
  cases s; cases t; congr

/-- Joint observer with access to all exact calls. This is not the projection
available to one credential or a sequence of reads across different cuts. -/
theorem by_observations {Op A W : Type} [DecidableEq Op] [DecidableEq A] [DecidableEq W]
    {s t : State Op A W} (rs : Relation.ReflTransGen State.Step .empty s)
    (rt : Relation.ReflTransGen State.Step .empty t) :
    s = t ↔ (∀ k, s.read k = t.read k) ∧
      ∀ k op q, s.lookupGrantReceipt k op q = t.lookupGrantReceipt k op q := by
  constructor
  · rintro rfl; exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  rintro ⟨status, receipts⟩
  apply two_views rs rt (funext status)
  funext ⟨k,op⟩; apply Option.ext; rintro ⟨q,r⟩; constructor
  · intro h
    exact State.record_of_lookup (receipts k op q ▸ s.lookupGrantReceipt_recorded k op q r h)
  · intro h
    exact State.record_of_lookup ((receipts k op q).symm ▸ t.lookupGrantReceipt_recorded k op q r h)

#print axioms idle_iff
#print axioms by_observations
end Boundary
```
