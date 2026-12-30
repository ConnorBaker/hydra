# Upstream PostgreSQL drafts

**Not applied to Hydra. No upstream issue, PR or deployment.** These are diffs for later submission to
[NixOS/hydra at `cbe8d62e5`](https://github.com/NixOS/hydra/tree/cbe8d62e55e0075b50e710b504bab70e9ebc825a),
checked 2026-12-30. The [joint register](../postgres-progress.md) records the actual schedules,
Lean fixes and remaining work. Each patch applies to this base independently. Rollout is **not** independent.

| Draft | Affected callers | What remains out of scope |
|---|---|---|
| [01-finish](01-finish.patch) · R1/R4 | Queue runner: prelock the captured target set, including propagation references, inside each success, failure or previous-failure transaction before related writes. | Earlier step finalization, missing/reused IDs, rediscovering dependents, R5, reporting a skipped update. |
| [02-current](02-current.patch) · R2 | Evaluator: use the ordered locking selection as the input array for the same guarded update, per 10,000-ID batch. | An atomic switch across chunks or competing evaluations. |
| [03-phase](03-phase.patch) · R3 | Preserve asynchronous reports. Advance only a still-busy, unterminated `(build,stepnr)` whose phase is lower. | Delivery, deleted and reused rows, arbitrary future nonmonotone protocols. |
| [04-pool](04-pool.patch) · R6 | Runner: narrow checkouts in dispatch and release the priority reader before cancelling. | Machine job cleanup, listener reservation, pool-wide fairness. |
| [05-cancel](05-cancel.patch) · R1/R7 | **Perl companion**, not Rust. Single, evaluation and admin cancellation: lock eligible builds in ID order, recheck `finished` on the update and return the affected count. | Restart, bump, deletions, logical occurrence identity or exactly-once reporting after a lost commit reply. |

The runner and web helper need **01 and 05 together** to remove both tested cancellation cycles;
02 addresses a third writer. Even a correctly ordered peer can deadlock with an old writer. Keep transaction
retry and independent readback of uncertain commits. The draft patches are not inputs to the fork's packages.

## Run the comparisons from this fork

Use a short checkout path as a non-root user (PostgreSQL socket length). Start at the repository root:

```bash
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix develop .#lean -c python3 -I scripts/check-postgres-progress.py --draft
# Also exercise the actual Perl helper and DBIx with all three caller selection shapes:
nix develop --impure --expr 'let f = builtins.getFlake (toString ./.);
  p = f.inputs.nixpkgs.legacyPackages.${builtins.currentSystem};
  h = f.packages.${builtins.currentSystem}.hydra-perl;
  in p.mkShell { packages = [ p.perl p.python3 p.postgresql p.git ]; buildInputs = h.perlDeps; }' \
  -c python3 -I scripts/check-postgres-progress.py --web
```

The script uses only a disposable socket-only cluster. With neither flag it checks the original SQL
and ordered controls. `--draft` applies the series to temporary copies of the matching source files,
including `.sqlx`. `--web` includes `--draft`; it calls `cancelBuilds`, **not** HTTP, and tests the DB
side of the competing runner, not a complete build. These modes expect the **old failures** as well as the
patched outcomes. They cannot safely be run against arbitrary changed caller semantics without review.

On **each** of PostgreSQL 17.12 and 18.7, Linux/aarch64:

* R1/R2/R4: eight original SQL cycles (success/failure suffixes, R2 set and clear) versus eight waits
  without a cycle. The six ordered controls and one propagated FK control also waited without a cycle.
  Two additional reverse-order bulk DBIx callers deadlocked before 05, not after. The bulk control holds
  the first target, checks whether the second is locked, then requests it; it is distinct from the counter cycle.
* R3: `30 → delayed 20` left 20 before and 30 after, both serially and after a row wait. Terminal 0 survived.
* R7: hold an uncommitted success or failure, start cancellation, observe the blocker, commit. In **both**
  cases the old evaluation helper wrote 4 (cancelled). Old single/admin calls preserved the decision but
  reported one cancellation. The proposed helper preserved all six outcomes and returned zero.
* R5: the stale success and failure suffixes **still** match a repointed unfinished row. This is a negative
  control, not a proposed rule for sharing outputs. `--draft` also exercises the old-path predicate after
  A→B→A with the draft prelock; it accepts both old outcomes. Do not submit a path-only fix.

## Prepare a later upstream submission

In a separate clean upstream clone, with `drafts` set to the absolute path of **this directory**:

```bash
(
  set -euo pipefail
  : "${drafts:?set drafts to the absolute patch directory}"
  test "$(git rev-parse HEAD)" = cbe8d62e55e0075b50e710b504bab70e9ebc825a
  status=$(git status --porcelain -uall)
  test -z "$status"
  patches=("$drafts"/0*.patch)
  test "${#patches[@]}" = 5
  for patch in "${patches[@]}"; do
    git apply --check --index --whitespace=error "$patch"
    git apply --index --whitespace=error "$patch"
  done
  git diff --cached --check
  test "$(git write-tree)" = ca83d54ab951e9dbe6f299e4fc737381237bb4f2
)
```

Run the affected upstream tests in its development environment. At that pin the four Rust diffs together
have tree `451d6eef6b8db37df1b536db613fee085ba50433`. Rustfmt, `cargo check` and Clippy with warnings
denied covered the affected crates and test targets. The offline cache includes four new descriptors
regenerated against PostgreSQL 17.12 (including one test query) and removes two obsolete ones.
Use `./sqlx-prepare.sh` on rebase. Unlike the socket-only SQL diagnostic, the upstream Rust `TestPg`
fixture starts trust-authenticated loopback servers. Run it in a private sandbox or VM without other users.
Example targeted checks:

```bash
cargo check --locked --all-targets -p db -p hydra-evaluator -p hydra-queue-runner
cargo clippy --locked --all-targets -p db -p hydra-evaluator -p hydra-queue-runner -- -D warnings
cargo test --locked -p db --lib -- --test-threads=1
cargo test --locked -p hydra-evaluator -- queries::tests:: --test-threads=1
cargo test --locked -p hydra-queue-runner --lib -- detach
```

The compiled tests ran in isolation: 26 `db` and four evaluator queries on each server version.
Removing the acquisition, restoring the old flag query or restoring the old phase predicate made the
corresponding new tests fail. Separately four existing machine detachment tests passed; they do not
exercise the complete dispatch path. Port the DBIx race to the upstream Perl suite and rerun the full
upstream CI matrix before proposing a merge.

### Costs and rebase checks

* Completion adds a query and a vector of IDs per nonempty transaction attempt. It locks existing
  references even if a subsequent write is skipped. Check `KEY SHARE` compatibility and contention
  on source-only parents. `NO KEY UPDATE` does not fence deletion followed by reinsertion.
* For R2 use `EXPLAIN (ANALYZE, BUFFERS, WAL, TIMING OFF)` in a rollback transaction on a disposable
  schema. With 32,768 rows, descending heap IDs and 10,000 changes (IDs 1, 4, …, 29,998), the PG18
  custom plan added a 10,000-row `LockRows` and a second index scan. That outer scan estimated only
  **10** rows. Total shared block hits plus reads were 249,074 → 269,397. Also inspect generic plans,
  both directions and sparse batches. A sequential outer scan can still entail expensive array membership.
* R7 uses the ordered subquery directly, not a Perl ID list or an unbounded `array_agg` barrier.
  Each target must pass the locking selection. This does **not** require the entire subquery to run
  before the first update: the ordinary `AFTER ROW` counter trigger runs at statement end. Check this
  again if trigger timing changes. On PG18 with 16,384 rows, every fourth ID in the latest evaluation,
  the admin update of 12,288 rows used 211,260 shared block hits plus reads originally, 224,574 with
  the draft and 273,192 in the rejected aggregate variant. These are plan observations, **not** timings,
  exclusive blocks, or comparisons of the entire request. The old separate count is excluded.
