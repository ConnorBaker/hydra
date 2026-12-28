# Upstream review: NixOS/hydra through 39e041e29

**Recommendation:** keep the multiline Rust diagnostic improvement, but require a bounded, PostgreSQL-safe fallback before shipping it. Integrate the lock and CI changes in a separate, verified upstream merge, not as part of the recovery proof changes. No new evaluator query or index migration is needed for this range. The Lean system has a separate diagnostic gap, not a dependency on this Rust change.

## Exact comparison

[Upstream diff](https://github.com/NixOS/hydra/compare/c99e487b269b2a80888a228e0f8bf8e645f19e96...39e041e2986c3a6ab4d95927ec85ccd58c564e22): 15 commits, seven first-parent merges, six changed files. `c99e487b2` is the second parent of `2aff3c3da` and the merge base with the fork at `bba84fb59`. The preview did **not** merge or change dependencies.

* [#2051](https://github.com/NixOS/hydra/pull/2051) changes only `subprojects/hydra-builder/src/state.rs`. Review the final code (`d2536910a`), not just `57fcc1a8c`. The latter kept the first line. The final code decodes the daemon message with replacement for invalid UTF-8, strips terminal escapes, and keeps the **multiline** cause up to the first trimmed `Last … log lines:` marker. Empty cause falls back to the old status and log hint. Two mismatches with the same first line but different expected and actual hashes are now distinguishable. Post-build checks, including disallowed references, need not appear in a builder log at all.
* The *observable explanation* changes. The mapping from daemon status to failure category and the retry logic do not. Equivalent completion behavior requires successful transport and persistence. The existing RPC passes `error_msg` through `hydra-queue-runner/src/server/grpc.rs` to `state/mod.rs` and `crates/db/src/connection/steps.rs`. `hydra/root/build-common.tt` escapes failed and aborted messages; dedicated timeout/log-limit branches need not display them. These paths are under `subprojects/`. The new formatter scans and allocates linear space in input bytes. The result is not size-bounded; propagating a long message to many dependent rows can multiply storage. It does not introduce additional SQL statements.
* [The earlier performance fix](https://github.com/NixOS/hydra/commit/7aa1b5f12) is already in the fork, including `IndexAllJobsetEvalsOnJobsetId` on `(jobset_id, id DESC)` in `subprojects/hydra/sql/hydra.sql` and `migrations/upgrade-89.sql`. The Lean registry uses a different table: see `HydraRegistryPostgres/JobsetRunRegistry.lean` (`jobset_runs_latest`, scoped invocation index) and `HydraRegistryStorage/JobsetRunRegistry.lean` (`latestInvocationSql`, descending limit one). Retain exact scope equality. Do not copy the legacy index onto an unrelated table. Recheck plans under representative scope skew if the SQL or database changes; no planner or throughput claim here.

### A diagnostic must not prevent completion

`strip_ansi` preserves embedded NUL, which PostgreSQL `text` cannot represent (`subprojects/hydra/sql/hydra.sql:277`). The 50 MiB gRPC limits apply to the **whole** message (`hydra-builder/src/grpc.rs:281–284`, `hydra-queue-runner/src/server/grpc.rs:192–196`). The builder removes the local build before submitting and logs a submission error (`hydra-builder/src/state.rs:320–336`); retries reuse the payload. The old status-only branch did not propagate an arbitrary daemon cause. These are input-level counterexamples to unconditional equivalence, **not** observed production failures.

Before rollout, keep the original status and separate log reference even if no permissible diagnostic exists. Normalize NUL, cap sanitized UTF-8 by bytes with space for framing and an explicit truncation mark, and fall back to the old short reason if it cannot be represented safely. Test an embedded NUL, an oversized message, a multibyte truncation boundary and a nonstandard log marker through completion and persistence. Escaping HTML is not authorization to disclose arbitrary build output.

## How to integrate

Use a clean integration checkout at the intended fork tip. Recheck the common ancestor and preview before merging; the assessment here is pinned, not a claim about a moving branch.

```sh
git fetch --no-tags upstream master
candidate=39e041e2986c3a6ab4d95927ec85ccd58c564e22
git merge-base HEAD "$candidate"
git merge-tree --write-tree --name-only HEAD "$candidate"
```

The preview at `bba84fb59` returns status 1 with one conflict, `.github/workflows/manual.yml`. For a real integration, merge the exact object with `git merge --no-commit --no-ff "$candidate"`, then:

1. Keep the fork’s Blueprint and layout/preview checks, branch settings, `id: manual` and `steps.manual.outputs.path`. Take `actions/upload-pages-artifact@184611a949513b20f61dfa428290541c8711cfdf` (v5.0.1, #2148) and `cachix/install-nix-action@f0447bf06aa65bf41cbcb8dc59be1676534b620c` (v32.1.1, #2147). The preview leaves four fork-only installer uses on 32.1.0: `test.yml`, `darwin-process-telemetry.yml`, `launcher-arm-linux.yml`, `managed-warm-linux.yml`. Align those deliberately. Do not replace the manual job by upstream’s `nix-build` line.
2. Keep the builder’s fork-specific system selection. The auto-merge preserves it. The Cargo changes (#2152, #2151) advance 16 Harmonia sources from `51ceb63` to `f97ec1c` and refresh patch/transitive dependencies. The preview differs from upstream’s root Cargo package records only by the fork’s absent `hydra-builder` → `store-path-utils` edge. Do not regenerate unrelated locks.
3. Confirm that `flake.lock` changes **only** `crane` (#2150, `5b11710` → `d34be03`) and the root’s `nixpkgs_2` (#2149, 26.11 `58ac2f0` → `1fbe61b`), including the complete locked records. These were the only changes in the preview. Keep the independent Iets and Tribuchet inputs, Nix maintenance branch and Lean toolchain. Re-evaluate followed inputs, packaging, linkage and the effective Nix version rather than assuming their behavior is unchanged.
4. Before integration run locked workspace resolution, builder/queue tests, all-feature lint, protocol and Nix interoperability checks, the Blueprint and active Linux checks. Compare old/new failure status, RPC text, persisted row, rendered output and separate log. Include CI platforms affected by dependency changes; do not transfer the existing native acceptance results to a new lock.

## Lean implications

`HydraNix/Direct.lean` can retain stderr on an untraced failure. `HydraNix/NixActivities.lean` intentionally returns empty stderr, with a privacy control in `lean-tests/gateways/JobsetGateway.lean`. `HydraManagedBuild/NixExecutionBoundary/Build.lean` retains stdout and exit code; `HydraNixExecution/NixExecutionBoundary/Retained.lean`’s version-1 `JoinedFailure` records work and exit, not a daemon reason. `HydraWeb/Jobsets/Remote/Scheduled.lean` supplies no message for the terminal failure branch. The existing `Hydra.Jobset.Build.message` and escaped `jobset-gateway-build.tt` can display an authorized explanation.

For equivalent user-facing behavior, define a bounded optional diagnostic for the **winning occurrence**, with a separate provenance and disclosure check. Preserve legacy absence, unchanged terminal status and deterministic replay. A later failure on another assignment must never overwrite this one. Carry a cause only when the adapter has one; do not synthesize a daemon result by dumping private trace lines into public history. Test different mismatches, reference-policy errors, stale attempts, unavailable cause, truncation and escaping. No new public diagnostic or upstream merge is part of this audit.

**Checks performed:** non-mutating merge preview, exact builder and lock comparisons, and isolated compilation of the two upstream Rust helpers with all seven original unit tests plus six controls. Embedded NUL, invalid bytes, nonnumeric tail markers, marker-only input, singular `log line:` and unbounded text distinguish the behavior. The marker is textual, not a parsed count. These tests do not exercise the whole builder, database, deployed UI or changed dependencies.
