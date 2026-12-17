import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Evaluation, realization, and transfer" =>

# Two evaluators on the same snapshots
%%%
tag := "evaluator-comparison-check"
%%%

`nix build --no-link -L .#checks.x86_64-linux.evaluator-comparison` runs `evaluator-comparison`. Add `--rebuild` for fresh samples after a cached build.

* Inputs. Two immutable revisions, each with four positive reports and one nonfatal diagnostic. Only the literal `early.job` changes. The segments `early`, `job` identify a separate job.
* Schedule. Pinned `iets eval-jobs` then `nix-eval-jobs`, then reverse order per revision. All eight serial invocations share an initially fresh store and XDG cache. Each uses one worker, identical memory options and `--no-instantiate`. Iets caching, substitution and import from derivation are disabled.
* Equality. Match system, derivation and output mapping by name, including an unresolved content-addressed path. Compare diagnostic location, severity and cause. Retain each provider's text.

## Read the timing and CPU samples

Successful comparisons emit one `evaluator-sample` JSON record per invocation on stderr with arguments, unique and duplicate counts and monotonic times from before startup.

:::table +header
* * Field
  * End of interval
* * `firstReportNs`
  * First new job or diagnostic parsed and ingested
* * `firstKnownOutNs`
  * First known `out`
* * `selectedDevNs`
  * Known `dev` for literal `early.job`
* * `elapsedNs`
  * Process exited and streams drained
* * `localSealNs`
  * In-memory report table closed
:::

Output times require newly accepted `x86_64-linux` jobs with nonempty derivation and output paths. Durable sealing, handoff and realization are excluded.

`waitedChildTicks` measures user and system CPU deltas in the driver's `/proc/self/stat` for waited children. Assume no concurrent waits. Daemon work and detached descendants can escape accounting. Divide by `ticksPerSecond`. Sub-tick work can yield zero. Missing or decreasing counters or missing rate yield null with a reason. Cache warmth is unknown. No speed threshold or peak memory measurement applies.

# Starting work from an open producer
%%%
tag := "check-open-producer"
%%%

* Gateway replacement. The gateway acknowledges a trigger before either evaluator is available. With both authorities configured, the original provider gets the old operation once and the replacement gets a fresh one once. `lean-laws` controls reports. The comparison runs both pinned executables. Route recovery leaves source transfer, certified coverage and comparative cost open.
* Daemon store. In `iets-evaluator`, native `iets` reports `ci.job` to the {bpref "single-job-controller"}[one-shot controller]. Before releasing the next report through a pipe, the worker realizes `out`, compares the recursive derivation document with the report and checks the closure including the requested `dev` dependency. `hydra-run controller` preserves source and selection and matches a direct request's derivation and named output.
* {bpref "nix-derivation-handoff"}[Separate-store handoff]. At admission only the evaluation store has the derivation. Neither store has the selected output. The worker stages the derivation and realizes `out` only in the build store. Before evaluation resumes, check staged bytes, reported requisites, the reference to `dev` and both objects' contents. The local stores share a namespace with substitution and remote builders disabled. The guest signs the builder closure and supplies the public key only for this invocation. An earlier signed VM run enabled Nix signature validation.
* {bpref "iets-report-stream"}[Stream adapter]. A controlled producer tests pre-exit delivery and cleanup on invalid reports or callback failure. Concurrent stderr draining preserves the last 64 KiB before decoding and marks truncation. {bpref "iets-discovery-refinement"}[Evaluator correspondence] still requires source identity and terminal scope.

At `3e30958cd`, `nix build -L --no-link .#checks.x86_64-linux.sharded-inventory-gateway` passed with the pinned Iets closure registered in the guest. After the mixed sharded gateway test, a separate {bpref "iets-controlled-members"}[direct profile check] pinned a stock Nix manifest before Start. Reopening SQLite confirmed the original `top` report and ordinal for `top → mid → leaf`. Changing the transitive member to `absent` preserved the declared outputs. The new run still reported `top` positively. Neither manifest established coverage on that input. The unsupported `leaf.*` produced no manifest. The direct check took 18.03 seconds. The script finished at 36.11 seconds and cleanup at 36.42 seconds.

At `b9612c291`, `nix build -L --no-link --print-out-paths .#checks.x86_64-linux.sharded-inventory-gateway` passed with result `/nix/store/70qbv3i9d6x67vc2mczxyfgb9mnqx7gh-vm-test-run-hydra-sharded-inventory-gateway`. The guest ran `ShardedGateway.py` with the packaged `hydra-web-gateway` and two `hydra-lean-evaluator` services. The `mixed` case took 11.11 seconds and `protected` took 6.37 seconds. A separate direct profile check took 27.80 seconds. The script finished at 53.55 seconds and cleanup at 53.94 seconds.

In `protected`, the {bpref "web-shard-inventory-audit"}[inventory audit] accepted the settled trigger in the original SQLite registry and a byte-for-byte copy. It exited nonzero with empty stdout before settlement, after a range assignment on the copy, with a one-report replay limit or with one evaluator offline. The fixture checked read-only SQLite flags, unchanged parent database bytes after shutdown and one producer launch per chunk. A separate native check routed the audit calls through the generated `hydra-web` launcher to a gateway compiled from source.

Run `nix build -L --no-link .#checks.x86_64-linux.iets-evaluator` for the {bpref "job-output-to-store"}[job-to-store check]. The VM runs `hydra-check-iets-reports --generated-derivation` with the pinned Iets and Nix executables. For an unresolved `out`, the checker holds evaluation open through one producer selection, one {bpref "nix-generated-invocation"}[generated hop] and transfer of both terminal outputs.

1. Follow the producer's realized output to the generated derivation. Compare composed lookup for `out` and `dev` with one nested Nix build.
2. Check absence of `out` at a distinct destination, copy both artifacts and verify all four paths, two reference edges and file contents in both stores. Generalization requires coherent observations and any promised destination retention.
3. Check {bpref "nix-exact-publication-selection"}[exact selection and receipt] on that build. Verify generated derivation and output NARs at origin and both output closures at destination. The Bash dependencies use an isolated signing key.

At `fa2ade75c`, the `x86_64-linux` VM passed with Iets 0.4.1 and Nix 2.35.6. One terminal report supplied distinct `out` and `dev` paths. The receiving check accepted their four-object union and rejected an `out`-only capture, a dependency alone and a changed observation. Replaying just `out` passed path comparison but failed selection of both names. Swapping the two paths failed comparison. An injected dependency hash change passed closure checking and failed comparison with the origin rows. The script finished at 12.98 seconds and cleanup at 13.11 seconds.

The earlier single-output `x86_64-linux` VM fixture passed at `9d25eae2a` with Iets 0.4.1 and Nix 2.35.6. Before releasing discovery, the packaged checker copied and verified the three-object closure. It rejected a changed producer output name with unchanged paths and a duplicate terminal report. Production workers do not call this generated adapter. The full VM script took 11.18 seconds, with cleanup complete at 11.30 seconds.

## Separate store registration from cache reuse

* Store. `lean-denotation` issues {bpref "nix-store-queries"}[daemon queries] on a three-object chain, leaf and unregistered path. `lean-laws` accepts a complete abstract chain and rejects a shallow view.
* Compilation. Pinned Iets wrote cold IR and loaded warm IR in isolation with equal unordered reports. Packaged `hydra-run controller` created IR by default and honored `IETS_CACHE=false`.
* Inputs. With evaluation caches disabled, another process read a NAR-pinned tarball from the fetched-input store after archive removal. A private daemon's registration alone left a logically unreadable raw file inaccessible to Iets. Identical locally readable bytes with that daemon selected produced a report and registered derivation.
* Registration. An isolated daemon registered the default evaluation's derivation without realizing outputs. `--no-instantiate` reported the same identity without registration. Journal replay is a separate check.

# Cancelling a managed evaluator retry
%%%
tag := "managed-iets-retry-check"
%%%

At `ccab66e30`, `nix build -L --no-link .#hydraJobs.nixosTests.managed-iets-retry.x86_64-linux` passed in one Linux guest. The launcher ran pinned Iets 0.4.1 twice with an invalid option. Both commands exited with status 2 and no reports. The {bpref "postgres-evaluator-retry-command"}[retry command] transferred the PostgreSQL charge from assignment 0 to assignment 1.

1. Before executing Iets for the successor, the launcher started a detached process with all three standard streams on `/dev/null`. After Iets and the command helper exited, that process alone remained in the populated systemd cgroup. Cancellation failed. The journal still had no terminal and the join archive was absent.
2. After the process exited, the guest confirmed an empty or removed cgroup and a joined failure. Withholding the matching archive made cancellation fail again. Both refusals preserved the successor’s exact charge and left the predecessor unheld.
3. Restoring the archive allowed cancellation and release. Replaying the retry returned `recorded 1` without a third launch. Both journal failures retained their original bytes.

The script finished at 23.64 seconds and cleanup at 24.03 seconds. At `0e43c4b34`, the same VM test passed with the Lean interpreter scoped to the imports of `PostgresEvaluationTurnover.lean`. The script took 18.49 seconds. The test used one local manager and continuous protected histories.

## Replacing a PostgreSQL-backed evaluator listener
%%%
tag := "managed-iets-postgres-check"
%%%

`hydraJobs.nixosTests.managed-iets-postgres.x86_64-linux` exercises the {bpref "postgres-protected-evaluation-journal"}[protected PostgreSQL journal] with packaged Iets and systemd. The fixture stops the first listener while its producer is still running, then starts a replacement with an empty local directory. It checks exact open and sealed replay, refusal of crossed identities, no repeated launch, and a fresh derivation through the replacement. The original join record belongs to the original capture.

The one-guest run passed at `eba1ebc0b` with PostgreSQL 17.12 and packaged Iets. The original systemd capture and its command continued while the cold listener replayed the open report, then read the original join from PostgreSQL. The replacement started and joined a distinct evaluation in its own archive. The script took 34.79 seconds and cleanup finished at 35.11 seconds. The database and execution host stayed available.

## Recover an open report after evaluator host loss
%%%
tag := "managed-iets-postgres-loss-check"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.managed-iets-postgres-loss.x86_64-linux
```

The two-guest run passed at `4b8d99cdb` with packaged Iets and PostgreSQL 17.12. The driver observed report zero for attempt `89/1` with the original producer still blocked, then forced the evaluator VM off. PostgreSQL kept the same process on the surviving guest. A replacement listener started with empty local state and replayed the exact report against the same protected journal. The original attempt remained open.

The cache on the test host retained the derivation and its file input. The driver independently verified both signatures, rejected a signature from the other path and imported the closure into a cold store with substitution disabled. It compared NAR hashes, sizes, references and input bytes. The output and a new launch remained absent. The test leaves database and cache loss and authorization of a successor attempt to separate checks.

The script took 30.32 seconds and cleanup finished at 30.65 seconds. The result was `/nix/store/pp74jw9m2a6ac36nmbihzr2mzr04kkfr-vm-test-run-hydra-managed-iets-postgres-loss`.

# Building an existing derivation with Iets
%%%
tag := "iets-grpc-direct-check"
%%%

The opt-in `iets-grpc-direct` run used two x86-64 Linux guests with 2 GiB each. On the client, `nix-instantiate` creates a derivation with a fresh file input and outputs `out` and `dev`. The worker has Bash but lacks the derivation and file. Neither guest has either output.

Pinned Iets `plumbing build` uses native gRPC with substitution, executable fallback and local daemon access disabled.

:::table +header
* * Condition
  * Required observation
* * Before {ref "nix-grpc-store-deployment"}[store server] startup
  * Command fails
* * First success
  * `AddMultipleToStore` and `BuildDerivation`, no `FetchNars`. Check uploads, worker log, bytes and input reference. Only `dev` reported.
* * Repeat with `--fetch-to /run/fetched`
  * `FetchNars` without another `BuildDerivation`. Only the selected file appears there, containing the input store path.
:::

Both outputs stay absent and unregistered in the client store. The server logged two uploaded paths, two build outputs and one fetched path. Plaintext on an isolated VM network exercises no Hydra grant, farm deployment or niks3 publication.

# Compare an external builder

`nix build -L --no-link .#hydraJobs.nixosTests.tribuchet-realization.x86_64-linux` runs the opt-in `tribuchet-realization` comparison. Tribuchet's static external builder with the pinned Nix daemon supplied the {ref "distribution-study"}[component study] with checks of a cold worker input, selected `debug` bytes at the initiating daemon and the recorded worker result.
