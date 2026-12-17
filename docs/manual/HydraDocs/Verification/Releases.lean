import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Consecutive Nixpkgs revisions" =>

`nixpkgs-release-journal` imports `pkgs/top-level/release.nix` on two guests from fixed-output sources on `release-26.11`, an [earlier commit](https://github.com/NixOS/nixpkgs/commit/cb426f0cdcffaae95cf5c64330371880c16b0243) and its [direct first-parent successor](https://github.com/NixOS/nixpkgs/commit/c8885d2a398f53541d10ffc942829889bb43c941).

1. Per revision, run pinned Iets then `nix-eval-jobs` with identical arguments and `--no-instantiate`. Require exactly `hello.x86_64-linux`, `coreutils.x86_64-linux` and `tarball` once each without errors. Check system and compare derivation and all output paths by segmented name.
2. Start with empty run and intent registries. Bind a four-slot SQLite completion ledger to the direct worker route and retain both ledger and route identities. Bind the canonical invocation number, effective inputs, Iets executable and ordered arguments including the GC root directory. Cross the invocation, executable and arguments separately. Require rejection before the journal file exists. Register each matching binding in SQLite. Require the allocated invocation before capturing Iets reports in the provisioned journal. Check the report fields in SQLite. A controller reads names, derivations and outputs over native Lean gRPC. Source bindings differ, package derivations match and tarball derivations change. Hold the invocation fixed and change only the effective inputs or only the GC root directory. The first page must reject either change.
3. Restart `hydra-lean-evaluator` and recover both revisions’ receipts with the original authority. Reject a different authority. A fresh reader presents the later successful seal to the {bpref "standing-evaluation-snapshot-plan"}[standing policy]. Both accepted rechecks clear. Only the earlier revision's exact request remains until its successful seal arrives. The fixture controls accepted requests and observation order. Revision comparison uses the original effective inputs so a different invocation or GC root alone cannot create a new revision.
4. Reopen both registered triggers and check the two original seals with one report per page. Register four requests in SQLite, one per revision and selected output. For each recovered binding select `hello.x86_64-linux` and compare its derivation and `out` path with an independent stock Nix evaluation. The evaluator guest has the build inputs. Require the first output to be absent. Dispatch each selection through the direct reservation authority and `hydra-worker` on that guest, using the sandboxed daemon with substitution disabled. Both revisions select the same derivation. The second worker launch may reuse its output. Separately force `--rebuild` on the second pin to check reproducibility.
5. Copy each result through a signed HTTP cache into a separate empty controller store. Require verification to fail without the public key. Stop the cache and verify a trusted signature on every path and compare the contents with the expected closure by path, NAR hash, size and references. Run the greeting inside each receiving root.
6. Also check `coreutils.out` against the stock evaluation and require a separate worker success per pin. This output is preseeded. Stop the worker and require all four launches to remain charged. Copy both roots through the signed cache to a third empty store. Stop the cache, read both closures together and verify all signatures and contents. Keep this store quiescent through the decision.
7. Recover all four registrations in one read. For each key recover the first grant for the exact descriptor and require its assignment to own a successful terminal worker receipt. Compare each worker root with the joint receiving observation by path, NAR hash and size. Require both complete families to qualify. The {bpref "registered-release-winner"}[ranked result] must select only the later revision, with requests three and four at generation zero. Test a changed rank, earlier receipt, changed epoch and a greeting-only receiving table. In an offline copy of the ledger substitute the first worker receipt for the third, keeping the same derivation and output. Separately alter a root size in both store tables. Both changes must fail.

Before adding protected registrations and the joint receiver, the two-guest check at `63233237` passed through cleanup in 64.91 seconds. Both journals cited `coreutils`, `hello` and `tarball` in that order. Only `hello.out` at ordinal one was built and rebuilt. After each signed cache transfer and shutdown, `verify-copy` matched all five paths in the separate controller store to the origin and the greeting ran. The {bpref "standing-release-copy"}[copy check] rejected the earlier command binding on the later copy despite identical outputs. It also rejected a changed rank, receiver epoch or NAR size and a referenced path omitted from both tables. These reads establish availability at verification. The fixture exercises no paired publication acknowledgment or retention lease.

Run `nix build -L --no-link .#checks.x86_64-linux.nixpkgs-release-journal`. The updated two-guest check is pending. The driver supplies the {bpref "release-policy-correspondence"}[release inputs], verification key and quiescent receiving interval. Protect one unforked SQLite history throughout. This fixture uses direct reservation grants. Named scheduling, whole-attempt settlement, publication authority and long-term retention remain separate obligations.

# Schedule selected Nixpkgs outputs
%%%
tag := "scheduled-nixpkgs-releases"
%%%

On x86-64 Linux, run `nix run .#hydra-nixpkgs-release`. Submit the earlier and later jobsets from the web UI on port 3002. Both bounded runs returned eight reports and completed the same seven selected outputs through the scheduler. The outputs were already cached. The tarball report changed across revisions and created no realization entry. Run `nix run .#hydra-nixpkgs-release -- --check` while the services are up to check the two latest runs.

Use `--full` to remove the discovery filter and keep the seven selections in a separate state directory. This mode instantiates derivations with only `x86_64-linux` in `supportedSystems` and import from derivation disabled. A run at Hydra revision `297792e5` on 14 December 2026 showed four distinct stages.

* *Streaming.* On the earlier revision, `coreutils.x86_64-linux.out` succeeded and its realization grant was released. A subsequent read still found the evaluator journal open with 44,409 reports.
* *Sealed journals.* Each evaluator attempt sealed with 83,739 reports. Segmented names, systems, derivations, named output maps and diagnostic severity matched the archived unfiltered Iets results for that revision.
* *Web results.* Both jobsets succeeded with the same seven selected outputs, already cached. Both evaluation grants and all 14 realization grants had been released. At 22:58:02 UTC, `--check` passed. Just before the check, the scheduler had copied 40,989 reports for the earlier revision and 27,691 for the later one. At 22:58:08 UTC the counts were 41,149 and 27,851. Both durable copies were still incomplete.
* *Durable copies.* By 23:30:21 UTC both scheduler cursors had reached 83,739 and `--check` passed again. All 167,478 copied reports matched the evaluator journals by ordinal, segmented name and exact bytes. This run used the original scheduler, before {ref "check-report-backlog"}[multi-page batching].

## Repeat with the batched scheduler

A run at Hydra revision `35b041ba` on 15 December 2026 used fresh state and submitted both revisions through the ordinary web form. The deployment used one evaluation slot, one realization slot and the local Nix daemon. The 14 selected outputs were already cached.

* On both revisions, the original `coreutils.x86_64-linux.out` worker launch was retired and its grant released. Reading the corresponding journal afterwards still found it open, with 10,149 reports on the earlier revision and 10,605 on the later one. Both citations used ordinal 6,205 with identical report bytes and distinct winning requests.
* The independent check started at 08:54:03 UTC and found both scheduler cursors at 83,739. All 167,478 copied rows matched the producer journals by ordinal, segmented name and bytes. All three databases passed SQLite `quick_check`, and both evaluator grants and all 14 realization grants were released.
* The command-line check of the web JSON first succeeded at 08:55:13 UTC, after the separate retained-report accounting finished. Both revisions exposed the same seven selected outputs. Rechecking the durable state after supervised shutdown gave the same counts, launch rows and report comparison.

These observations cover a fresh local run of the two pinned inputs. Store warmth and concurrent host load were uncontrolled. The cursor read and the web verdict measure different stages.

# Traverse the unfiltered release

The opt-in `nixpkgs-release-matrix` VM runs pinned Iets with `--no-instantiate` and import from derivation disabled. The x86-64 Linux package systems argument retains upstream bootstrap and cross jobs.

* In the earlier VM run, each revision yielded 79,331 derivations and 4,408 nonfatal diagnostics with unique attribute paths and totals matching the producer summary.
* In that run, stock Nix matched system, derivation and named output paths for four jobs per revision. `hello` and `coreutils` stayed stable. `ivm` and `tarball` changed derivations. The deliberate upstream failure reproduced.

The matrix now checks the seven configured selectors plus `ivm` and `tarball`. The separate {ref "check-report-backlog"}[archived stock comparison] matched all nine producer rows at each input pin. Intended name coverage and general agreement remain open.

A standalone run of the expanded matrix at `70dde5a9` used the generated evaluator driver with only its scratch path changed. Both pins yielded 79,331 jobs and 4,408 nonfatal diagnostics, and all nine observations per pin matched stock Nix. Across revisions, `ivm` and `tarball` changed derivations and `hello` and `coreutils` stayed stable. The expanded release matrix also passed in the NixOS VM at `70dde5a9`. Its complete report counts and all nine stock Nix observations per pin matched the standalone run.

# Compare two evaluators on the pinned releases
%%%
tag := "full-release-streams"
%%%

Start with four jobs and one deliberate failure per revision. The two providers receive the same `--select` expression. Use a new results directory on x86-64 Linux.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
IETS_OFFLINE=1 IETS_PROGRESS=false nix run .#hydra-compare-releases -- \
  --controls-only --workers 2 --max-memory-size 1280 --timeout 30 \
  --output _out/release-controls
```

For the complete streams omit `--controls-only`. The following command uses the larger default budget.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-compare-releases -- --output _out/release-trial
```

* Order. Per revision, run Iets, `nix-eval-jobs`, `nix-eval-jobs`, Iets serially with `--no-instantiate`. `--release earlier` or `--release later` selects one revision. Each run has fresh configuration and cache directories but shares host store and page cache.
* Defaults. `--workers 4 --max-memory-size 1280 --timeout 960`. Iets uses a worker restart threshold. `nix-eval-jobs` also limits combined worker memory. Allow extra memory for evaluation and comparison and several hundred MiB for reports.
* Deadline. Eight runs can exceed two hours. GNU `timeout` allows ten additional seconds per invocation for termination. The driver kills remaining process group members on wrapper exit. Providers must keep writers in that group and join them.

Both pinned releases read `SHELL` when constructing the `drbd` kernel driver. On each revision, all four archived serial streams differed from the `35b041ba` evaluator journal on exactly 15 `drbd` names. Stock Nix, Iets and `nix-eval-jobs` reproduced both sets of derivations and `out` paths by varying `SHELL`. The string `/run/current-system/sw/bin/bash` reproduced the serial paths and the pinned runtime Bash store path reproduced the journal paths. The archives did not record the original values. The driver now sets `SHELL` to the pinned runtime shell and records it in `config.json`, each `status.json` and successful `costs.json`. Missing or inconsistent shell records prevent a cost comparison.

:::table +header
* * Evidence
  * Contents
* * `results.json`
  * Comparison exit per revision. CLI errors can precede file creation.
* * `reports.jsonl`, `stderr`, `status.json`
  * Per-run streams, command, status, elapsed seconds and available GNU time measurements. Maximum resident size cannot establish the combined worker peak.
* * `comparison/summary.json`
  * Scope (`controls` or `full`), report observations and all six pairs per revision. When both revisions agree internally, the later summary also lists changes from the earlier revision by segmented name in `revisionChanges`.
* * `comparison/costs.json`
  * Measured runs and two ordered pairs. A failed or incomplete comparison produces `null`, as does a mismatch with the planned provider, revision, position, arguments or timed command.
* * `comparison/differences.jsonl`
  * Individual discrepancies
:::

:::table +header
* * Exit
  * Condition per revision
* * 0
  * Complete streams agree by segmented name on system, job or diagnostic status, severity, derivation path and named outputs including nulls. Each includes all four positive controls and the deliberate nonfatal diagnostic.
* * 1
  * Duplicate name, invalid report or mismatch
* * 2
  * Incomplete without a detected failure. Missing names after timeout remain unobserved.
:::

Report order does not affect agreement. The control run rejects extra names even if all four streams contain them. Wording and warning differences are recorded separately. `evaluator-comparison` uses `ReleaseComparison.py` on small expressions to substitute null for a known path and interrupt a stream. A surviving writer would block the next invocation's file lock.

## When did the report file grow?

In each run's `visibility`, `firstKnownOut` identifies the first newline-terminated x86-64 Linux job with a concrete `out` path. `hello` follows one fixed job across evaluators. Each observation includes the segmented name, line number, cumulative byte count through its newline and SHA-256 of the line including that newline.

The comparison and release example use the same seven package names. `visibility.firstSelectedOut` identifies the first complete x86-64 Linux report with a concrete `out` among `releaseTargets`. For a complete valid stream, `remainingRunSeconds` subtracts the upper and lower limits of the file growth window from the recorded elapsed time in that order. A missing crossing, invalid sample sequence or incomplete run leaves the interval unknown. Consecutive sampling windows may overlap. Windows two or more samples apart may only touch at their endpoints.

On Linux the driver samples the file size about every 10 ms until the timeout wrapper exits. Under append-only writes, `sizeWindowSeconds` bounds when the file reached that byte count. The lower endpoint precedes the previous insufficient size read. The upper endpoint follows the first sufficient read. Both use the same monotonic clock starting just before process launch, including startup. Batching can put several rows in the same window. A missing row or an unobserved crossing stays `null`. The window says nothing about when a consumer parsed the report or a builder started.

Among the seven targets, `coreutils.x86_64-linux` appeared first in every replay of the eight full comparison streams from `70dde5a9`. In the first Iets trial on the later pin, the first arbitrary concrete `out` appeared at 0.998–1.009 seconds and the `coreutils` line appeared at 18.291–18.302 seconds. The latter left 28.900–28.911 seconds until the driver finished waiting. The corresponding `nix-eval-jobs` windows were 0.918–0.929 seconds, 10.655–10.667 seconds and 119.448–119.459 seconds. All bounds round outwards.

In a two-worker control trial all eight commands succeeded. All 40 rows agreed with their archived full streams on job or diagnostic status, severity, system, derivation and named outputs. Only `ivm.x86_64-linux` and `tarball` changed derivations and `out` paths among these controls. Every stream reported `coreutils` on line 2 and `hello` on line 3. In the archived full runs `hello` appeared on lines 78,933–80,253 for Iets and 22,066–22,067 for `nix-eval-jobs`. Those archives contain no timing samples for the rows.

On the later pin the first pair reached the `hello` offset in 403–414 ms for Iets and 303–314 ms for `nix-eval-jobs`, rounding bounds outward. An independent repeat with the same options, `IETS_OFFLINE=1` and `IETS_PROGRESS=false`, reversed that order. The windows were 718–732 ms and 943–954 ms respectively. Host load, page cache and startup were uncontrolled. The small trial checks the observations and their identities. It cannot establish a speed ranking or full traversal coverage.

## Compare costs in both orders

Read `pairs` in each revision's `costs.json`. Positions 1 and 2 put Iets first. Positions 3 and 4 put it second. Each `ietsMinusNixEvalJobs` entry subtracts the other evaluator's measurement from Iets's, regardless of order. Wall time covers the timed command. CPU is user plus system time from GNU time. A missing reading leaves its difference `null`. A measured zero remains zero.

Keep the two orders separate. The second pair may benefit from pages loaded during the first. The driver disables the Iets tracing and IR caches and allocates fresh cache directories. It does not reset the host page cache or Nix store. To compare worker budgets, run the same command in another new directory with only `--workers` changed. To isolate warmth, repeat each budget with the same initial store and a separately controlled page cache. Run order alone cannot identify a cold or warm cache.

At `fbadf657`, a control trial compared one and two workers at the same 1280 memory setting and 30-second deadline. For each budget we ran both provider orders on both pins, using a separate results directory and fresh evaluator caches. All sixteen invocations succeeded. Each returned four jobs and one nonfatal diagnostic. Within each revision the segmented names, systems, derivations, output maps and diagnostic severity agreed across budgets and orders. The file offsets and line digests for the first known output path and `hello` matched the raw streams in all sixteen runs. Only `ivm.x86_64-linux` and `tarball` changed derivations and output maps between revisions. The store, host page cache and concurrent host load remained shared.

These are evaluation-only measurements. The driver does not measure consumption, physical build start, aggregate peak memory or transfer volume. The {ref "scheduled-cross-host-checks"}[scheduled comparisons] exercise evaluation and realization on separate hosts.

## Read the comparison results and limits

All six serial comparisons per revision agreed on jobs and diagnostic status. All four runs shared 18 distinct stderr warning lines. Warning attachments varied between `nix-eval-jobs` runs.

The eight archived streams used four workers and the 1280 memory setting. Other builds ran on the host. The differences below describe this trial only. Maximum RSS is the largest individual process reading in KiB.

:::table +header
* * Revision
  * First evaluator in pair
  * Wall seconds, Iets minus `nix-eval-jobs`
  * CPU seconds, same direction
  * Maximum RSS difference
* * `cb426f0cdcff`
  * Iets
  * −99.94
  * −378.54
  * −94,708
* * `cb426f0cdcff`
  * `nix-eval-jobs`
  * −73.99
  * −275.42
  * −282,080
* * `c8885d2a398f`
  * Iets
  * −150.40
  * −546.30
  * −96,724
* * `c8885d2a398f`
  * `nix-eval-jobs`
  * −79.08
  * −308.84
  * −259,496
:::

Both revisions reported the same 83,739 segmented names. Six derivations changed, for `ivm.x86_64-linux`, `manual`, `metrics`, `release-checks`, `tarball` and `tested`. Their `out` paths and the `raw` path of `metrics` changed. The driver reopens one agreed stream from the earlier revision and checks its recorded digest before comparing it to the corresponding later stream. A stale earlier stream leaves the revision comparison unavailable.

:::table +header
* * Revision
  * Warnings attached / reports affected
  * Names differing
* * `cb426f0cdcff`
  * 39 / 29 then 33 / 25
  * Five
* * `c8885d2a398f`
  * 35 / 26 then 33 / 25
  * Three
:::

An earlier Linux experiment ran both pins concurrently with unfiltered matrix arguments, `--workers 4 --max-memory-size 1280`, separate caches and a 960 second deadline. The later trial controls provider order.

* Each provider returned 83,739 distinct segmented names per revision. Only three positions matched. All 79,331 jobs agreed by name on system, derivation and output mapping, including 36 jobs targeting other platforms. All 134,005 output entries had known paths spanning 119,411 distinct paths. Both found six derivation and seven output changes across revisions.
* Both reported 4,408 nonfatal diagnostics per revision. All full messages differed. The first nonempty message after `error:` agreed after whitespace trimming. `nix-eval-jobs` attached 31 warnings to 24 reports. Iets stderr matched messages and multiplicities. Job attribution requires a stronger contract.
* At `--workers 2 --max-memory-size 768`, Iets completed twice. Both `nix-eval-jobs` runs timed out at 480 seconds. The earlier stream included all four stock Nix controls yet lacked 49 names. The later lacked 272. Positive reports can support builds while missing names remain unknown.

On 15 December 2026, a full trial at `70dde5a9` explicitly set `SHELL` to the pinned runtime Bash before the driver pinned it automatically. Both provider orders ran on each input pin with `--workers 4 --max-memory-size 1280`. Each of the eight runs returned 83,739 distinct segmented names, comprising 79,331 jobs with 134,005 known output entries and 4,408 nonfatal diagnostics. All 669,912 reports matched the corresponding `35b041ba` evaluator journal on system, job or diagnostic status, severity, derivation and named outputs by segmented name. All 4,408 diagnostic texts differed in every cross-provider pair. Each `nix-eval-jobs` stream attached 33 warnings.

In all four ordered pairs Iets finished the traversal sooner and `nix-eval-jobs` reached the `hello` line’s final byte sooner. On the later pin with `nix-eval-jobs` first, its `hello` window was 33.226–33.237 seconds and it finished in 106.41 seconds. Iets reached the same job in 34.692–34.703 seconds and finished in 35.95 seconds. The bounds round outwards. Host load varied. The windows measure when the report became available in the raw output file. Physical build start was outside this trial.

### Follow one release report through a fresh build
%%%
tag := "release-build-pilot"
%%%

On x86-64 Linux with a systemd user manager, delegated cgroup v2 CPU and memory controllers and unprivileged Nix sandbox builds, run the following from the repository root. Use a new private results directory. Allow several GiB for the stores and reports.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-compare-releases -- --pilot --output .lake/release-pilot
```

This pilot runs the full later pin (`c8885d2a398f53541d10ffc942829889bb43c941`) in both orders with four workers and a 1280 memory setting. The evaluators use the same release arguments, pinned `SHELL` and `--no-instantiate` as the serial comparison. The recorded environment is the launcher input. Workers can add their own variables, such as `IETS_SESSION_ID` or `GC_DONT_GC`. Each run gets a fresh evaluator store seeded with the release source, fresh evaluator caches and a separate builder store. The driver reads the regular files in both source trees before each trial. This controls the warmup procedure. Page residency, executable pages, concurrent builds and host load can still vary.

* *Selection.* Stock Nix instantiates `hello.x86_64-linux` in the host store before timing. The driver copies the derivation and prerequisites, verifies that `out` is absent and checks the same initial path inventory across trials. Only a complete report matching that name, system, derivation and output map can start a single-core local build. Substitution and remote builders are disabled. For this pinned build the local store permits retaining supplementary groups. The pilot consumes the matched report directly, without Hydra admission or scheduling.
* *Timing.* Each clock starts just before wrapper launch. The first column of times records parsing the first complete x86-64 Linux job with a concrete `out`. This permits a path comparison. Only the selected report is checked for build readiness. Launch lies between the pre-dispatch reading and observation of the selected builder's unpack phase in its log. End records the driver's observation of wrapper exit. Polling may delay each observation.
* *Accounting.* A fresh evaluator cgroup measures aggregate `cpu.stat` usage and `memory.peak` including worker restarts, the timeout wrapper and charged file pages. This excludes the Python consumer, builder, HTTP transfer and any outside daemon work. Missing readings stay `null`. Inspect `inputs.json`, each `status.json`, `reports.jsonl`, `build.log`, `build.json` and `comparison/summary.json`. The driver checks line digests by replay before transfer.

On 16 December 2026 the pilot at base `74054e67` used the pinned provider binaries with Nix 2.35.7 for setup, build and transfer. The packaged command uses Nix 2.35.6. The run used the original collector before hardening split log reads and missing meters. Each trial recorded both meters and a complete launch marker. All six stream pairs agreed on 83,739 segmented names, including 79,331 jobs and 4,408 nonfatal diagnostics. The first matching job was `CuboCore.coreaction.x86_64-linux` in the first three trials and `zztgo.x86_64-linux` in the fourth.

:::table +header
* * Run
  * First (s)
  * Selected (s)
  * Launch bounds (s)
  * End (s)
  * CPU (s)
  * Peak (bytes)
* * 1 Iets
  * 0.510
  * 35.837
  * 35.836–36.012
  * 37.144
  * 145.092
  * 5,414,862,848
* * 2 `nix-eval-jobs`
  * 1.331
  * 34.861
  * 34.860–35.055
  * 127.908
  * 487.302
  * 5,120,856,064
* * 3 `nix-eval-jobs`
  * 0.670
  * 38.614
  * 38.614–38.933
  * 134.667
  * 519.223
  * 5,134,565,376
* * 4 Iets
  * 0.443
  * 39.223
  * 39.223–39.438
  * 40.757
  * 160.788
  * 5,277,700,096
:::

Bounds round outwards. Other seconds round to the nearest millisecond. In both pairs `nix-eval-jobs` reached the selected report and physical launch earlier, while Iets completed the traversal sooner.

After all evaluations the driver signs a fresh file cache per build and serves it over loopback HTTP. Verification without the public key must fail. After import into a separate empty receiver and shutdown of the server, every closure path must verify against that key and match the builder by path, NAR hash, size and references. Each `transfer.json` records the closure and response bodies. Missing or repeated NAR bodies leave the compressed count unknown. Wire traffic remains unmeasured.

All four builds of `/nix/store/h3xwlj5r8xj3dpx5r7fhv6gx7bikrc99-hello-2.12.3.drv` produced `/nix/store/s8pga4pj15p7yhx2ksgcy12rif9xqbrc-hello-2.12.3` with NAR hash `sha256-2h2Td+G+hr8LO5Cok5dmRRz5yQX1E8y34l+CyQDAnc8=`. Each receiver gained the same five paths totaling 38,515,480 NAR bytes from 8,165,496 compressed NAR body bytes. Other revisions, worker budgets, cold pages, multiple targets and distributed scheduling remain outside this pilot.

The shipped pilot with Nix 2.35.6 repeated all four evaluations and builds on 16 December 2026. It reproduced the normalized streams, the five-path closures and the compressed NAR counts. In the first pair the launch windows overlapped. In the reverse pair `nix-eval-jobs` launched about 1.1–1.5 seconds earlier. Iets finished evaluation sooner in both pairs. The host ran concurrent builds and its sampled one-minute load ranged from roughly 12 to 53 with 32 visible CPUs.

### Vary the release input, worker budget and source warmup
%%%
tag := "release-build-matrix"
%%%

Run the following on the same kind of Linux host as the {ref "release-build-pilot"}[pilot]. Use a new output directory for each cell and allow space for 32 private sets of stores. Each command runs Iets, `nix-eval-jobs`, `nix-eval-jobs`, then Iets. The default pilot selects the later pin, four workers and `read`.

```
set -e
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
package=$(nix build --no-link --print-out-paths .#hydra-compare-releases)
for pin in earlier later; do
  for workers in 4 6; do
    for warmup in seeded read; do
      "$package/bin/hydra-compare-releases" --pilot \
        --pin "$pin" --workers "$workers" --warmup "$warmup" \
        --output ".lake/release-matrix/$pin-$workers-$warmup"
    done
  done
done
```

* *Inputs.* Each cell fixes the full release expression, memory setting of 1280 and evaluator environment apart from private directories. The driver records the cell in `inputs.json` and each `status.json`. It reconstructs the expected commands, checks the worker count and revision, and reconciles the live observations with independent stream replay before transferring the selected build.
* *Caches.* Every run gets fresh evaluator caches and a new local store seeded with the source. Copying can itself warm both trees. The `seeded` procedure stops there. The `read` procedure additionally reads every regular file in both trees, skipping symbolic links. Inspect `filesRead` for the two file counts or the empty list. Neither procedure flushes shared caches.
* *Residency.* Before starting the clock, the driver samples `pkgs/top-level/release.nix` and `pkgs/top-level/all-packages.nix` at both the host and private store paths. Each `pageSamples` entry records Linux resident pages or `null` for an unavailable reading. A sample covers only that file at that instant. A filesystem may cache data elsewhere, including in the ZFS adaptive replacement cache.
* *Scope.* The direct report consumer builds only the matched `hello.x86_64-linux` and verifies its signed transfer, as in the pilot. This measures neither Hydra admission nor distributed scheduling. Agreement of completed streams leaves completeness against an independent inventory open.

On 16 December 2026, 32 trials on a 32-thread x86-64 Linux host used Iets 0.4.1, `nix-eval-jobs` 2.35.4 and Nix 2.35.6. Each cell ran the four trials in sequence. Up to two cells ran concurrently alongside other builds. One-minute load samples just before evaluator launch ranged from 8.2 to 52.3. Two interrupted cells were restarted in fresh directories. Only complete cells contributed measurements. The earlier pin was `cb426f0cdcff` and the later pin was `c8885d2a398f`.

* *Agreement.* Replay found the same 83,739 segmented names in every stream. Within each pin, systems, derivation paths and named output maps agreed for 79,331 jobs across both providers, orders, worker counts and warmups. The other 4,408 names agreed on nonfatal diagnostic status. Across providers in each cell, all 4,408 diagnostic texts differed and warning fields differed on 24–28 names per comparison. Across pins, only `ivm.x86_64-linux`, `manual`, `metrics`, `release-checks`, `tarball` and `tested` changed derivation paths and output maps.
* *Collection.* The later four-worker `read` cell used the fixed pilot at `dd348b4e`. Its driver traversed both trees without recording file counts or an explicit cell label. Replay checked its recorded commands, environment, build and timing markers. This cell and the earlier four-worker `seeded` cell predated page sampling. The other six cells recorded page samples. Replay applied the timing checks at `225eca41` to all trials. Where available, file counts showed 56,012 reads per tree for `read` and no extra reads for `seeded`. Every host page query failed with a permission error and every private sample showed zero pages. Shared ZFS ARC contents were unknown. These procedures control the extra reads. Actual cache warmth remains unknown.
* *Transfer.* The direct consumer built only `hello.x86_64-linux`. Every local build reproduced the pilot's exact `hello` output and NAR hash. Each trial signed the same five-path closure with a fresh key. Each cache failed verification without its key and delivered 8,165,496 compressed NAR body bytes for 38,515,480 NAR bytes. Each receiver verified the closure offline. Wire bytes remain unknown.

Compare runs 1 and 2, then 3 and 4. The first table bounds physical launch in seconds from the reading just before evaluator wrapper launch. Both tables round bounds outwards.

:::table +header
* * Cell
  * 1 Iets
  * 2 `nix-eval-jobs`
  * 3 `nix-eval-jobs`
  * 4 Iets
* * Earlier 4 seeded
  * 45.76–46.03
  * 66.18–66.45
  * 56.81–57.12
  * 86.19–86.72
* * Earlier 4 read
  * 45.08–45.28
  * 63.15–63.35
  * 44.36–44.55
  * 56.56–56.77
* * Earlier 6 seeded
  * 31.64–32.16
  * 37.49–37.69
  * 32.94–33.15
  * 25.92–26.43
* * Earlier 6 read
  * 45.48–45.79
  * 47.76–48.26
  * 38.43–38.58
  * 41.81–42.38
* * Later 4 seeded
  * 85.43–85.84
  * 115.92–116.56
  * 97.46–97.92
  * 133.31–134.11
* * Later 4 read
  * 37.70–38.05
  * 47.34–47.57
  * 54.47–54.80
  * 67.44–68.03
* * Later 6 seeded
  * 29.36–29.85
  * 39.84–40.16
  * 34.78–34.98
  * 30.45–30.74
* * Later 6 read
  * 29.24–29.63
  * 51.63–51.84
  * 34.45–34.66
  * 34.45–34.89
:::

The ranges below cover 16 trials per provider. First records when the reader parsed the first comparable job and selected records when it parsed the validated `hello` report. Copy measures the subsequent signed HTTP import. CPU and peak memory cover the evaluator cgroup.

:::table +header
* * Measure
  * Iets
  * `nix-eval-jobs`
* * First (s)
  * 0.35–3.34
  * 0.88–2.60
* * Selected (s)
  * 25.92–133.32
  * 32.94–115.93
* * End (s)
  * 30.30–139.76
  * 125.64–338.53
* * CPU (s)
  * 151.54–377.33
  * 622.54–1032.74
* * Peak (MiB)
  * 4812–7405
  * 4686–7808
* * Copy (s)
  * 0.31–1.54
  * 0.32–4.04
:::

All 32 unpack markers appeared before observation of evaluator exit. Iets finished evaluation sooner and used less evaluator CPU in all 16 pairs. In all eight pairs that ran Iets first, the physical build launched earlier with Iets. In reverse order, Iets launched earlier twice, `nix-eval-jobs` launched earlier five times and one pair had overlapping launch intervals. In the earlier four-worker `seeded` cell, Iets finished evaluation sooner in both orders, yet `nix-eval-jobs` launched the second pair's build about 29 seconds sooner. Launch order varied despite consistently shorter Iets evaluation times. Shared host load and cache state limit conclusions about worker count or warmup.

### Measure source page residency in a guest
%%%
tag := "release-cache-matrix"
%%%

The opt-in x86-64 Linux VM tests repeat the {ref "release-build-matrix"}[full comparison] with a residency requirement. Each cell uses a fresh guest with eight virtual CPUs, 12 GiB RAM and a 24 GiB virtual disk. Run the cells serially. Use an empty directory for the extracted evidence. Nix can reuse an existing measurement when the same check is already in the store.

```
set -eu
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
for pin in earlier later; do
  for workers in 4 6; do
    for treatment in cold warm; do
      cell="$pin-$workers-$treatment"
      result=$(nix build -L --no-link --print-out-paths \
        ".#hydraJobs.nixosTests.release-cache-$cell.x86_64-linux")
      mkdir -p ".lake/release-cache/$cell"
      tar -xzf "$result/evidence.tar.gz" -C ".lake/release-cache/$cell"
    done
  done
done
```

* *Source identity.* The guest mounts a private ext4 copy read-only at the original Nix store path. Each invocation also gets a new evaluator store. Both trees must match the pinned source NAR hash. Equal file counts alone would accept a swapped revision.
* *Preparation.* The guest syncs and requests eviction for each regular file in both trees. As a negative control, it reads only the evaluator copy of `release.nix`, checks that the original remains cold and rejects that pair as warm. It evicts the private file again. For `warm` it then reads both complete trees. The host pilot has no eviction option.
* *Gate.* Before starting the clock, the driver queries `fincore` for every regular file in both trees. It requires clean pages, zero resident pages for `cold` or every page resident for `warm`. An unavailable reading fails the run. See `residency` in each `status.json` for both totals, the page size and the NAR hash. The four final `pageSamples` must also satisfy the treatment. The sweep samples files successively. A file can change residency after its reading. Executables, metadata, host storage caches and competing host work remain uncontrolled.
* *Timing.* The driver samples residency before each evaluator starts. Launch intervals bound the selected `hello` build relative to the clock reading just before evaluator wrapper launch. The driver polls for wrapper exit and reads the unpack log separately. An unpack marker observed first leaves open whether the wrapper had already exited between polls.
* *Evidence.* Each guest runs both evaluator orders and requires 79,331 jobs and 4,408 nonfatal diagnostics per stream. See `comparison/summary.json` for all six comparisons and `comparison/differences.jsonl` for differences including diagnostic text and warnings. The archive includes each original report stream, build log and the {ref "release-build-pilot"}[pilot measurements]. Null CPU, memory or compressed transfer readings remain unknown. Wire traffic is unmeasured. A successful trial covers the direct consumer of the selected `hello` report. It leaves discovery completeness and scheduling through Hydra open.

On 16 December 2026 two smaller development guests exercised the four control jobs and one deliberate diagnostic per invocation. Across both orders the earlier four-worker cold trial recorded zero resident pages per tree, and the later six-worker warm trial recorded all 87,761 pages per tree. Each tree had 56,012 regular files. All eight builds reached the unpack phase and their five-path signed transfers delivered 8,165,496 compressed NAR bytes each. A warm attempt with only 3.5 GiB guest RAM stopped before the second evaluator launch. The original tree's `.mailmap` had zero resident pages despite the prior read. The warm repeat used 6.5 GiB. These controls test the residency requirement and the build path. They do not measure a complete traversal.

*Full-stream results.* On 16 December 2026 all eight VM checks at `93062f1f` passed. Each cell ran both orders serially with four or six workers and `--max-memory-size 1280`. The pinned `SHELL`, release arguments and fresh stores followed the {ref "release-build-pilot"}[pilot] procedure apart from the stated revision, worker and cache choices. Before every evaluator invocation the driver checked 56,012 regular files per tree. Each cold sweep found zero of 87,761 pages resident and each warm sweep found all 87,761 pages resident, in both trees.

* *Agreement.* Within each revision, all 16 streams agreed by segmented name on the system, derivation and named output map for 79,331 jobs, and the system and severity for 4,408 nonfatal diagnostics. This accounts for every emitted name. Whether both providers omitted anything remains open.
* *Messages.* On each revision all 64 cross-provider pairs differed on every diagnostic text. Warning fields differed on 24–30 names for the earlier input and 25–27 names for the later one. Within each provider, diagnostic texts matched on the same revision. Across the 56 same-provider pairs per revision, warning fields differed on zero to nine names for the earlier input and zero to eight names for the later one.
* *Revision changes.* Compare the first Iets stream in each four-worker cold guest. All 83,739 names, systems and diagnostic statuses matched. Only `ivm.x86_64-linux`, `manual`, `metrics`, `release-checks`, `tarball` and `tested` changed derivations and `out` paths. The `raw` path for `metrics` changed too. All 4,408 diagnostic texts changed in this pair.

The table gives selected build launch bounds in seconds from the clock reading just before evaluator wrapper launch. Compare runs 1 and 2, then 3 and 4. All bounds round outwards.

:::table +header
* * Cell
  * 1 Iets
  * 2 `nix-eval-jobs`
  * 3 `nix-eval-jobs`
  * 4 Iets
* * Earlier 4 cold
  * 30.987–31.118
  * 26.599–26.722
  * 37.941–38.102
  * 38.658–38.836
* * Earlier 4 warm
  * 33.547–33.702
  * 25.775–25.940
  * 28.372–28.515
  * 35.487–35.645
* * Earlier 6 cold
  * 20.953–21.082
  * 22.213–22.408
  * 19.348–19.463
  * 20.326–20.447
* * Earlier 6 warm
  * 30.089–30.260
  * 21.119–21.249
  * 19.585–19.700
  * 19.360–19.500
* * Later 4 cold
  * 34.109–34.251
  * 27.491–27.613
  * 29.895–30.074
  * 31.859–32.009
* * Later 4 warm
  * 29.436–29.558
  * 24.541–24.647
  * 27.034–27.177
  * 35.382–35.564
* * Later 6 cold
  * 18.342–18.461
  * 18.067–18.199
  * 18.438–18.556
  * 19.914–20.072
* * Later 6 warm
  * 24.439–24.656
  * 28.667–28.832
  * 19.912–20.033
  * 24.825–25.020
:::

In all 16 ordered pairs Iets used less evaluator CPU. The pilot observed both the first x86-64 Linux job with a concrete `out` and evaluator exit sooner with Iets. The selected `hello` build launched earlier with `nix-eval-jobs` in 13 pairs and with Iets in three. The earlier six-worker cold cell illustrates the distinction. Iets led the first pair and `nix-eval-jobs` led the second. The guests ran at different times on a shared host, so these differences cannot be attributed to the worker count or cache treatment alone.

The next table gives ranges across 16 trials per provider. First records when the reader parsed the first x86-64 Linux job with a concrete `out`. Selected records when the reader parsed the `hello` report that matched the independently instantiated derivation and output map. Exit records when the pilot observed evaluator wrapper exit. The pilot measured CPU and peak memory in the evaluator cgroup. Import measures the subsequent signed HTTP copy. All bounds round outwards.

:::table +header
* * Measure
  * Iets
  * `nix-eval-jobs`
* * First (s)
  * 0.123–0.472
  * 0.517–0.761
* * Selected (s)
  * 18.342–38.659
  * 18.067–37.942
* * Exit observed (s)
  * 21.430–40.372
  * 71.622–132.207
* * CPU (s)
  * 119.406–192.013
  * 365.961–523.539
* * Peak (MiB)
  * 4890.988–7717.633
  * 4949.894–7892.270
* * Import (s)
  * 0.289–0.381
  * 0.290–0.502
:::

In all 32 runs the pilot observed the unpack marker before it observed evaluator exit. All trials recorded both meters and the compressed transfer count. Each trial used a fresh signing key and required verification to fail without that key. Each receiver verified the same five-path closure offline, totaling 38,515,480 NAR bytes from 8,165,496 compressed NAR body bytes. Wire traffic remains unmeasured.

*Archived measurements.* Each store path is followed by the SHA-256 digest of `evidence.tar.gz`. The archive order follows the launch table. A fresh run produces different timings and signing keys.

```
/nix/store/150pvv3y5c403q3xyrdlp6g3ysy74lmb-vm-test-run-release-cache-earlier-4-cold/evidence.tar.gz
5e6ca1c78c9bebf296ab4b74d77bb8895ce584463fddb799b38076173dbf5fe6

/nix/store/f7aixkws06wyd5gk30q3d8bdqh7msiqv-vm-test-run-release-cache-earlier-4-warm/evidence.tar.gz
e7fa7bd26cfc53b8d56074a0d7240447991f5e388ce8c25bc11f6fb85540b4c5

/nix/store/77jmkmalfl74iargxplgi8bck3y0mhls-vm-test-run-release-cache-earlier-6-cold/evidence.tar.gz
dd1408d61ba6d5d513f7de28c3a20832ebfb4178bd5935cc09cd1a03682d075d

/nix/store/xp301vhggs65qw00yp95r8gczv06xw38-vm-test-run-release-cache-earlier-6-warm/evidence.tar.gz
971cccbaf2f8c2b6fbcc9db07f865081e06d7a001e9f2fa7d675e0eb1d87df91

/nix/store/c4ch2m729qcz5qnmxlcnc5rrgf9f70gf-vm-test-run-release-cache-later-4-cold/evidence.tar.gz
d5b67fda7e36bcfac7772b47f4d2e2346169bd062e10343b4b2ff8ac40adbf32

/nix/store/2mcyyk36h5z8j49hbql7nhws95j85wnk-vm-test-run-release-cache-later-4-warm/evidence.tar.gz
1b767b0dfedc149abdf109f52b56c864810599f2e59543063c5030968844a11d

/nix/store/3yr4yvij300dc3i3phxfk7w1j8n9cf89-vm-test-run-release-cache-later-6-cold/evidence.tar.gz
9fffa672ba8a2bbf9137ffe2f802728083311dfd0142a6ff541eddfcf87d4483

/nix/store/g6w5cbj1i7cxvb74dagzdidpfnzgbwx6-vm-test-run-release-cache-later-6-warm/evidence.tar.gz
1f74a021f69a6a4b5c8361cd7339eaad78e14c1f861d6e5e8fa3bf3af72e564d
```

### Physical build start with two capacity settings

A native x86-64 Linux trial at `70dde5a9` ran Iets, `nix-eval-jobs`, `nix-eval-jobs`, Iets under each of two capacity settings. Each run used one evaluator worker, a fresh six-path store with the same Bash closure and selected derivation, an absent output and no substitutes. The unselected sibling forced eight million SHA-256 iterations without a gate. The scheduler copied all 16 reports byte for byte.

Host `/proc/uptime` readings bracketed physical launch between the Nix wrapper and the first command of the sandboxed Bash builder. The builder wrote its reading and output path to the derivation log. Bounds relative to submission allow one 10 ms tick at each end. In the first run, launch fell within 1,610–1,960 ms and seal visibility within 5,550–5,590 ms.

* With separate slots, all four runs had a Nix-valid output before a fresh journal read found one report and no seal.
* With one shared slot, all four intents appeared before seal while evaluation alone held capacity. Every wrapper read the clock after the seal was visible. The first ledger read after gateway success still found each realization grant held.

All eight launches retired and all 16 grants were released. These observations cover local queue execution and use one finite workload. The progress obligations for continuing arrivals and outages remain open.

The opt-in `scheduled-evaluator-comparison-physical` and `scheduled-evaluator-comparison-physical-shared` checks reuse both guests and both revisions of the continuous comparison. The first grants separate evaluation and build slots. The second makes both operations require the same slot. Both trust direct evaluator success for release and retain managed builder admission. Each provider uses `--workers 1 --max-memory-size 1280`. The 128 unselected variants force eight million SHA-256 iterations in total.

Read `scheduled-evaluator-physical` records within one guest boot. `holdsAfterIntent` samples the two requests after observing the intent. `openAfterHoldRead` comes from the next journal read. `launchWindowMs` brackets physical launch between the wrapper clock read and the first clock read by the sandboxed builder. The selected derivation log must name the expected `dev` path. `builderOrder` compares the padded launch and seal intervals. An overlap leaves the order unknown. The shared-slot check rejects evidence of dispatch before seal. The independent case records whichever order occurs. Both two-guest checks passed at `ecd02a1a`. In every separate-slot run the measured builder launch preceded seal visibility. In every shared-slot run it followed seal visibility. Each pair compared the same input snapshots and derived output paths.

Both ungated guests also passed at `cf2e4cad` alongside the {ref "scheduled-web-checks"}[gated capacity tests]. Across the two revisions and both evaluators, each independent-slot launch interval ended 2,180–3,690 ms before the start of its seal-observation interval. Each shared-slot launch interval started 490–650 ms after the end of its seal-observation interval. The measured intervals include padding for clock resolution. The first read after dispatch found the evaluator journal open in all four independent-slot runs and sealed in all four shared-slot runs.

The two-guest capacity checks leave discovery coverage uncertified. They exercise a selected test build without aggregate membership or realization of a Nixpkgs release. Paired scheduled tests cover paths first learned at build time.
