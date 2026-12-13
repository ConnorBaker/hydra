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

`evaluator-comparison` runs the pinned `iets eval-jobs` and `nix-eval-jobs` on two immutable source revisions. It uses one worker per invocation, the same memory option and `--no-instantiate`. Each revision has four positive reports and one nonfatal diagnostic.

The literal name `early.job` and the two segments `early`, `job` must remain distinct. Compare the system, derivation and output mapping by name, including a content-addressed output with an unresolved path. Only the literal dotted job changes on the second revision. Preserve each diagnostic's text while comparing its location, severity and cause.

For each revision, the test runs Iets then nix-eval-jobs, then repeats in reverse order. All eight timed invocations run serially and share an initially fresh test store and XDG cache. The fixture disables the Iets cache, substitution and import from derivation. Run `nix build --no-link -L .#checks.x86_64-linux.evaluator-comparison` and add `--rebuild` for fresh samples after a cached build.

## Read the timing and CPU samples

After the comparisons succeed, each timed invocation contributes one `evaluator-sample` JSON record on standard error. It records the command arguments, unique and duplicate report counts and monotonic times from before process startup. `firstReportNs` includes parsing and ingestion of the first new report, which can be a job or a diagnostic.

For newly accepted `x86_64-linux` jobs with nonempty derivation and output paths, `firstKnownOutNs` measures time to the first known `out` and `selectedDevNs` measures time to the literal `early.job` job's `dev`. The field `elapsedNs` measures time through process exit and stream draining. `localSealNs` also includes closing the in-memory report table. These samples exclude durable sealing, handoff and realization.

`waitedChildTicks` gives user and system CPU ticks from the driver's `/proc/self/stat` counters for children it waited for. The fixture assumes no concurrent child waits. Daemon work and detached descendants can escape accounting. Use `ticksPerSecond` to convert ticks. A zero delta can mean less than one tick. Missing or decreasing counters or a missing clock rate yield null with a reason. Cache warmth is unknown. The test sets no speed threshold and measures no peak memory.

# Starting work from an open producer
%%%
tag := "check-open-producer"
%%%

In a separate case the gateway acknowledges a trigger before either evaluator is available. The replacement gateway selects a different provider for new work. Both authorities remain configured. The old operation reaches the original provider once, and a fresh operation reaches the replacement once. The ordinary `lean-laws` case uses controlled reports. The comparison check runs both pinned executables. These cases establish finite observations and route recovery. They leave source transfer, certified coverage and comparative cost open.

The `iets-evaluator` check runs the {bpref "single-job-controller"}[one-shot controller] with native `iets`. A report for `ci.job` starts a worker that realizes `out` in the daemon store.

The worker compares the report with the recursive derivation document and checks the output's closure, including its requested `dev` dependency, before releasing the pipe that holds the next evaluation report. A separate comparison checks that `hydra-run controller` preserves the supplied source and selection and returns the same derivation and named output as a direct request in that store.

In the {bpref "nix-derivation-handoff"}[separate-store handoff], `iets` reports an admitted derivation registered in the evaluation store. At admission, the isolated build store has neither the derivation nor its selected output, and the evaluation store has not realized that output. The worker stages the derivation and realizes `out` only in the build store.

Before releasing evaluation, the fixture compares the staged derivation's bytes and reported requisite paths, checks the output's reference to `dev`, and reads the contents of both output objects. The fixture uses two local stores in the same namespace with substitutions and remote builders disabled.

For the handoff, the guest signs the fixture builder's closure and passes the public key only to the test invocation. The earlier signed VM run exercised this configured trust with Nix signature validation enabled.

A controlled producer tests delivery before exit and cleanup after an invalid report or a callback failure. The {bpref "iets-report-stream"}[stream adapter] drains stderr concurrently. Its failure report retains the last 64 KiB before decoding and marks truncated diagnostics. The {bpref "iets-discovery-refinement"}[evaluator correspondence] still needs an account of source identity and which scopes a terminal observation covers.

Another gated report declares `out` with an unresolved path. The worker follows the producer's realized output to the generated derivation, then compares the composed lookup with the nested Nix build. It checks that a distinct destination lacks the final artifact, copies the artifact, and checks the exact three-path closure, the two reference edges, and file contents in both stores before releasing the gate.

This exercises the {bpref "job-output-to-store"}[job-to-store obligation] with one selection, one generated hop, and one transfer. The general argument still needs coherent observations and any retention promise specified by the destination contract.

The same fixture runs the {bpref "nix-exact-publication-selection"}[exact selection and receiving check] on the real generated build. It verifies the generated derivation and output NARs in the origin store, then verifies the output and its closure in the separate store.

The checker rejects a missing requested output, a capture for the wrong observation, and a capture that contains a reference but omits the selected root. An injected metadata table preserves the exact root and still passes the closure check after substituting a dependency's identity. Comparing its rows to the origin rejects the substitution. The fixture uses an isolated signing key for the Bash build dependencies.

## Separate store registration from cache reuse

The `lean-denotation` VM exercises {bpref "nix-store-queries"}[store queries] through the daemon on a three-object chain, a leaf, and an unregistered path. The `lean-laws` check verifies acceptance of the complete closure and rejection of a shallow view using an abstract three-object chain.

Focused checks with pinned Iets and an isolated cache root observed a cold compiled IR write and a warm IR load, with the same unordered set of reports. The packaged `hydra-run controller` created an IR entry with default cache settings and respected `IETS_CACHE=false`. Another process read a NAR-pinned tarball from the fetched-input store after the original archive was removed, while the evaluation caches were disabled.

In an isolated daemon, the default evaluation registered the reported derivation without realizing its outputs. The `--no-instantiate` run reported the same identity without registering it. These checks distinguish input availability, compilation reuse, and store registration from journal replay.

A private-daemon check registered a source path that the Iets process could not read at its logical store location. Selecting that daemon as the evaluation store left the raw-file evaluation unable to open its input. With the same source bytes supplied at a locally readable path and the same daemon selected, Iets emitted a report and registered the resulting derivation.

# Building an existing derivation with Iets
%%%
tag := "iets-grpc-direct-check"
%%%

The x86-64 Linux run of the opt-in `iets-grpc-direct` test used two guests with 2 GiB each. On the client, `nix-instantiate` creates a derivation with outputs `out` and `dev` and a fresh input file. The worker already has Bash but lacks the derivation and input. Neither guest has either output. Substitution is disabled.

Pinned Iets runs `plumbing build` with its native gRPC client, executable fallback disabled and the local daemon route unavailable. The command must fail before the worker service starts. With the standalone {ref "nix-grpc-store-deployment"}[store server] running, require `AddMultipleToStore` and `BuildDerivation` for the submitted work. Check the uploaded files, worker build log, selected bytes and input reference. Iets reports only `dev`. The first successful call must leave both outputs absent from the client store and produce no `FetchNars`.

Repeat with `--fetch-to /run/fetched`. Require `FetchNars` and no additional `BuildDerivation`. Only the selected file appears in that directory. Its bytes still contain the input store path. Neither output is registered or present in the client store. In the two-guest probe the server logged two uploaded paths, two build outputs and one fetched path. The test uses plaintext inside the isolated VM network. It exercises no Hydra grant, farm deployment or niks3 publication.

# Compare an external builder

The `tribuchet-realization` comparison exercised Tribuchet's static external-builder path with the pinned Nix daemon. It checked a cold input on the worker, the selected `debug` bytes at the initiating daemon, and the recorded worker result. The {ref "distribution-study"}[component study] uses those observations to identify extraction boundaries. Reproduce this opt-in comparison with `nix build -L --no-link .#hydraJobs.nixosTests.tribuchet-realization.x86_64-linux`.
