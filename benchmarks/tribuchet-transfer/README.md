# Tribuchet transfer benchmark

How many compressed bytes can a local chunk cache reuse after a tree changes?
This opt-in Linux benchmark compares Tribuchet’s chunker with whole-archive compression.
For Hydra’s standalone pack and restore commands, see [Hydra NAR transfer](../../subprojects/nar-transfer/README.md).

## Run the benchmark

From the Hydra checkout, point the command at a local Tribuchet clone containing the four commits in [`REVISIONS`](./run.py).
The clone supplies the input trees.
Hydra’s pinned Tribuchet flake input supplies the Cargo workspace, lockfile, NAR serializer, FastCDC chunker and disk cache.

```sh
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
nix run .#tribuchet-transfer-benchmark -- ../tribuchet > _out/tribuchet-transfer.jsonl
```

## Read the results

Each JSON line identifies a fixture and a sample.
The fixtures cover adjacent revisions (`adjacent`), a larger change from the upstream common ancestor (`distant`) and a generated rename and edits to an 8 MiB file (`shift`).
Each trial starts with an empty 128 MiB cache and runs `initial`, `repeated`, `changed` and `repeated-change` in order.

For `changed`, compare `missing_zstd` (new compressed frames) with `whole_zstd` (the entire compressed NAR).
Both use zstd level 3.
`raw` is the NAR length, `missing_raw` is the uncompressed length of missed chunks and `cached_zstd` counts compressed bytes read from the cache.
The [probe](./probe/probe.rs) checks both reconstructions against the pinned `nix-store --dump`.
The driver requires zero missing frame bytes on both exact replays and consistent byte counts across five trials.

Timing fields ending in `_us` report median elapsed or process CPU microseconds.
Whole-NAR timings cover in-memory compression and decompression of the reference bytes.
Chunk timings include packing, hashing, cache access, frame compression or retrieval and verified reconstruction.
Neither includes network exchange or daemon import.
A store that already has the exact path can skip a replay with either method.
