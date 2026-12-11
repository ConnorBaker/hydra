# Tribuchet transfer benchmark

This opt-in Linux benchmark builds a driver inside the pinned Tribuchet Cargo workspace. It uses the upstream NAR serializer, FastCDC chunker, and disk chunk cache. Nix resolves the upstream dependencies and Cargo lockfile from Hydra's Tribuchet flake input.

Run from Hydra's checkout, with a local Tribuchet clone containing its integration history.

```sh
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
nix run .#tribuchet-transfer-benchmark -- ../tribuchet > _out/tribuchet-transfer.jsonl
```

Each trial starts with an empty 128 MiB chunk cache, encodes a base tree, repeats it, encodes the changed tree, then repeats the changed tree. The cases are a small change across adjacent Tribuchet revisions, a larger change from the upstream common ancestor, and a generated rename and insertion in an 8 MiB file.

The pinned `nix-store --dump` supplies independent reference bytes. The benchmark checks that both methods reconstruct those bytes exactly and that exact replay sends zero chunk payload. It reports raw, whole-NAR compressed, cached, and newly required compressed bytes, plus median process CPU and elapsed microseconds over five trials.

Both methods use zstd level 3. Whole-NAR timings include compression and decompression of the reference NAR in memory. Chunk timings include packing, hashing, disk cache access, frame compression or read, and verified reconstruction. Payload counts compressed frame bytes. The measurement stops at local reconstruction, before any network exchange or Nix daemon import. A store that already has the exact path can skip a replay with either method.
