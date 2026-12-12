# Hydra NAR transfer

Use `hydra-nar-transfer` to reconstruct a Nix archive (NAR) from reusable compressed frames.
The tool runs independently of the build service.
You choose how to move the manifest and frames.
The store authority handles import, signature policy, closure registration and retention.

## Pack a stable tree

Run the commands from the Hydra checkout, replacing uppercase arguments with your paths and expected values.
Keep the manifest and frames outside the input tree.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-nar-transfer -- pack TREE MANIFEST FRAMES
```

`pack` creates a new manifest and writes zstd frames named by the BLAKE3 hashes of their uncompressed contents.
It also prints the NAR digest and byte count.

## Transfer missing frames and restore

Send the manifest to the receiver.
Obtain the expected NAR `SHA256` (64 hexadecimal digits) and `BYTES` (decimal length) independently from the trusted store authority.

```sh
nix run .#hydra-nar-transfer -- need MANIFEST RECEIVER_FRAMES SHA256 BYTES
```

`need` prints one hash per missing or invalid frame.
Copy those files from `FRAMES` to `RECEIVER_FRAMES` and repeat until the command succeeds with no output.

```sh
nix run .#hydra-nar-transfer -- restore MANIFEST RECEIVER_FRAMES SHA256 BYTES OUTPUT
```

`restore` verifies each frame and the complete NAR in a staged file before publishing it at `OUTPUT`.
It refuses to overwrite an existing file.

## Manifest format

The version-one binary manifest begins with `HYDRAN1` and a zero byte, followed by the 32-byte NAR SHA-256 digest, an eight-byte length and a four-byte entry count.
Each ordered entry contains a 32-byte plaintext BLAKE3 hash and a four-byte plaintext length.
Entries may repeat.
Integers use little-endian encoding.
Limits are 64 GiB per NAR, 1 MiB of plaintext per frame and 1,048,576 entries.

The [Rust library](./src/lib.rs) adapts Tribuchet’s NAR serializer and file-body FastCDC chunking from revision `efbdf3d82a1e869805195527d8cb106b3e47d780` under the [MIT license](./LICENSE).
The manifest format is independent of Tribuchet’s protobuf.
See the [Tribuchet benchmark](../../benchmarks/tribuchet-transfer/README.md) for local cache reuse measurements.
