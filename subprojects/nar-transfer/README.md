# Hydra NAR transfer

The Rust library packs a stable filesystem tree into NAR chunks. It adapts the
NAR serialization and file-body FastCDC chunking from Tribuchet's
`efbdf3d82a1e869805195527d8cb106b3e47d780` revision under the MIT license. Its
caller selects the frame source and sink. The executable uses a directory of
zstd frames named by their plaintext BLAKE3 hashes.

```text
nix run .#hydra-nar-transfer -- pack TREE MANIFEST FRAMES
nix run .#hydra-nar-transfer -- need MANIFEST RECEIVER_FRAMES SHA256 BYTES
nix run .#hydra-nar-transfer -- restore MANIFEST RECEIVER_FRAMES SHA256 BYTES OUTPUT
```

Create `.lake/tmp` and set `TMPDIR="$PWD/.lake/tmp"` before invoking Nix from a
checkout. `need` lists the missing or invalid frame hashes. A caller can move
just those files over its chosen transport and retry. Obtain `SHA256` as 64 hex
digits and `BYTES` from the trusted store authority independently of the transfer.
`restore` writes to a staged file and publishes it only after checking each
frame and the complete reconstructed NAR. Existing output files cause refusal.

The binary version-one manifest starts with `HYDRAN1` followed by a zero byte,
then the 32-byte whole SHA-256 digest, an eight-byte length, and a four-byte
entry count. An entry has a 32-byte plaintext BLAKE3 hash and a four-byte
plaintext length. Integers use little-endian encoding. Entries remain in order
and may repeat. Limits are 64 GiB of NAR bytes, 1 MiB of plaintext per frame,
and 1,048,576 entries. The format is independent of the original protobuf.

Store import, signature policy, closure registration, and retention belong to
the store authority. The component operates without a build service, fleet
coordinator, or peer identity service.
