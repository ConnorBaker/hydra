# Run with bash from the checkout root with pinned protoc and the
# lean-grpc protocGenLean4Grpc target built.
set -eu
dir=$(dirname "$0")
"${PROTOC:-protoc}" -I "$dir" -I lean/Hydra/Agent/Grpc \
  --plugin=protoc-gen-lean4=.lake/packages/lean-grpc/.lake/build/bin/protoc-gen-lean4-grpc \
  --lean4_out="$dir" authority.proto
# Escape the Lean keyword at field declarations and name the namespace end.
sed -i -e 's/^\( *\)instance :/\1«instance» :/' \
  -e '$s/^end$/end hydra_authority_v1/' "$dir/Generated.lean"
