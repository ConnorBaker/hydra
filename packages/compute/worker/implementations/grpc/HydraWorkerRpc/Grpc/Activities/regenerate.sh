# Run with bash from the checkout root with pinned protoc and the
# lean-grpc protocGenLean4Grpc target built.
set -eu
dir=$(dirname "$0")
"${PROTOC:-protoc}" -I "$dir" \
  --plugin=protoc-gen-lean4=.lake/packages/lean-grpc/.lake/build/bin/protoc-gen-lean4-grpc \
  --lean4_out="$dir" activities.proto
# The Lean parser requires a named end for this generated namespace.
sed -i '$s/^end$/end hydra_activities_v1/' "$dir/Generated.lean"
