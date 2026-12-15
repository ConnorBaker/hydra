#!/usr/bin/env bash
# Run from the repository root. Build all fixtures against one snapshot.
set -euo pipefail
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
if [[ ! -r /dev/kvm || ! -w /dev/kvm ]]; then
  echo "The Lean VM checks require an accessible /dev/kvm." >&2
  exit 1
fi
# Evaluating every guest closure together can use more memory than the guests.
# Pin the Git flake once, then share its store outputs across smaller groups.
snapshot=$(mktemp -d "$TMPDIR/lean-checks.XXXXXXXX")
release_lean_snapshot() {
  if [[ -L "$snapshot/source" ]]; then
    unlink "$snapshot/source"
  fi
  rmdir "$snapshot"
}
trap release_lean_snapshot EXIT
nix flake prefetch --out-link "$snapshot/source" .
source_path=$(readlink -f "$snapshot/source")
printf 'Testing %s\n' "$source_path"
build_flags=("$@")
result=0
build_lean_checks() {
  local name
  local -a targets=()
  for name in "$@"; do
    targets+=("path:$source_path#checks.x86_64-linux.$name")
  done
  nix build -L --no-link --keep-going --max-jobs 1 "${build_flags[@]}" "${targets[@]}" || result=1
}

build_lean_checks lean-laws evaluator-comparison nar-transfer iets-inventory-journal hydra-lean-interface-client delivery-routes
build_lean_checks lean-denotation iets-evaluator evaluator-journal evaluator-registration evaluator-start
build_lean_checks managed-iets-evaluator evaluation-shards nixpkgs-release-journal
build_lean_checks jobset-gateway local-hydra stock-nix-distribution
build_lean_checks native-ingress-recovery envoy-ingress-recovery kubernetes-ingress-recovery
build_lean_checks helm-chart kubernetes-cluster
build_lean_checks kubernetes-managed-builders
build_lean_checks jobset-distribution remote-jobset-gateway realization-worker-grpc
build_lean_checks completion-history completion-failover reserved-grants
build_lean_checks scheduler-grpc scheduler-highs worker-admission worker-recovery
build_lean_checks build-ingress
build_lean_checks managed-nix-worker managed-nix-evidence
build_lean_checks postgres-native-worker-gateway postgres-external-route-gateway
build_lean_checks postgres-evidenced-worker-gateway
build_lean_checks postgres-routed-worker-gateway postgres-routed-worker-first-read
build_lean_checks postgres-routed-evidenced-worker-gateway
build_lean_checks scheduled-jobset-comparison-highs
build_lean_checks scheduled-jobset-comparison-producer-recovery
build_lean_checks scheduled-jobset-release
build_lean_checks scheduled-jobset-release-live
build_lean_checks sharded-jobset-gateway sharded-inventory-gateway
exit "$result"
