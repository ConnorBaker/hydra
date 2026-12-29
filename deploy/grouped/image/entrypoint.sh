# shellcheck shell=bash
# default.nix supplies the readonly bindings.
set -euo pipefail
store="daemon?real=/host/nix/store"
roots=/var/lib/hydra-nix

# Both Nix and Iets use the standard daemon socket and logical /nix/store.
# Only the physical store is diverted; mounting over /nix/store would hide
# this image's own binaries. No builders or public substitutes are needed.
start_pod_store() {
  local real=/nix/var/store socket=/nix/var/nix/daemon-socket/socket
  local deadline
  roots=/nix/var/roots
  store="daemon?real=$real"
  export NIX_CONFIG="$NIX_CONFIG"$'\nbuild-users-group =\nmax-jobs = 0\nbuilders =\nsubstitute = false\nsubstituters =\n'
  mkdir -p "$roots" "${socket%/*}"
  # emptyDir survives container restarts, including interrupted copies.
  if [[ ! -d $real ]]; then
    local -a paths
    mapfile -t paths < "$POD_CLOSURE/store-paths"
    mkdir -p "$real.new"
    chmod -R u+w "$real.new"
    cp -a --no-preserve=ownership -t "$real.new" -- "${paths[@]}"
    mv "$real.new" "$real"
  fi
  nix-store --store "local?real=$real" --load-db < "$POD_CLOSURE/registration"
  rm -f "$socket"
  deadline=$((SECONDS + 60))
  /bin/nix-daemon --store "local?real=$real" >&2 &
  daemon_pid=$!
  # Iets takes the literal daemon URL. Nix CLI operations below additionally
  # need the physical store path when reading NARs from the filesystem.
  export NIX_REMOTE=daemon
  while [[ ! -S $socket ]]; do
    if (( SECONDS >= deadline )) || ! kill -0 "$daemon_pid"; then
      echo "Pod Nix daemon failed to start." >&2
      exit 1
    fi
    sleep 1
  done
  nix-store --store "$store" --check-validity "$BASH_IN" "$COREUTILS_IN" "$SOURCES_DIR"
}

prepare_store() {
  local deadline=$((SECONDS + 600)) lane invalid
  if [[ -n $POD_CLOSURE ]]; then
    start_pod_store
  else
    while [[ ! -S /nix/var/nix/daemon-socket/socket ]]; do
      (( SECONDS < deadline )) || { echo "Host Nix daemon socket did not appear." >&2; exit 1; }
      sleep 2
    done
    invalid=$(nix-store --store "$store" --check-validity --print-invalid "$BASH_IN" "$COREUTILS_IN")
    if [[ -n $invalid ]]; then
      nix copy --from https://cache.nixos.org --to "$store" "$BASH_IN" "$COREUTILS_IN" >&2
    fi
  fi
  for lane in "${JOBS[@]}"; do
    nix-instantiate --store "$store" --impure \
      --add-root "$roots/hydra-$lane.drv" \
      "$SOURCES_DIR/$lane.nix" -A ci.job
  done
}

# Verify the bytes actually received (including the final newline) before
# opening either journal or invoking setup. Do not re-render B in the image.
writer_request() {
  work=$1; shift
  [[ $# == 2 && $2 =~ ^[0-9a-f]{64}$ ]] || return 1
  umask 077
  mkdir -p "$work" || return 1
  cat > "$work/input.json" || return 1
  input=$(sha256sum < "$work/input.json" | cut -d ' ' -f1) || return 1
  [[ $input == "$2" ]] || { echo "Incomplete $1 request." >&2; return 1; }
  jq --stream -cse -f "$FLEET_OBJECT" "$work/input.json" >/dev/null
}

# No ambient libpq route (including PGHOSTADDR) may shadow the mounted services.
observe() (
  unset "${!PG@}"
  export PGSERVICEFILE=/run/hydra/postgres/pg_service.conf
  exec /bin/bash "$OBSERVE" "$@"
)

case "${1:-}" in
  sources-v2)
    if [[ $# == 2 && $2 == cloud-store-v1 ]]; then
      [[ -n $POD_CLOSURE && -r $POD_CLOSURE/registration && -s $POD_CLOSURE/store-paths && -x /bin/rclone && -x /bin/nix-daemon ]]
      printf '%s\n' '{"cloud":"cloud-store-v1"}'
      exit 0
    fi
    # Older images ignore trailing arguments and return the ordinary source
    # manifest. Only this exact affirmative response negotiates staged setup.
    if [[ $# == 2 && $2 == bootstrap-staged-v1 ]]; then
      printf '%s\n' '{"bootstrap":"staged-v1"}'
      exit 0
    fi
    jq -n --arg dir "$SOURCES_DIR" --argjson opts "$EVALUATION_ARGS" '
      {registration: "registration-v2", sources: {
        a: { source: ($dir + "/a.nix"), evaluationArgs: $opts },
        b: { source: ($dir + "/b.nix"), evaluationArgs: $opts }
      }}'
    ;;
  prepare-store)
    prepare_store >/dev/null
    ;;
  staging-cache)
    key="${HYDRA_STAGING_SIGNING_KEY:-/run/hydra-staging/signing-key}"
    [[ -r "$key" ]] || { echo "Missing staging signing key at $key" >&2; exit 1; }
    cache_dir=/tmp/staging-cache
    mkdir -p "$cache_dir"
    # Run in this shell: retain the portable daemon PID and propagate a
    # failed preparation even if it printed both roots before failing.
    derivations=/tmp/derivations
    if [[ -n $POD_CLOSURE ]]; then derivations=/nix/var/derivations; fi
    prepare_store > "$derivations"
    mapfile -t drvs < "$derivations"
    [[ ${#drvs[@]} == "${#JOBS[@]}" ]]
    nix-store --store "$store" --check-validity "${drvs[@]}"
    target="file://$cache_dir?secret-key=$key&compression=none"
    nix copy --derivation --from "$store" --to "$target" "${drvs[@]}"
    nix copy --from "$store" --to "$target" "$BASH_IN" "$COREUTILS_IN"
    if [[ -n $POD_CLOSURE ]]; then kill "$daemon_pid"; fi
    exec nginx -e stderr -c "$STAGING_NGINX"
    ;;
  evaluator)
    if [[ -n $POD_CLOSURE ]]; then prepare_store >/dev/null; fi
    exec hydra-evaluator-worker --serve-postgres "${HYDRA_EVALUATOR_CONFIG:-/run/hydra/evaluator/evaluator.json}" 0.0.0.0:20060
    ;;
  observe-fleet)
    shift
    observe "$@"
    ;;
  bootstrap-fleet-a-v1|bootstrap-fleet-b-v1)
    writer_request /tmp/bootstrap "$@" || exit 1
    exec hydra-fleet-initialize "$1" "$work/input.json"
    ;;
  install-rosters)
    writer_request /tmp/roster "$@" || exit 1
    # Never start a writer without a place to record its witness. Only
    # publish after both the initializer and independent observation succeed.
    [[ -f /dev/termination-log && -w /dev/termination-log ]]
    hydra-fleet-initialize "$1" "$work/input.json" || exit
    scopes=$(observe roster | sha256sum | cut -d ' ' -f1) || exit
    printf '%s:%s' "$input" "$scopes" > /dev/termination-log
    ;;
  recover-cache)
    trigger_id="${2:?Supply TRIGGER_ID}"
    mkdir -p /nix/store /nix/var/nix/db /tmp/recovery
    nix-store --store local --init
    cat > /tmp/recover-profile.json
    exec hydra-managed-warm-issuer-postgres --recover-published-from-cache /tmp/recover-profile.json "$trigger_id"
    ;;
  *)
    echo "usage: hydra-fleet {sources-v2 [bootstrap-staged-v1|cloud-store-v1]|prepare-store|staging-cache|evaluator|observe-fleet|bootstrap-fleet-a-v1 INPUT_SHA256|bootstrap-fleet-b-v1 INPUT_SHA256|install-rosters INPUT_SHA256|recover-cache TRIGGER_ID}" >&2
    exit 2
    ;;
esac
