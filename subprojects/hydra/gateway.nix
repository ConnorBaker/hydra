{
  pkgs,
  hydra,
  leanRuntime,
  iets,
  nixTools ? pkgs.nix,
  direct ? false,
}:

let
  remoteOnly = script: pkgs.lib.optionalString (!direct) (pkgs.lib.removeSuffix "\n" script);
  gateway = pkgs.lib.getExe (
    if direct then
      leanRuntime.components.hydra-direct-gateway
    else
      leanRuntime.components.hydra-web-gateway
  );
in
pkgs.writeShellApplication {
  name = "hydra-web";
  inheritPath = false;
  runtimeInputs = [
    pkgs.coreutils
    pkgs.curl
    pkgs.gitMinimal
  ]
  ++ pkgs.lib.optional (!direct) pkgs.gzip;

  text = ''
    usage() {
      printf 'Usage: hydra-web CONFIG [WEB-PORT [GATEWAY-PORT]]\n'
      ${remoteOnly "printf '       hydra-web --reconcile CONFIG (no listeners)\\n'"}
      ${remoteOnly "printf '       hydra-web --audit-shard-inventory CONFIG PROJECT JOBSET TRIGGER\\n'"}
      ${remoteOnly "printf '       hydra-web --provision-notifications ABSOLUTE_DATABASE\\n'"}
      ${remoteOnly "printf '       hydra-web --provision-postgres-notifications SERVICE_FILE SERVICE\\n'"}
      ${remoteOnly "printf '       hydra-web --provision-postgres-notification-source CONFIG\\n'"}
      ${remoteOnly "printf 'Set remote.headlessReconciliation to true for separate reconciliation.\\n'"}
      ${remoteOnly "printf 'Requires PostgreSQL, evaluator admission and a fixed native worker with reservations.\\n'"}
      ${remoteOnly "printf 'For remote.plannedRealization configure realizationPlanner only on --reconcile.\\n'"}
    }

    if [[ $# == 1 && ( $1 == --help || $1 == -h ) ]]; then
      usage
      exit 0
    fi
    ${remoteOnly ''
      audit=()
      if [[ ''${1:-} == --audit-shard-inventory ]]; then
        if (( $# != 5 )); then
          usage >&2
          exit 2
        fi
        audit=("$@")
        set -- "$2"
      fi
    ''}
    if (( $# < 1 || $# > 3 )); then
      usage >&2
      exit 2
    fi

    ${remoteOnly ''
      if [[ $1 == --provision-notifications || $1 == --provision-postgres-notification-source ]]; then
        if [[ $# != 2 ]]; then
          usage >&2
          exit 2
        fi
        umask 077
        export HYDRA_WEB_SQLITE=${pkgs.sqlite}/bin/sqlite3
        export HYDRA_WEB_PSQL=${pkgs.postgresql_17}/bin/psql
        exec ${gateway} "$@"
      fi
      if [[ $1 == --provision-postgres-notifications ]]; then
        if [[ $# != 3 ]]; then
          usage >&2
          exit 2
        fi
        umask 077
        export HYDRA_WEB_PSQL=${pkgs.postgresql_17}/bin/psql
        exec ${gateway} "$@"
      fi
      reconcile=false
      if [[ $1 == --reconcile ]]; then
        if [[ $# != 2 ]]; then
          usage >&2
          exit 2
        fi
        shift
        reconcile=true
      fi
    ''}
    config=$1
    if [[ $config == -* ]]; then
      usage >&2
      exit 2
    fi
    if [[ ! -f "$config" || ! -r "$config" ]]; then
      printf 'hydra-web: cannot read configuration %s\n' "$config" >&2
      exit 2
    fi
    umask 077
    export HYDRA_WEB_IETS=${pkgs.lib.getExe iets}
    export HYDRA_WEB_NIX=${nixTools}/bin/nix
    export HYDRA_WEB_NIX_STORE=${nixTools}/bin/nix-store
    ${remoteOnly ''
      export HYDRA_WEB_SQLITE=${pkgs.sqlite}/bin/sqlite3
      export HYDRA_WEB_PSQL=${pkgs.postgresql_17}/bin/psql
    ''}
    export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
    export NIX_SSL_CERT_FILE="''${NIX_SSL_CERT_FILE:-${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt}"
    export IETS_NIX_FALLBACK="''${IETS_NIX_FALLBACK:-never}"

    ${remoteOnly ''
      if (( ''${#audit[@]} )); then
        exec ${gateway} "''${audit[@]}"
      fi
      if [[ $reconcile == true ]]; then
        exec ${gateway} --reconcile "$config"
      fi
    ''}

    web_port=''${2:-3000}
    gateway_port=''${3:-8089}
    valid_port() {
      [[ $1 =~ ^[1-9][0-9]{0,4}$ ]] && (( $1 <= 65535 ))
    }
    if ! valid_port "$web_port" || ! valid_port "$gateway_port" || [[ $web_port == "$gateway_port" ]]; then
      printf 'hydra-web: choose two different TCP ports between 1 and 65535\n' >&2
      exit 2
    fi

    export HYDRA_DATA="''${HYDRA_WEB_STATE_DIR:-''${XDG_STATE_HOME:-$HOME/.local/state}/hydra-web}"
    mkdir -p "$HYDRA_DATA/www"
    export HYDRA_JOBSET_GATEWAY_ONLY=1
    export HYDRA_JOBSET_GATEWAY_ENDPOINT="http://127.0.0.1:$gateway_port"

    children=()
    cleanup() {
      if (( ''${#children[@]} > 0 )); then
        kill "''${children[@]}" 2>/dev/null || true
        wait "''${children[@]}" 2>/dev/null || true
      fi
    }
    trap cleanup EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM

    printf 'Starting %s on 127.0.0.1:%s.\n' '${baseNameOf gateway}' "$gateway_port"
    ${gateway} "$config" "$gateway_port" &
    gateway_pid=$!
    children+=("$gateway_pid")

    ready=false
    for ((attempt = 0; attempt < 40; attempt++)); do
      if ! kill -0 "$gateway_pid" 2>/dev/null; then
        wait "$gateway_pid" || exit $?
        break
      fi
      if curl --noproxy '*' --fail --silent --max-time 0.5 \
          "$HYDRA_JOBSET_GATEWAY_ENDPOINT/api/v1/jobsets" >/dev/null; then
        ready=true
        break
      fi
      sleep 0.1
    done
    if [[ $ready != true ]]; then
      printf 'hydra-web: the jobset gateway did not become ready\n' >&2
      exit 1
    fi

    printf 'Starting the Hydra web UI at http://127.0.0.1:%s/\n' "$web_port"
    ${hydra}/bin/hydra-server --host 127.0.0.1 --port "$web_port" &
    children+=("$!")
    wait -n "''${children[@]}"
  '';
}
