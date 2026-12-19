{
  pkgs,
  leanRuntime,
  lean,
  detachedWorker,
  fixtureNix,
}:

let
  inherit (pkgs.lib) getExe;
  postgres = pkgs.postgresql;
  manager = pkgs.callPackage ../../packages/substrates/nix/implementations/linux-process/package.nix { };
  # Only the fake store needs a fixture directory. Both scoped subprocesses
  # discard the inherited environment, so supply it from the test cwd.
  store = pkgs.runCommand "warm-local-fixture-store" { } ''
    mkdir -p "$out/bin"
    for command in nix nix-store; do
      cat > "$out/bin/$command" <<SCRIPT
    #!${pkgs.bash}/bin/bash
    export HYDRA_WARM_WORKER_FIXTURE="\$PWD"
    exec ${fixtureNix}/bin/$command "\$@"
    SCRIPT
      chmod +x "$out/bin/$command"
    done
  '';
  observed = pkgs.writeShellScriptBin "observed-executor" ''
    if ${getExe detachedWorker} "$@"; then exit 0; fi
    : > executor-failed
    exit 1
  '';
  controlled = pkgs.writeShellScriptBin "controlled-manager" ''
    set -eu
    if [[ "$1" = check && -e incompatible ]]; then echo incompatible; exit 0; fi
    if [[ "$1" != join || ! -e interrupt ]]; then exec ${getExe manager} "$@"; fi
    ${getExe manager} "$@" &
    child=$!
    while [[ ! -e entered ]]; do ${pkgs.coreutils}/bin/sleep 0.01; done
    kill -KILL "$child"
    wait "$child" || test "$?" = 137
    : > interrupted
    exit 1
  '';
  worker = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-worker-postgres.wrapLocal {
    detachedWorker = observed;
    nix = store;
    processManager = controlled;
  };
  start = pkgs.writeShellScript "warm-local-start" ''
    cd "$HYDRA_WARM_WORKER_FIXTURE" || exit 1
    exec ${getExe worker} "$@"
  '';
in
''
  for role in scoped interrupted; do
    ${postgres}/bin/createdb "$role"
    printf '[fixture]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" "$role" > "$TMPDIR/$role.conf"
    mkdir "$TMPDIR/$role"
    if [[ "$role" = interrupted ]]; then touch "$TMPDIR/$role/interrupt"; fi
    PATH=${pkgs.gzip}/bin ${pkgs.coreutils}/bin/timeout --kill-after=5s 180s \
      ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmWorkerService.lean} \
        ${postgres}/bin/psql ${start} "$TMPDIR/$role.conf" "$TMPDIR/$role"
  done
  touch "$TMPDIR/scoped/incompatible"
  if HYDRA_WORKER_INSTANCE=test HYDRA_WARM_WORKER_FIXTURE="$TMPDIR/scoped" \
    ${pkgs.coreutils}/bin/timeout 10s ${start} "$TMPDIR/scoped/worker.json" 2>"$TMPDIR/probe.log"; then
    exit 1
  fi
  grep -F 'local process manager unavailable' "$TMPDIR/probe.log"
''
