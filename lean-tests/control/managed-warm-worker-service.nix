{
  pkgs,
  leanRuntime,
  detachedWorker,
}:

let
  postgres = pkgs.postgresql;
  withGarage = import ./managed-publication-cache.nix { inherit pkgs; };
  timeout = "${pkgs.coreutils}/bin/timeout";
  lean = pkgs.lib.getExe (
    leanRuntime.interpreterFor [
      "lean-tests/gateways/ManagedGroupGateway.lean"
      "lean-tests/gateways/ManagedGroupInstallation.lean"
      "lean-tests/control/ManagedWarmRefresh.lean"
      "lean-tests/control/ManagedWarmScalerTakeover.lean"
      "lean-tests/gateways/ManagedWarmWorkerService.lean"
      "lean-tests/gateways/ManagedWarmAdmission.lean"
      "lean-tests/gateways/ManagedEvaluationCapacity.lean"
      "lean-tests/gateways/NamedAdmission.lean"
      "lean-tests/gateways/ScheduledRoster.lean"
      "lean-tests/control/GroupedRoster.lean"
      "lean-tests/gateways/GroupedSuccessorPoll.lean"
      "lean-tests/control/ScopedManagedGateway.lean"
    ]
  );
  producer = pkgs.writeShellScript "managed-web-report-producer" ''
    for arg in "$@"; do
      case "$arg" in
        */release.nix)
          if test -f "$arg.starts"; then echo started >> "$arg.starts"; fi
          for ((i=0; i<1200; i++)); do
            if test -f "$arg.report"; then break; fi
            ${pkgs.coreutils}/bin/sleep 0.1
          done
          test -f "$arg.report" || exit 2
          row='{"attrPath":["early"],"drvPath":"/nix/store/11111111111111111111111111111111-selected.drv","outputs":{"out":null}}'
          waitSteps=1200
          if test -f "$arg.range"; then
            waitSteps=1800
            printf '%s%4194304s\n' "$row" ""
          else
            printf '%s\n' "$row"
          fi
          if test -f "$arg.successor"; then
            for ((i=0; i<1200; i++)); do
              if ! test -f "$arg.pause"; then break; fi
              if test -f "$arg"; then exit 0; fi
              ${pkgs.coreutils}/bin/sleep 0.1
            done
            test ! -f "$arg.pause" || exit 3
            printf '%s\n' '{"attrPath":["later"],"drvPath":"/nix/store/22222222222222222222222222222222-selected.drv","outputs":{"out":null}}'
          fi
          for ((i=0; i<waitSteps; i++)); do
            if test -f "$arg"; then exit 0; fi
            ${pkgs.coreutils}/bin/sleep 0.1
          done
          ;;
      esac
    done
    exit 1
  '';
  supervisor = pkgs.writeShellScript "managed-warm-fixture-systemd-run" ''
    while [ "$#" -gt 0 ] && [ "$1" != -- ]; do shift; done
    test "$#" -gt 1 || exit 30
    shift
    exec ${pkgs.coreutils}/bin/env -i PATH= HYDRA_WARM_WORKER_FIXTURE="$HYDRA_WARM_WORKER_FIXTURE" \
      "$@" 2>> "$HYDRA_WARM_WORKER_FIXTURE/manager.log"
  '';
  nix = pkgs.writeShellScript "managed-warm-fixture-nix" ''
    set -eu
    fixture="$HYDRA_WARM_WORKER_FIXTURE"
    output=/nix/store/00000000000000000000000000000000-expected
    if test -f "$fixture/selected"; then IFS= read -r output < "$fixture/selected"; fi
    printf '%s\n' "$*" >> "$fixture/commands"
    for argument in "$@"; do
      case "$argument" in
        derivation)
          printf '{"version":4,"derivations":{"11111111111111111111111111111111-selected.drv":{"version":4,"system":"fixture-system","outputs":{"out":{"path":"%s"}},"inputs":{"drvs":{},"srcs":[]}}}}\n' "''${output##*/}"
          exit ;;
        build)
          while [ "$#" -gt 1 ] && [ "$1" != --out-link ]; do shift; done
          test "$#" -gt 1 || exit 31
          outlink="$2"
          target=""
          for last_arg in "$@"; do target="$last_arg"; done
          case "$target" in
            *.drv)
              # Input-retention GC root on the bare derivation path (not a build invocation).
              ${pkgs.coreutils}/bin/ln -sf "$target" "$outlink"
              printf '%s -> %s\n' "$outlink" "$target" >> "$fixture/input-links"
              exit 0 ;;
          esac
          printf '%s\n' "$*" >> "$fixture/entered"
          # The native lease probe deliberately leaves this action running
          # through an interrupted transfer and several new CLI processes.
          attempts=500
          if test -f "$fixture/lease-wait"; then attempts=15000; fi
          for ((attempt = 0; attempt < attempts; ++attempt)); do
            if [ -e "$fixture/finish-build" ]; then
              if test -f "$fixture/selected"; then
                # Keep a real indirect GC root until handover by the issuer.
                NIX_CONFIG='build-users-group =
                plugin-files =
                substituters =' ${pkgs.nix}/bin/nix-store --store "local?root=$fixture/source-store" \
                  --add-root "$outlink" --indirect -r "$output" >/dev/null
              else
                ${pkgs.coreutils}/bin/ln -s "$output" "$outlink"
              fi
              printf '%s\n' "$outlink" > "$fixture/output-link"
              printf '[{"drvPath":"/nix/store/11111111111111111111111111111111-selected.drv","outputs":{"out":"%s"}}]\n' "$output"
              exit
            fi
            ${pkgs.coreutils}/bin/sleep 0.02
          done
          exit 32 ;;
        path-info)
          target=""
          for last_arg in "$@"; do target="$last_arg"; done
          case "$target" in
            *.drv)
              drv_name="''${target##*/}"
              printf '{"info":{"%s":{"version":2,"storeDir":"/nix/store","narHash":"sha256-selected-drv","narSize":42,"references":[]}}}\n' "$drv_name"
              exit 0 ;;
          esac
          test -f "$fixture/output-link" || exit 33
          if test -f "$fixture/selected"; then exec ${pkgs.coreutils}/bin/cat "$fixture/info"; fi
          printf '%s\n' '{"info":{"00000000000000000000000000000000-expected":{"version":2,"storeDir":"/nix/store","narHash":"sha256-warm-fixture","narSize":54,"references":[]}}}'
          exit ;;
        store)
          body="$(${pkgs.coreutils}/bin/cat)"
          if ! test -f "$fixture/output-link"; then
            case "$body" in
              *.drv) exit 0 ;;
              *) exit 34 ;;
            esac
          fi
          exit ;;
      esac
    done
    exit 35
  '';
  nixStore = pkgs.writeShellScript "managed-warm-fixture-nix-store" ''
    set -eu
    output=/nix/store/00000000000000000000000000000000-expected
    if test -f "$HYDRA_WARM_WORKER_FIXTURE/selected"; then
      IFS= read -r output < "$HYDRA_WARM_WORKER_FIXTURE/selected"
    fi
    case "$*" in
      "--store local --query --roots -- "*.drv)
        target=""
        for last_arg in "$@"; do target="$last_arg"; done
        if test -f "$HYDRA_WARM_WORKER_FIXTURE/input-links"; then
          while IFS= read -r line; do
            link="''${line%% -> *}"
            dest="''${line#* -> }"
            if test "$dest" = "$target" && test -L "$link" && test "$(${pkgs.coreutils}/bin/readlink "$link")" = "$target"; then
              printf '%s -> %s\n' "$link" "$target"
            fi
          done < "$HYDRA_WARM_WORKER_FIXTURE/input-links"
        fi
        exit 0 ;;
    esac
    test "$*" = "--store local --query --roots -- $output" || exit 36
    IFS= read -r output_link < "$HYDRA_WARM_WORKER_FIXTURE/output-link"
    test "$(${pkgs.coreutils}/bin/readlink "$output_link")" = "$output" || exit 37
    printf '%s -> %s\n' "$output_link" "$output"
  '';
  fixtureNix = pkgs.runCommand "hydra-warm-fixture-nix-tools" { } ''
    mkdir -p "$out/bin"
    ln -s ${nix} "$out/bin/nix"
    ln -s ${nixStore} "$out/bin/nix-store"
  '';
  fixtureSystemd = pkgs.runCommand "hydra-warm-fixture-systemd" { } ''
    mkdir -p "$out/bin"
    ln -s ${supervisor} "$out/bin/systemd-run"
  '';
  # Bind each local command to its isolated store, including on restart.
  localTool =
    role: name:
    pkgs.writeShellScript "managed-${role}-${name}" ''
      set -eu
      args=()
      for arg in "$@"; do
        if test "$arg" = local; then arg="local?root=$HYDRA_ISSUE_WORK/${role}-store"; fi
        args+=("$arg")
      done
      exec ${pkgs.nix}/bin/${name} "''${args[@]}"
    '';
  localTools =
    role:
    pkgs.runCommand "managed-${role}-tools" { } ''
      mkdir -p "$out/bin"
      ln -s ${localTool role "nix"} "$out/bin/nix"
      ln -s ${localTool role "nix-store"} "$out/bin/nix-store"
    '';
  sourceTools = localTools "source";
  receiverTools = localTools "receiver";
  receiver = pkgs.callPackage leanRuntime.programs.hydra-worker.wrap { nix = receiverTools; };
  publisher = pkgs.writeShellScript "managed-copy" ''
    set -eu
    test "$1" = push
    printf '%s\n' "$2" >> "$HYDRA_ISSUE_WORK/pushes"
    ${pkgs.nix}/bin/nix copy --from "local?root=$HYDRA_ISSUE_WORK/source-store" \
      --to "local?root=$HYDRA_ISSUE_WORK/receiver-store" "$2"
    if ! test -e "$HYDRA_ISSUE_WORK/uploaded"; then
      # The copy took effect. Keep this publisher alive for the release
      # and GC checks, then lose its success before receiver installation.
      : > "$HYDRA_ISSUE_WORK/uploaded"
      for ((i=0; i<500; i++)); do
        if test -e "$HYDRA_ISSUE_WORK/drop-upload-reply"; then
          : > "$HYDRA_ISSUE_WORK/dropped-upload-reply"
          exit 42
        fi
        ${pkgs.coreutils}/bin/sleep 0.05
      done
      exit 43
    fi
  '';
  issuer = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-issuer-postgres.wrap {
    nix = sourceTools;
  };
  sender = pkgs.callPackage leanRuntime.programs.hydra-worker.wrap { nix = sourceTools; };
  setup = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-setup-postgres.wrap { };
  scaler = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-scaler-postgres.wrap { };
  adviser = pkgs.callPackage leanRuntime.programs.hydra-scheduler-highs.wrap { };
  reconciler = pkgs.callPackage leanRuntime.programs.hydra-evaluation-reconciler-postgres.wrap { };
  scheduler = pkgs.callPackage leanRuntime.programs.hydra-scheduler-postgres.wrap { };
  worker = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-worker-postgres.wrap {
    inherit detachedWorker;
    nix = fixtureNix;
    systemd = fixtureSystemd;
  };
in
pkgs.runCommand "hydra-managed-warm-worker-service" { } ''
  export TMPDIR="$PWD/warm-worker-tmp"
  startWarmCluster() {
    local root=$1
    mkdir -p "$root/pgsock"
    export PGDATA="$root/data" PGHOST="$root/pgsock" PGPORT=55432
    export PGDATABASE=postgres PGUSER=hydra_fixture
    ${timeout} --kill-after=5s 30s ${postgres}/bin/initdb \
      --no-locale --encoding=UTF8 --auth=trust --username="$PGUSER"
    trap '${timeout} --kill-after=5s 15s ${postgres}/bin/pg_ctl -w -m immediate stop || true' EXIT
    printf "listen_addresses = '%s'\nunix_socket_directories = '%s'\nport = %s\n" \
      "" "$PGHOST" "$PGPORT" >> "$PGDATA/postgresql.conf"
    ${timeout} --kill-after=5s 20s ${postgres}/bin/pg_ctl -w -l "$root/postgres.log" start
  }
  PATH=${postgres}/bin:$PATH ${timeout} --kill-after=5s 90s \
    ${pkgs.python3}/bin/python3 ${./FleetObserver.py} ${../../deploy/postgres}/fleet-observer.sql
  startWarmCluster "$TMPDIR"
  for role in plain protected; do
    ${postgres}/bin/createdb "$role"
    printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
      "$role" "$PGHOST" "$PGPORT" "$PGUSER" "$role" >> "$TMPDIR/refresh.conf"
  done
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 90s \
    ${lean} -DwarningAsError=true --run ${./ManagedWarmRefresh.lean} \
      ${postgres}/bin/psql ${pkgs.lib.getExe scheduler} "$TMPDIR/refresh.conf"
  ${pkgs.python3}/bin/python3 ${./ManagedWarmScaler.py} \
    ${pkgs.lib.getExe scaler} "$TMPDIR/refresh.conf"
  printf '[fixture]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
    "$PGHOST" "$PGPORT" "$PGUSER" "$PGDATABASE" > "$TMPDIR/service.conf"
  if ! PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 75s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmWorkerService.lean} \
      ${postgres}/bin/psql ${pkgs.lib.getExe worker} "$TMPDIR/service.conf" "$TMPDIR/worker" \
      ${pkgs.lib.getExe scheduler}; then
    for log in "$TMPDIR/worker/manager.log" "$TMPDIR/worker/commands"; do
      if [ -f "$log" ]; then ${pkgs.coreutils}/bin/cat "$log"; fi
    done
    exit 1
  fi
  mkdir -p "$TMPDIR/installation"
  for db in election static {elastic,host,lease,elected}{source,ledger,managed}; do
    ${postgres}/bin/createdb "$db"
    printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
      "$db" "$PGHOST" "$PGPORT" "$PGUSER" "$db" >> "$TMPDIR/installation/services.conf"
  done
  ${pkgs.lib.getExe pkgs.jq} '
    .rule.authority = ("hydra-journal-v1:" + ("a" * 64)) |
    .rule.name = ["build"] |
    .rule.placements[0] += {id:"local",worker:"worker",operation:"3",profile:"fixture"}
  ' ${../../examples/managed-warm-helm/setup.json} > "$TMPDIR/installation/template.json"
  ${pkgs.python3}/bin/python3 ${./ManagedWarmScalerTakeover.py} \
    "$TMPDIR/installation/services.conf" ${postgres}/bin/psql ${pkgs.lib.getExe setup} \
    ${pkgs.lib.getExe scaler} "$TMPDIR/installation/template.json" \
    ${lean} -DwarningAsError=true --run ${./ManagedWarmScalerTakeover.lean}
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 120s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmWorkerService.lean} installation \
      ${postgres}/bin/psql ${pkgs.lib.getExe setup} ${pkgs.lib.getExe scheduler} \
      "$TMPDIR/installation/services.conf" "$TMPDIR/installation/template.json" "$TMPDIR/installation"
  for role in cold retained; do
    ${postgres}/bin/createdb "$role"
    printf '[fixture]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" "$role" > "$TMPDIR/$role.conf"
    PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 120s \
      ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmWorkerService.lean} "$role" \
        ${postgres}/bin/psql ${pkgs.lib.getExe worker} "$TMPDIR/$role.conf" "$TMPDIR/$role" \
        ${pkgs.lib.getExe scheduler}
  done
  ${import ./managed-warm-local.nix {
    inherit
      pkgs
      leanRuntime
      lean
      detachedWorker
      fixtureNix
      ;
  }}
  ${postgres}/bin/createdb controlled
  printf '[fixture]\nhost=%s\nport=%s\nuser=%s\ndbname=controlled\n' \
    "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/controlled.conf"
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 90s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmWorkerService.lean} controlled \
      ${postgres}/bin/psql ${pkgs.lib.getExe worker} "$TMPDIR/controlled.conf" "$TMPDIR/controlled" \
      ${pkgs.lib.getExe scheduler}
  ${postgres}/bin/createdb planned
  printf '[fixture]\nhost=%s\nport=%s\nuser=%s\ndbname=planned\n' \
    "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/planned.conf"
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 90s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmWorkerService.lean} highs \
      ${postgres}/bin/psql ${pkgs.lib.getExe worker} "$TMPDIR/planned.conf" "$TMPDIR/planned" \
      ${pkgs.lib.getExe scheduler} ${pkgs.lib.getExe adviser}
  for db in admission strict metadata registration_progress; do
    ${postgres}/bin/createdb "$db"
    printf '[fixture]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" "$db" > "$TMPDIR/$db.conf"
  done
  ${timeout} --kill-after=5s 60s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmAdmission.lean} progress \
      ${postgres}/bin/psql "$TMPDIR/registration_progress.conf"
  HYDRA_WARM_WORKER_FIXTURE="$TMPDIR" ${timeout} --kill-after=5s 75s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmAdmission.lean} \
      ${postgres}/bin/psql "$TMPDIR/admission.conf" "$TMPDIR/strict.conf" ${nix} ${nixStore}
  ${timeout} --kill-after=5s 90s ${pkgs.python3}/bin/python3 ${./ManagedWarmMetadata.py} \
    ${lean} ${../gateways/ManagedWarmAdmission.lean} ${postgres}/bin/psql "$TMPDIR/metadata.conf" \
    ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store
  for name in idle active; do
    ${postgres}/bin/createdb "$name"
    printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
      "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$name" >> "$TMPDIR/poll.conf"
  done
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 90s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmWorkerService.lean} poll \
      ${postgres}/bin/psql ${pkgs.lib.getExe worker} "$TMPDIR/poll.conf" "$TMPDIR/poll" \
      ${pkgs.lib.getExe scheduler}
  pg=${postgres}/bin
  for name in source ledger managed original successor; do
    "$pg/createdb" "group-poll-$name"
    printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=group-poll-%s\n' \
      "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$name" >> "$TMPDIR/group-poll.conf"
  done
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 180s \
    ${lean} -DwarningAsError=true --run ${../gateways/GroupedSuccessorPoll.lean} \
      "$pg/psql" ${pkgs.lib.getExe setup} ${pkgs.lib.getExe reconciler} \
      ${pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator} ${producer} \
      "$TMPDIR/group-poll.conf" "$TMPDIR/group-poll"
  capacity="$TMPDIR/evaluation-capacity"
  # Restart only the separate evaluator-capacity databases.
  (
    startWarmCluster "$capacity"
    "$pg/psql" -c 'CREATE ROLE group_reader LOGIN; ALTER ROLE group_reader SET default_transaction_read_only=on'
    for policy in single overlap grouped; do
      for name in source ledger managed original successor; do
        "$pg/createdb" "capacity-$policy-$name"
        if test "$policy" = grouped && test "$name" != original && test "$name" != successor; then
          "$pg/psql" -d "capacity-$policy-$name" -c '
            ALTER DEFAULT PRIVILEGES GRANT USAGE ON SCHEMAS TO group_reader;
            ALTER DEFAULT PRIVILEGES GRANT SELECT ON TABLES TO group_reader'
          printf '[%s]\nhost=%s\nport=%s\nuser=group_reader\ndbname=capacity-grouped-%s\n' \
            "$name" "$PGHOST" "$PGPORT" "$name" >> "$capacity/group-reader.conf"
        fi
        printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=capacity-%s-%s\n' \
          "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$policy" "$name" >> "$capacity/$policy.conf"
      done
    done
    for suite in ordinary grouped; do
      PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 180s \
        ${lean} -DwarningAsError=true --run ${../gateways/ManagedEvaluationCapacity.lean} "$suite" \
          "$pg/psql" ${pkgs.lib.getExe setup} ${pkgs.lib.getExe reconciler} \
          ${pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator} ${producer} "$capacity" || exit $?
    done
    ${timeout} --kill-after=5s 30s "$pg/pg_ctl" -w -m fast -l "$capacity/postgres.log" restart
    ${timeout} --kill-after=5s 60s \
      ${lean} -DwarningAsError=true --run ${../gateways/ManagedEvaluationCapacity.lean} recover \
        "$pg/psql" ${pkgs.lib.getExe reconciler} "$capacity/grouped"
    ${timeout} --kill-after=5s 120s \
      ${lean} -DwarningAsError=true --run ${../gateways/ManagedGroupGateway.lean} \
        "$pg/psql" ${pkgs.lib.getExe leanRuntime.programs.hydra-web-gateway} ${pkgs.lib.getExe pkgs.curl} \
        "$capacity/grouped" "$capacity/group-reader.conf" ${producer} successor
  )
  "$pg/psql" -c 'CREATE ROLE group_reader LOGIN; ALTER ROLE group_reader SET default_transaction_read_only=on'
  installManagedGroup() {
    local suite=$1
    for name in source ledger managed journal; do
      "$pg/createdb" "$suite-$name"
      if test "$name" != journal; then
        "$pg/psql" -d "$suite-$name" -c '
          ALTER DEFAULT PRIVILEGES GRANT USAGE ON SCHEMAS TO group_reader;
          ALTER DEFAULT PRIVILEGES GRANT SELECT ON TABLES TO group_reader'
        printf '[%s]\nhost=%s\nport=%s\nuser=group_reader\ndbname=%s-%s\n' \
          "$name" "$PGHOST" "$PGPORT" "$suite" "$name" >> "$TMPDIR/$suite-reader.conf"
      fi
      printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=%s-%s\n' \
        "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$suite" "$name" >> "$TMPDIR/$suite.conf"
    done
    PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 180s \
      ${lean} -DwarningAsError=true --run ${../gateways/ManagedGroupInstallation.lean} \
        "$pg/psql" "$TMPDIR/$suite.conf" ${pkgs.lib.getExe setup} ${pkgs.lib.getExe reconciler} \
        "$TMPDIR/$suite" ${pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator} ${producer}
  }
  installManagedGroup group
  for name in source ledger managed journal; do
    "$pg/createdb" "group-cold-$name"
    printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=group-cold-%s\n' \
      "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$name" >> "$TMPDIR/group-cold.conf"
  done
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 180s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedGroupInstallation.lean} cold \
      "$pg/psql" "$TMPDIR/group-cold.conf" ${pkgs.lib.getExe setup} ${pkgs.lib.getExe reconciler} \
      ${pkgs.lib.getExe scheduler} ${pkgs.lib.getExe adviser} \
      ${pkgs.lib.getExe leanRuntime.programs.hydra-web-gateway} ${pkgs.lib.getExe pkgs.curl} \
      "$TMPDIR/group-cold" ${pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator} ${producer}
  ${timeout} --kill-after=5s 120s ${pkgs.python3}/bin/python3 ${./InspectionGuards.py} \
    "$pg/psql" ${pkgs.lib.getExe scheduler} "$TMPDIR/group-cold"
  for name in source_a ledger_a source_b ledger_b managed journal; do
    "$pg/createdb" "group-shared-$name"
    printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=group-shared-%s\n' \
      "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$name" >> "$TMPDIR/group-shared.conf"
  done
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 180s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedGroupInstallation.lean} shared \
      "$pg/psql" "$TMPDIR/group-shared.conf" ${pkgs.lib.getExe setup} ${pkgs.lib.getExe reconciler} \
      ${pkgs.lib.getExe scheduler} ${pkgs.lib.getExe adviser} \
      ${pkgs.lib.getExe leanRuntime.programs.hydra-web-gateway} ${pkgs.lib.getExe pkgs.curl} \
      "$TMPDIR/group-shared" ${pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator} ${producer}
  ${timeout} --kill-after=5s 120s ${pkgs.python3}/bin/python3 ${./FleetSnapshot.py} \
    "$pg" ${pkgs.lib.getExe setup} ${pkgs.lib.getExe reconciler} \
    ${pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator} \
    ${../../deploy/postgres}/fleet-observer.sql "$TMPDIR/group-shared"
  ${timeout} --kill-after=5s 120s \
    ${lean} -DwarningAsError=true --run ${./ManagedWarmRefresh.lean} group \
      "$pg/psql" ${pkgs.lib.getExe scheduler} "$TMPDIR/group/receipt.json"
  ${timeout} --kill-after=5s 120s \
    ${lean} -DwarningAsError=true --run ${../gateways/ManagedGroupGateway.lean} \
      "$pg/psql" ${pkgs.lib.getExe leanRuntime.programs.hydra-web-gateway} ${pkgs.lib.getExe pkgs.curl} \
      "$TMPDIR/group" "$TMPDIR/group-reader.conf" ${producer}
  for name in evaluation destination; do
    "$pg/createdb" "$name"
    printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
      "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$name" >> "$TMPDIR/roster.conf"
  done
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 180s \
    ${lean} -DwarningAsError=true --run ${../gateways/ScheduledRoster.lean} \
      "$pg/psql" "$TMPDIR/roster.conf" ${pkgs.lib.getExe reconciler} "$TMPDIR/roster" \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator} ${producer}
  for name in evaluation destination; do
    "$pg/createdb" "grouped_$name"
    printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=grouped_%s\n' \
      "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$name" >> "$TMPDIR/grouped-roster.conf"
  done
  for phase in seed resume; do
    ${timeout} --kill-after=5s 90s \
      ${lean} -DwarningAsError=true --run ${./GroupedRoster.lean} \
        "$phase" "$pg/psql" "$TMPDIR/grouped-roster.conf" "$TMPDIR/grouped-roster-pins"
  done
  scopedGateway="$TMPDIR/scoped-gateway"
  mkdir "$scopedGateway"
  for project in alpha beta; do
    for role in evaluation destination; do
      db="scoped_$project-$role"
      "$pg/createdb" "$db"
      printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
        "$role" "$PGHOST" "$PGPORT" "$PGUSER" "$db" >> "$scopedGateway/$project.conf"
    done
  done
  ${timeout} --kill-after=5s 120s \
    ${lean} -DwarningAsError=true --run ${./ScopedManagedGateway.lean} \
      "$pg/psql" ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.lib.getExe leanRuntime.programs.hydra-web-gateway} \
      ${pkgs.lib.getExe pkgs.curl} "$scopedGateway"
  "$pg/psql" -c 'CREATE ROLE web_reader LOGIN; ALTER ROLE web_reader SET default_transaction_read_only=on'
  for name in source ledger managed; do
    "$pg/createdb" "$name"
    "$pg/psql" -d "$name" -c '
      ALTER DEFAULT PRIVILEGES GRANT USAGE ON SCHEMAS TO web_reader;
      ALTER DEFAULT PRIVILEGES GRANT SELECT ON TABLES TO web_reader'
    printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
      "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$name" >> "$TMPDIR/web.conf"
    printf '[%s_ro]\nhost=%s\nport=%s\nuser=web_reader\ndbname=%s\n' \
      "$name" "$PGHOST" "$PGPORT" "$name" >> "$TMPDIR/web.conf"
  done
  # Use an isolated, stock two-path closure for the managed HTTP receipt.
  export NIX_CONF_DIR="$TMPDIR/conf" NIX_USER_CONF_FILES= XDG_CACHE_HOME="$TMPDIR/cache"
  export HYDRA_ISSUE_WORK="$TMPDIR/http" NIX_REMOTE="local?root=$TMPDIR/default"
  export NIX_CONFIG='experimental-features = nix-command
  plugin-files =
  build-users-group =
  substituters ='
  mkdir -p "$NIX_CONF_DIR" "$TMPDIR/http"
  ln -s ${sourceTools} "$TMPDIR/http/source-tools"
  sourceStore="local?root=$TMPDIR/http/source-store"
  nix=${pkgs.nix}/bin/nix
  selected=$("$nix" --store "$sourceStore" eval --eval-store "$sourceStore" --raw \
    --expr 'let dep = builtins.toFile "managed-input" "shared"; in builtins.toFile "managed-output" ("input " + dep)')
  printf '%s\n' "$selected" > "$TMPDIR/http/selected"
  "$nix" --store "$sourceStore" path-info --recursive --json --json-format 2 "$selected" > "$TMPDIR/http/info"
  PATH=${pkgs.gzip}/bin ${withGarage} ${timeout} --kill-after=5s 150s \
    ${lean} -DwarningAsError=true --run ${../gateways/NamedAdmission.lean} managed-http \
      "$pg/psql" "$TMPDIR/web.conf" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/http" \
      ${pkgs.lib.getExe leanRuntime.programs.hydra-lean-evaluator} ${producer} \
      ${pkgs.lib.getExe leanRuntime.programs.hydra-web-gateway} ${pkgs.lib.getExe pkgs.curl} \
      ${pkgs.lib.getExe scheduler} ${pkgs.lib.getExe worker} ${pkgs.lib.getExe reconciler} \
      "$nix" ${pkgs.nix}/bin/nix-store ${lean} ${../gateways/NamedAdmission.lean} \
      ${pkgs.lib.getExe issuer} ${pkgs.lib.getExe sender} ${publisher} \
      ${pkgs.lib.getExe leanRuntime.programs.hydra-publication-archive}
  installManagedGroup group-issuer
  # Independent isolated Nix store for the second enrolled placement.
  (
    export HYDRA_ISSUE_WORK="$TMPDIR/group-issue"
    mkdir -p "$HYDRA_ISSUE_WORK"
    sourceStore="local?root=$HYDRA_ISSUE_WORK/source-store"
    selected=$("$nix" --store "$sourceStore" eval --eval-store "$sourceStore" --raw \
      --expr 'let dep = builtins.toFile "managed-input" "shared"; in builtins.toFile "managed-output" ("input " + dep)')
    printf '%s\n' "$selected" > "$HYDRA_ISSUE_WORK/selected"
    "$nix" --store "$sourceStore" path-info --recursive --json --json-format 2 "$selected" > "$HYDRA_ISSUE_WORK/info"
    PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 240s \
      ${lean} -DwarningAsError=true --run ${../gateways/ManagedWarmWorkerService.lean} grouped-issue \
        "$pg/psql" ${pkgs.lib.getExe worker} ${pkgs.lib.getExe issuer} "$TMPDIR/group-issuer/receipt.json" \
        "$HYDRA_ISSUE_WORK" ${receiverTools}/bin/nix-store ${pkgs.lib.getExe receiver}
    PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 120s \
      ${lean} -DwarningAsError=true --run ${../gateways/ManagedGroupGateway.lean} \
        "$pg/psql" ${pkgs.lib.getExe leanRuntime.programs.hydra-web-gateway} ${pkgs.lib.getExe pkgs.curl} \
        "$TMPDIR/group-issuer" "$TMPDIR/group-issuer-reader.conf" ${producer} \
        "$HYDRA_ISSUE_WORK" ${receiverTools}/bin/nix-store
  )
  touch "$out"
''
