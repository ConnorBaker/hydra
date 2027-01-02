{
  pkgs,
  leanRuntime,
  iets,
}:

let
  leanLibrary = leanRuntime.productionLibrary;
  gatewayPerl = pkgs.perl.withPackages (ps: [
    ps.LWP
    ps.JSONMaybeXS
  ]);
  inherit (leanRuntime) programs;
  workspace = import ../packaging/lean/workspace.nix { inherit (pkgs) lib; };
  roots = map (target: target.root or target.name) workspace.programs;
  fixtures = import ./lib/fixtures.nix { inherit pkgs; };
  hydraFixture = pkgs.linkFarm "hydra-fixture-py" [
    {
      name = "hydra_fixture.py";
      path = ./hydra_fixture.py;
    }
  ];
  inherit (fixtures)
    mkGateWait
    loseNamedGrant
    interruptInbox
    openSourceProducer
    earlyReportProducer
    preReportBarrierProducer
    prefixReportProducer
    failedSuccessorProducer
    pauseSuccessor
    largeDiagnostic
    pauseSubscriberEdit
    replaceSharedPool
    boundedRegistrationReads
    deadlineClient
    dropPostgresReply
    dropLaunchReply
    dropNativeInsertReply
    managedWorkerSystemd
    managedWorkerNix
    issuerNix
    cleanWorkerManager
    warmEntryManager
    warmEntryCommand
    ;
  plannerOracle = import ../nixos-tests/planner-gate.nix { inherit pkgs; };
  runNativeWorkerGateway = mode: ''
    mkdir "$TMPDIR/native-worker-${mode}-web"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./control/NativeWorkerGateway.py} --${mode} \
      ${
        pkgs.lib.optionalString (
          mode == "planned-published"
        ) "${pkgs.lib.getExe programs.hydra-scheduler} ${plannerOracle}"
      } \
      ${pkgs.lib.getExe programs.hydra-web-gateway} ${pkgs.lib.getExe programs.hydra-lean-evaluator} \
      ${pkgs.lib.getExe programs.hydra-worker} ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
      ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/native-worker-${mode}-web"
  '';
  retainedPublication = pkgs.runCommand "hydra-retained-publication" { } ''
    export TMPDIR="$PWD/lean-tmp"
    mkdir -p "$TMPDIR"
    ${runNativeWorkerGateway "published"}
    touch "$out"
  '';
  runBuildNotifications = ''
    mkdir "$TMPDIR/build-notifications"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./control/BuildNotifications.py} ${./control/NativeWorkerGateway.py} \
      ${pkgs.lib.getExe programs.hydra-web-gateway} ${pkgs.lib.getExe programs.hydra-lean-evaluator} \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store \
      ${pkgs.bash}/bin/bash ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/build-notifications"
  '';
  buildNotifications = pkgs.runCommand "hydra-build-notifications" { } ''
    export TMPDIR="$PWD/lean-tmp"
    mkdir -p "$TMPDIR"
    ${runBuildNotifications}
    touch "$out"
  '';
  packagedWorker = pkgs.callPackage programs.hydra-worker.wrap { };
  runWorkerRouteCheck = ''
    mkdir "$TMPDIR/worker-route-check"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
      ${pkgs.python3}/bin/python3 ${./control/WorkerRouteCheckNative.py} \
      ${pkgs.lib.getExe programs.hydra-worker} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/worker-route-check"
  '';
  workerRouteCheck = pkgs.runCommand "hydra-worker-route-check" { } ''
    export TMPDIR="$PWD/lean-tmp"
    mkdir -p "$TMPDIR"
    ${runWorkerRouteCheck}
    touch "$out"
  '';
  tests = {
    build-notifications = buildNotifications;
    retained-publication = retainedPublication;
    worker-route-check = workerRouteCheck;
  };
  mkShard =
    name: body:
    pkgs.runCommand "hydra-lean-laws-${name}" { } ''
      export TMPDIR="$PWD/lean-tmp"
      export PYTHONPATH="${hydraFixture}''${PYTHONPATH:+:$PYTHONPATH}"
      mkdir -p "$TMPDIR" "$out"
  check_lean() {
    local source="$1"
    if [[ "$1" == --run ]]; then source="$2"; fi
    local file="''${source##*/}"
    echo "Checking ''${file#*-}"
    local duration=60s
    # These cases restart the evaluator and run multiple reconciler processes.
    case "''${file#*-}/''${3-}/''${4-}" in
      NamedAdmission.lean/seed/managed-successor|NamedAdmission.lean/seed/managed-successor-cli|NamedAdmission.lean/recover/managed-successor-cli)
        duration=180s ;;
    esac
    # Recovery and large-diagnostic reads have independent 90s and 120s deadlines.
    if [[ "''${file#*-}" == EvaluatorReportChunks.lean || "''${file#*-}" == EvaluatorOpenSource.lean ]]; then duration=300s; fi
    if [[ "''${file#*-}" == PostgresEvaluationRanges.lean ]]; then duration=300s; fi
    # Multi-process Nix/PostgreSQL fixtures can exceed 60s under remote builder load.
    if [[ "''${file#*-}" == SharedRealization.lean || "''${file#*-}" == EvaluatorOutageProgress.lean || "''${file#*-}" == SetupReceiptRecovery.lean || "''${file#*-}" == SetupPrecommitRecovery.lean || "''${file#*-}" == SetupPartialInterruption.lean || "''${file#*-}" == SealedMultiPageRecovery.lean || "''${file#*-}" == PrejoinCrossVersionReplay.lean || "''${file#*-}" == SharedGroupEvaluationBudget.lean || "''${file#*-}" == HostGroupElection.lean || "''${file#*-}" == HostGroupFencedActivation.lean || "''${file#*-}" == PostgresEvaluator.lean || "''${file#*-}" == AutoPromoteFencing.lean ]]; then duration=180s; fi
    # Stock Nix collection can scan the outer process table in some builders.
    if [[ "''${file#*-}" == ManagedNixHandover.lean || "''${file#*-}" == StoreRetention.lean ]]; then duration=120s; fi
    ${pkgs.coreutils}/bin/timeout --verbose --kill-after=5s "$duration" \
      ${leanLibrary}/bin/hydra-lean -DwarningAsError=true "$@"
  }
      ${body}
      touch "$out/done"
    '';
  withEphemeralPostgres =
    port: body:
    ''
      pg_bin=${pkgs.postgresql}/bin
      export PGDATA="$PWD/jobset-postgres" PGHOST="$TMPDIR/pgsock" PGPORT=${toString port}
      export PGDATABASE=postgres PGUSER=hydra_fixture PGCONNECT_TIMEOUT=5
      mkdir "$PGHOST"
      ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s "$pg_bin/initdb" \
        --no-locale --encoding=UTF8 --auth=trust --username="$PGUSER"
      printf "listen_addresses = '%s'\nunix_socket_directories = '%s'\nport = %s\n" \
        "" "$PGHOST" "$PGPORT" >> "$PGDATA/postgresql.conf"
      trap '${pkgs.coreutils}/bin/timeout --kill-after=5s 25s "$pg_bin/pg_ctl" -w -m immediate stop || true' EXIT
      ${pkgs.coreutils}/bin/timeout --kill-after=5s 30s "$pg_bin/pg_ctl" -w -l "$TMPDIR/postgres.log" start
      ${body}
    '';
  restartPostgres = ''
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 30s "$pg_bin/pg_ctl" \
      -w -m immediate -l "$TMPDIR/postgres.log" restart
  '';
  postgresNamed = mkShard "postgres-named" (
    pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux (
      withEphemeralPostgres 55433 ''
    "$pg_bin/createdb" named_launch
    "$pg_bin/createdb" named_ordinary
    PGDATABASE=named_launch check_lean --run ${./compute/NamedLaunchPostgres.lean} seed "$pg_bin/psql" named_ordinary
    "$pg_bin/createdb" held_page
    "$pg_bin/createdb" named_decision
    PGDATABASE=named_decision check_lean --run ${./compute/NamedDecision.lean} seed "$pg_bin/psql"
    PGDATABASE=held_page check_lean --run ${./control/HeldPage.lean} seed "$pg_bin/psql" \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/held-page.sqlite"
    "$pg_bin/createdb" named_publication_journal
    PGDATABASE=named_publication_journal check_lean --run ${./control/NamedPublicationJournal.lean} "$pg_bin/psql"
    echo "Checking named admission recovery with separate registration histories"
    "$pg_bin/createdb" named_admission
    "$pg_bin/createdb" named_source
    "$pg_bin/createdb" named_other
    "$pg_bin/createdb" named_child
    "$pg_bin/createdb" named_round
    printf '[child]\nhost=%s\nport=%s\ndbname=named_child\nuser=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/named-worker.conf"
    PGDATABASE=named_admission check_lean --run ${./gateways/NamedAdmission.lean} seed "$pg_bin/psql" named_source named_other \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/named-evaluator" ${leanLibrary}/bin/hydra-lean-evaluator ${earlyReportProducer} \
      "$TMPDIR/named-worker.conf" ${leanLibrary}/bin/hydra-worker ${pkgs.coreutils}/bin/false ${pkgs.stdenv.hostPlatform.system}
    echo "Checking open report transfer to a managed warm enrollment"
    "$pg_bin/createdb" managed_report
    "$pg_bin/createdb" managed_report_source
    "$pg_bin/createdb" managed_report_ledger
    PGDATABASE=managed_report check_lean --run ${./gateways/NamedAdmission.lean} seed managed "$pg_bin/psql" \
      managed_report_source managed_report_ledger ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/managed-report" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${earlyReportProducer}
    "$pg_bin/createdb" placement_resolution
    PGDATABASE=placement_resolution check_lean --run ${./control/PlacementSetResolution.lean} "$pg_bin/psql" \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/placement-resolution.sqlite"
    "$pg_bin/createdb" placement_set
    PGDATABASE=placement_set check_lean --run ${./control/PlacementSetPostgres.lean} "$pg_bin/psql"
    "$pg_bin/createdb" placement_observation
    PGDATABASE=placement_observation check_lean --run ${./gateways/PlacementSetObservationPostgres.lean} "$pg_bin/psql"
    "$pg_bin/createdb" managed_group
    "$pg_bin/createdb" managed_group_source
    "$pg_bin/createdb" managed_group_ledger
    PGDATABASE=managed_group check_lean --run ${./gateways/NamedAdmission.lean} seed managed-group "$pg_bin/psql" \
      managed_group_source managed_group_ledger ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/managed-group" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${earlyReportProducer}
    "$pg_bin/createdb" managed_prefix
    "$pg_bin/createdb" managed_prefix_source
    "$pg_bin/createdb" managed_prefix_ledger
    PGDATABASE=managed_prefix check_lean --run ${./gateways/NamedAdmission.lean} seed managed-prefix "$pg_bin/psql" \
      managed_prefix_source managed_prefix_ledger ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/managed-prefix" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${prefixReportProducer}
    for role in source ledger managed; do
      "$pg_bin/createdb" "recovery_$role"
      printf '[%s]\nhost=%s\nport=%s\ndbname=recovery_%s\nuser=%s\n' \
        "$role" "$PGHOST" "$PGPORT" "$role" "$PGUSER" >> "$TMPDIR/selection-services.conf"
    done
    check_lean --run ${./gateways/NamedAdmission.lean} seed managed-recovery "$pg_bin/psql" \
      "$TMPDIR/selection-services.conf" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/managed-recovery" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${prefixReportProducer}
    for role in source ledger managed; do
      "$pg_bin/createdb" "successor_$role"
      printf '[%s]\nhost=%s\nport=%s\ndbname=successor_%s\nuser=%s\n' \
        "$role" "$PGHOST" "$PGPORT" "$role" "$PGUSER" >> "$TMPDIR/successor-services.conf"
    done
    check_lean --run ${./gateways/NamedAdmission.lean} seed managed-successor "$pg_bin/psql" \
      "$TMPDIR/successor-services.conf" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/managed-successor" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${failedSuccessorProducer} \
      ${leanLibrary}/bin/hydra-evaluation-reconciler-postgres ${pauseSuccessor}
    for role in source ledger managed; do
      "$pg_bin/createdb" "successor_cli_$role"
      printf '[%s]\nhost=%s\nport=%s\ndbname=successor_cli_%s\nuser=%s\n' \
        "$role" "$PGHOST" "$PGPORT" "$role" "$PGUSER" >> "$TMPDIR/successor-cli.conf"
    done
    check_lean --run ${./gateways/NamedAdmission.lean} seed managed-successor-cli "$pg_bin/psql" \
      "$TMPDIR/successor-cli.conf" ${leanLibrary}/bin/hydra-evaluation-reconciler-postgres \
      ${pauseSuccessor} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/managed-successor-cli" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${prefixReportProducer}
    "$pg_bin/createdb" issuer_source
    "$pg_bin/createdb" issuer_ledger
    "$pg_bin/createdb" issuer_worker
    check_lean --run ${./control/NamedReconcile.lean} seed ${leanLibrary}/bin/hydra-scheduler-postgres \
      "$pg_bin/psql" ${loseNamedGrant} "$TMPDIR" \
      ${leanLibrary}/bin/hydra-worker ${issuerNix} ${managedWorkerSystemd}
    check_lean --run ${./compute/NamedRound.lean} seed ${leanLibrary}/bin/hydra-scheduler-postgres \
      "$pg_bin/psql" ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/named-evaluator"
    "$pg_bin/createdb" named_checkpoint
    PGDATABASE=named_checkpoint check_lean --run ${./control/NamedCheckpoint.lean} seed "$pg_bin/psql" \
      named_checkpoint_fork "$TMPDIR/named-checkpoint-pin"
    "$pg_bin/createdb" -T named_checkpoint named_checkpoint_fork
    "$pg_bin/createdb" named_reports
    PGDATABASE=named_reports check_lean --run ${./gateways/NamedReports.lean} seed "$pg_bin/psql" \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/named-reports.sqlite"
    echo "Checking exact PostgreSQL worker launch recovery"
    check_lean --run ${./compute/PostgresLaunchRecovery.lean} seed "$pg_bin/psql"
    check_lean --run ${./compute/PostgresLaunchRecovery.lean} lose-reply ${dropLaunchReply}
    echo "Checking PostgreSQL evidenced completion and native publication"
    "$pg_bin/createdb" native_publication
    mkdir "$TMPDIR/native-publication-pg"
    native_nix_config=$'experimental-features = nix-command ca-derivations\nplugin-files =\nsubstitute = false\nmax-jobs = 1\nbuilders =\nbuild-users-group =\nsandbox = false\nuse-cgroups = false\nrequire-drop-supplementary-groups = false\n'
    check_pg_publication() {
      PGDATABASE=native_publication NIX_CONFIG="$native_nix_config" \
        check_lean --run ${./gateways/NativePublication.lean} "$1" "$pg_bin/psql" \
        ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/native-publication-pg"
    }
    check_pg_publication pg-seed
    check_pg_publication pg-prepare
    echo "Checking detached PostgreSQL evaluator across listener replacement and epoch change"
    "$pg_bin/createdb" managed_capture
    mkdir "$TMPDIR/managed-capture"
    printf '[capture]\nhost=%s\nport=%s\nuser=%s\ndbname=managed_capture\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/managed-capture/service.conf"
    PGDATABASE=unavailable check_lean --run ${./compute/ManagedPostgresEvaluator.lean} \
      "$TMPDIR/managed-capture" ${leanLibrary}/bin/hydra-lean-evaluator "$pg_bin/psql" \
      ${pkgs.bash}/bin/bash ${pkgs.coreutils}/bin
    echo "Checking PostgreSQL evaluation journal recovery after a lost reply"
    "$pg_bin/createdb" evaluation_prelaunch
    PGDATABASE=evaluation_prelaunch check_lean --run ${./compute/PostgresPrelaunch.lean} seed "$pg_bin/psql"
    PGDATABASE=evaluation_prelaunch check_lean --run ${./compute/PostgresPrelaunch.lean} lose-reply "$pg_bin/psql"
    echo "Checking two evaluator peers on one protected PostgreSQL journal"
    "$pg_bin/createdb" evaluator_peers
    printf '[evaluator]\nhost=%s\nport=%s\ndbname=evaluator_peers\nuser=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/evaluator-peers.conf"
    check_lean --run ${./compute/PostgresEvaluator.lean} "$pg_bin/psql" "$TMPDIR/evaluator-peers.conf" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${earlyReportProducer} ${pkgs.sqlite.bin}/bin/sqlite3 ${preReportBarrierProducer}
    echo "Checking disjoint SQLite and PostgreSQL registry allocations across restart"
    "$pg_bin/createdb" invocation_ranges_used
    "$pg_bin/createdb" invocation_ranges
    "$pg_bin/createdb" trigger_alternative
    PGDATABASE=invocation_ranges check_lean --run ${./control/PostgresInvocationRanges.lean} seed \
      "$pg_bin/psql" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/ranges.sqlite"
    echo "Checking SQLite and PostgreSQL realization registration against the handoff model"
    "$pg_bin/createdb" realization_recovery
    PGDATABASE=realization_recovery check_lean --run ${./control/RealizationRegistryRecovery.lean} seed \
      "$pg_bin/psql" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/realization-recovery.sqlite"
        ${restartPostgres}
    PGDATABASE=named_admission check_lean --run ${./gateways/NamedAdmission.lean} recover "$pg_bin/psql" named_source named_other \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/named-evaluator" ${leanLibrary}/bin/hydra-lean-evaluator ${earlyReportProducer} \
      "$TMPDIR/named-worker.conf" ${leanLibrary}/bin/hydra-worker ${pkgs.coreutils}/bin/false ${pkgs.stdenv.hostPlatform.system}
    PGDATABASE=managed_report check_lean --run ${./gateways/NamedAdmission.lean} recover managed "$pg_bin/psql" \
      managed_report_source managed_report_ledger ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/managed-report" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${earlyReportProducer}
    PGDATABASE=managed_prefix check_lean --run ${./gateways/NamedAdmission.lean} recover managed-prefix "$pg_bin/psql" \
      managed_prefix_source managed_prefix_ledger ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/managed-prefix" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${prefixReportProducer}
    check_lean --run ${./gateways/NamedAdmission.lean} recover-selection "$pg_bin/psql" \
      "$TMPDIR/selection-services.conf" ${leanLibrary}/bin/hydra-evaluation-reconciler-postgres \
      "$TMPDIR/managed-recovery"
    check_lean --run ${./gateways/NamedAdmission.lean} recover managed-successor-cli "$pg_bin/psql" \
      "$TMPDIR/successor-cli.conf" ${leanLibrary}/bin/hydra-evaluation-reconciler-postgres \
      ${pauseSuccessor} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/managed-successor-cli" \
      ${leanLibrary}/bin/hydra-lean-evaluator ${prefixReportProducer}
    mkdir "$TMPDIR/fresh-coordinator"
    mv "$TMPDIR/managed-successor-cli/client.json" "$TMPDIR/fresh-coordinator/config.json"
    check_lean --run ${./control/ManagedSuccessorDiscovery.lean} "$pg_bin/psql" "$TMPDIR/fresh-coordinator/config.json"
    check_lean --run ${./control/NamedReconcile.lean} recover ${leanLibrary}/bin/hydra-scheduler-postgres \
      "$pg_bin/psql" ${loseNamedGrant} "$TMPDIR" \
      ${leanLibrary}/bin/hydra-worker ${issuerNix} ${managedWorkerSystemd}
    check_lean --run ${./compute/NamedRound.lean} recover ${leanLibrary}/bin/hydra-scheduler-postgres \
      "$pg_bin/psql" ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/named-evaluator"
    PGDATABASE=named_checkpoint check_lean --run ${./control/NamedCheckpoint.lean} recover "$pg_bin/psql" \
      named_checkpoint_fork "$TMPDIR/named-checkpoint-pin"
    PGDATABASE=named_reports check_lean --run ${./gateways/NamedReports.lean} recover "$pg_bin/psql" \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/named-reports.sqlite"
    PGDATABASE=named_launch check_lean --run ${./compute/NamedLaunchPostgres.lean} recover "$pg_bin/psql" named_ordinary
    PGDATABASE=named_decision check_lean --run ${./compute/NamedDecision.lean} recover "$pg_bin/psql"
    PGDATABASE=held_page check_lean --run ${./control/HeldPage.lean} recover "$pg_bin/psql" \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/held-page.sqlite"
    check_lean --run ${./compute/PostgresLaunchRecovery.lean} recover "$pg_bin/psql"
    PGDATABASE=evaluation_prelaunch check_lean --run ${./compute/PostgresPrelaunch.lean} recover "$pg_bin/psql"
    PGDATABASE=invocation_ranges check_lean --run ${./control/PostgresInvocationRanges.lean} recover \
      "$pg_bin/psql" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/ranges.sqlite"
    PGDATABASE=realization_recovery check_lean --run ${./control/RealizationRegistryRecovery.lean} recover \
      "$pg_bin/psql" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/realization-recovery.sqlite"
    check_pg_publication pg-commit
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 30s "$pg_bin/pg_ctl" \
      -w -m immediate -l "$TMPDIR/postgres.log" restart
    check_pg_publication pg-verify
        cp "$TMPDIR/native-publication-pg/comparison.json" "$out/comparison.json"
    echo "Checking the configured detached PostgreSQL worker"
    "$pg_bin/psql" --no-psqlrc --set ON_ERROR_STOP=1 \
      --command "CREATE ROLE launch_worker LOGIN PASSWORD 'fixture-passfile-secret'" \
      --command "CREATE DATABASE launch_worker OWNER launch_worker"
    printf '%s\n' 'local launch_worker launch_worker scram-sha-256' > "$PGDATA/pg_hba.new"
    cat "$PGDATA/pg_hba.conf" >> "$PGDATA/pg_hba.new"
    mv "$PGDATA/pg_hba.new" "$PGDATA/pg_hba.conf"
    "$pg_bin/pg_ctl" reload
    password_required=no
    for attempt in {1..20}; do
      if ! ${pkgs.coreutils}/bin/env -u PGPASSWORD PGPASSFILE="$TMPDIR/no-passfile" \
        "$pg_bin/psql" --no-psqlrc --no-password --dbname launch_worker --username launch_worker \
        --command "SELECT 1" >/dev/null 2>&1; then
        password_required=yes
        break
      fi
      sleep 0.05
    done
    test "$password_required" = yes
    mkdir "$TMPDIR/postgres-worker"
    launch_service="$TMPDIR/postgres-worker/service.conf"
    launch_passfile="$TMPDIR/postgres-worker/passfile"
    (umask 077
      printf '*:%s:launch_worker:launch_worker:fixture-passfile-secret\n' "$PGPORT" > "$launch_passfile"
      printf '[managed-worker]\nhost=%s\nport=%s\ndbname=launch_worker\nuser=launch_worker\npassfile=%s\n' \
        "$PGHOST" "$PGPORT" "$launch_passfile" > "$launch_service"
    )
    check_lean --run ${./gateways/PostgresWorkerDeployment.lean} "$pg_bin/psql" "$launch_service" \
      ${leanLibrary}/bin/hydra-worker ${managedWorkerNix} ${managedWorkerSystemd} "$TMPDIR/postgres-worker" 55811
      ''
    )
  );
  shards = {
    core = mkShard "core" ''
  echo "Checking SQLite transaction rollback after a batch error"
  ${pkgs.python3}/bin/python3 ${./substrates/SQLiteTransactions.py} ${pkgs.sqlite.bin}/bin/sqlite3
  echo "Checking Lean denotation, reconciliation, and placement"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --stdin < ${./control/denotation.lean}
  check_lean --run ${./control/ReleaseValidator.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  check_lean --run ${./control/SuccessorSelection.lean}
  check_lean --run ${./control/PlacementSet.lean}
  echo "Checking the model-backed realization handoff"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./gateways/RealizationHandoff.lean}
  echo "Checking model-backed report materialization"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./control/ReportMaterialization.lean}
  check_lean --run ${./control/RegistryFork.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/registry-fork"
  check_lean --run ${./control/EvaluatorGrpcDeadline.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  for root in ${pkgs.lib.escapeShellArgs roots}; do
    check_lean --run ${./control/GrpcRegistrations.lean} "$root"
  done
  PATH=${pkgs.gzip}/bin check_lean --run ${./substrates/GrpcReceiveBudget.lean}
  check_lean --run ${./foundation/PlausibleProperties.lean}
  check_lean --run ${./substrates/SqlHelpers.lean}
  check_lean --run ${./substrates/SqlFfi.lean}
  check_lean --run ${./substrates/PostgresFfi.lean}
  check_lean --run ${./compute/WorkerRouteCheck.lean}
  ${runWorkerRouteCheck}
  check_lean --run ${./gateways/BuildIngress.lean}
  check_lean --run ${./compute/PlacementUpload.lean}
  check_lean ${./compute/PlacementBoundary.lean}
  check_lean --run ${./compute/EvaluatorOpenSource.lean} ${pkgs.sqlite.bin}/bin/sqlite3 ${openSourceProducer}
  check_lean --run ${./gateways/EvaluatorReportChunks.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/report-chunks.sqlite3" ${largeDiagnostic}
  echo "Checking concrete histories for the Blueprint implications"
  check_lean ${./control/PartitionHandoff.lean}
  check_lean ${./control/RestartHistory.lean}
  check_lean ${./control/PromotedService.lean}
  check_lean ${./control/ServiceOpportunity.lean}
  check_lean ${./control/StandingGrant.lean}
  check_lean ${./gateways/ProtectedReplay.lean}
  check_lean ${./storage/PublicationOrder.lean}
  echo "Checking Start against an atomic seal of an unused attempt"
  check_lean ${./control/JournalAuthorityTypes.lean}
  mkdir "$TMPDIR/journal-authority"
  check_lean --run ${./compute/JournalAuthority.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/journal-authority"
  mkdir "$TMPDIR/sqlite-lineage"
  check_lean --run ${./control/SQLiteLineage.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/sqlite-lineage"
  check_lean --run ${./compute/SQLitePrelaunch.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/unused.sqlite3"
  check_lean --run ${./compute/Prelaunch.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/unused-profile.sqlite3"
  check_lean --run ${./gateways/StagedInput.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  ${pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 180s \
      ${pkgs.python3}/bin/python3 -I ${./gateways/StagingRecovery.py} \
      ${leanLibrary}/bin/hydra-lean ${./gateways/StagingRecovery.lean} ${pkgs.sqlite.bin}/bin/sqlite3
    (
      echo "Checking evaluator cache changes with a warm private daemon"
      base="$TMPDIR/stage"
      mkdir "$base"
      export NIX_CONFIG=$'experimental-features = nix-command\nplugin-files =\nsubstitute = false\nbuilders =\n'
      export NIX_CONF_DIR="$base/conf" NIX_USER_CONF_FILES="" XDG_CACHE_HOME="$base/cache"
      export NIX_DAEMON_SOCKET_PATH="$base/socket"
      nix=${pkgs.nix}/bin/nix
      "$nix" daemon --store "local?root=$base/evaluator" --socket-path "$NIX_DAEMON_SOCKET_PATH" &
      daemon=$!
      trap 'kill "$daemon" || true; wait "$daemon" || true' EXIT
      ${mkGateWait {
        resumeFile = "$NIX_DAEMON_SOCKET_PATH";
        testFlag = "-S";
        sleepSeconds = "0.05";
        iterations = 200;
        onResume = "break";
        onTimeout = ''test -S "$NIX_DAEMON_SOCKET_PATH"'';
      }}

      # A second evaluator uses its own daemon for both measurement and staging.
      export SECOND_INPUT_SOCKET="$base/second.socket"
      "$nix" daemon --store "local?root=$base/second" --socket-path "$SECOND_INPUT_SOCKET" &
      second=$!
      trap 'kill "$daemon" "$second" || true; wait "$daemon" "$second" || true' EXIT
      ${mkGateWait {
        resumeFile = "$SECOND_INPUT_SOCKET";
        testFlag = "-S";
        sleepSeconds = "0.05";
        iterations = 200;
        onResume = "break";
        onTimeout = ''test -S "$SECOND_INPUT_SOCKET"'';
      }}
      for tool in nix nix-store; do
        printf '%s\n' '#!${pkgs.runtimeShell}' 'export NIX_DAEMON_SOCKET_PATH="$SECOND_INPUT_SOCKET"' \
          "exec ${pkgs.nix}/bin/$tool \"\$@\"" > "$base/$tool"
        chmod +x "$base/$tool"
      done

      # Give the daemon client actual /nix/store bytes for local verification.
      # Registration is private to the daemon and begins empty.
      origin="local?root=$base/origin"
      root=$("$nix" --store "$origin" eval --impure --raw --expr \
        'let data = builtins.toFile "data.nix" "{}"; in builtins.toFile "jobs.nix" "import ''${data}"')
      test "$root" = "${builtins.toFile "jobs.nix" "import ${builtins.toFile "data.nix" "{}"}"}"
      if "$nix" --store daemon path-info "$root"; then
        echo "expected no registration before staging" >&2
        exit 1
      fi
      meta=$("$nix" --store "$origin" path-info --recursive --json --json-format 2 "$root" |
        ${pkgs.jq}/bin/jq -ec --arg root "''${root##*/}" '.info[$root]')
      payload=$(echo "$meta" | ${pkgs.jq}/bin/jq -er '.references | select(length==1) | .[0]')
      payload_size=$("$nix" --store "$origin" path-info --json --json-format 2 "/nix/store/$payload" |
        ${pkgs.jq}/bin/jq -er --arg payload "$payload" '.info[$payload].narSize')
      "$nix" copy --from "$origin" --to "file://$base/healthy" "$root"
      cp -r "$base/healthy" "$base/other"
      "$nix" --store "file://$base/other" store verify --recursive "$root"
      nar=$(sed -n 's/^URL: //p' "$base/other/''${payload:0:32}.narinfo")
      test -f "$base/other/$nar"
      mv "$base/other/$nar" "$base/withheld"
      check_lean --run ${./gateways/StagedInput.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
        "$nix" ${pkgs.nix}/bin/nix-store "$root" "$meta" "file://$base/healthy" "file://$base/other" \
        "$base/nix" "$base/nix-store" "/nix/store/$payload" "$payload_size" \
        ${pkgs.lib.getExe programs.hydra-lean-evaluator}
      "$base/nix" --store daemon store verify --recursive "$root"
      "$nix" --store daemon store verify --recursive "$root"
      "$nix" --store "local?root=$base/evaluator" store verify --recursive "$root"
    )
  ''}
  echo "Checking optional and attributed evaluation metrics"
  check_lean ${./gateways/PortableImports.lean}
  mkdir "$TMPDIR/usage"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./compute/EvaluatorUsage.lean} \
    files "$TMPDIR/usage"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./compute/IetsStats.lean}
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./compute/ShardPlanner.lean}
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./compute/ParallelEvaluation.lean}
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true ${./compute/PhaseAdvice.lean}
  check_lean --run ${./gateways/PhaseTelemetry.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$PWD/phase-telemetry.sqlite" "$PWD/phase-forecast.json"
  check_lean --run ${./gateways/RecordingForecast.lean} ${leanLibrary}/bin/hydra-phase-forecast \
    ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout
  check_lean --run ${./compute/HeldLoad.lean}
  check_lean --run ${./compute/MeasuredAdmission.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  ${pkgs.lib.optionalString (!pkgs.stdenv.hostPlatform.isLinux) ''
    check_lean --run ${./gateways/MeasuredQueue.lean} ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.lib.getExe iets}
  ''}
  mkdir "$TMPDIR/realization-telemetry"
  check_lean --run ${./compute/RealizationTelemetry.lean} ${pkgs.bash}/bin/bash \
    ${pkgs.coreutils}/bin/chmod "$TMPDIR/realization-telemetry" \
    ${leanLibrary}/bin/hydra-phase-collect ${leanLibrary}/bin/hydra-phase-forecast
  check_lean --run ${./compute/PhaseSampler.lean} "$TMPDIR/portable-profile.json"
  ${pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
    if [[ -r /proc/self/stat ]]; then
      ticks=$(${pkgs.python3}/bin/python3 -c 'import os; print(os.sysconf("SC_CLK_TCK"))')
      check_lean --run ${./gateways/ProcessRecording.lean} ${pkgs.bash}/bin/bash ${pkgs.lib.getExe iets} \
        "$ticks" ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout
    else
      echo "Process recording fixture unavailable without Linux procfs"
    fi
  ''}
    '';
    control-sqlite = mkShard "control-sqlite" ''
  echo "Checking jobset registration and evaluator journal recovery across processes"
  check_lean --run ${./gateways/ControllerLifecycle.lean}
  check_lean --run ${./gateways/ScopedJobsetService.lean} ${pkgs.lib.getExe pkgs.curl}
  check_lean --run ${./gateways/JobsetHttpResponse.lean}
  check_lean --run ${./gateways/JobsetGateway.lean} ${pkgs.lib.getExe pkgs.curl}
  (
    root=$(mktemp -d "$TMPDIR/jobset-attempts.XXXXXX")
    check_lean --run ${./gateways/JobsetGateway.lean} --attempt-logs ${pkgs.sqlite.bin}/bin/sqlite3 "$root/archive.db"
  )
  check_lean --run ${./gateways/JobsetGateway.lean} --client ${gatewayPerl}/bin/perl \
    ${../subprojects/hydra/lib} ${./gateways/JobsetGateway.pl}
  (
    root="$TMPDIR/jobset-logs"
    mkdir -p "$root/store"
    export NIX_STORE_DIR="$root/store" NIX_LOG_DIR="$root/log" NIX_STATE_DIR="$root/state"
    check_lean --run ${./gateways/JobsetGateway.lean} --logs ${pkgs.nix}/bin/nix-store "$root"
  )
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./control/JobsetRunRegistry.lean} \
    record ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/jobset-runs.sqlite3"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./control/JobsetRunRegistry.lean} \
    recover ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/jobset-runs.sqlite3"
  check_lean --run ${./gateways/JobsetRecovery.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/jobset-recovery.sqlite3"
  echo "Checking separate invocation ranges on a shared journal"
  mkdir "$TMPDIR/invocation-ranges"
  check_lean --run ${./gateways/InvocationRanges.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/invocation-ranges" ${leanLibrary}/bin/hydra-trigger-registry \
    ${leanLibrary}/bin/hydra-lean-evaluator ${pkgs.coreutils}/bin/true
  check_lean --run ${./gateways/DurableEvaluator.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/durable-evaluator.sqlite3"
  mkdir "$TMPDIR/sqlite-trigger-registry"
  check_lean --run ${./control/JobsetRegistryGrpc.lean} exercise sqlite ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/sqlite-trigger-registry/registry.sqlite3" \
    ${leanLibrary}/bin/hydra-trigger-registry ${leanLibrary}/bin/hydra-lean \
    ${./control/JobsetRegistryGrpc.lean} "$TMPDIR/sqlite-trigger-registry"
  check_lean --run ${./control/JobsetRegistryGrpc.lean} volume \
    ${leanLibrary}/bin/hydra-lean ${./control/JobsetRegistryGrpc.lean}
  check_lean --run ${./control/JobsetRegistryGrpc.lean} attachment ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/sqlite-trigger-registry"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
    ${pkgs.python3}/bin/python3 ${./control/TriggerRegistryGateway.py} ${./control/NativeWorkerGateway.py} \
    ${leanLibrary}/bin/hydra-web-gateway ${leanLibrary}/bin/hydra-lean-evaluator \
    ${leanLibrary}/bin/hydra-trigger-registry ${pkgs.sqlite.bin}/bin/sqlite3
  echo "Checking attributed publication, notification reconciliation, and durable recovery"
  check_lean ${./compute/JobPublication.lean}
  check_lean --run ${./storage/PublicationEvidence.lean}
  check_lean --run ${./storage/ArtifactCapabilities.lean}
  check_lean --run ${./storage/Notifications.lean}
  check_lean --run ${./storage/NotificationInbox.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  check_lean --run ${./control/PositiveDiscovery.lean}
  check_lean --run ${./control/LiveAdmission.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  check_lean --run ${./gateways/ExecutorDirectory.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  check_lean --run ${./gateways/NamedProposalRetirement.lean} \
    ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3
  check_lean ${./storage/PreparedPlacement.lean}
  mkdir "$TMPDIR/placement-retirement"
  check_lean --run ${./control/SQLiteProposalRetirement.lean} exercise \
    ${leanLibrary}/bin/hydra-lean ${./control/SQLiteProposalRetirement.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/placement-retirement"
  mkdir "$TMPDIR/retiring-admission"
  check_lean --run ${./control/RetiringAdmission.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/retiring-admission"
  mkdir "$TMPDIR/resource-reservation"
  check_lean --run ${./compute/ResourceReservation.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/resource-reservation"
  for group in admission forecast window; do
    echo "Checking durable queue $group"
    mkdir "$TMPDIR/durable-queue-$group"
    check_lean --run ${./gateways/DurableQueue.lean} --group "$group" \
      ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/durable-queue-$group"
  done
  check_lean --run ${./gateways/AdmissionReport.lean} \
    ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
    ${pkgs.python3}/bin/python3 ${./control/EligibilityReads.py} \
      ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3
  mkdir "$TMPDIR/durable-queue-identity"
  mkdir "$TMPDIR/registration-pages"
  check_lean --run ${./gateways/RegistrationPages.lean} \
    ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3 \
    ${boundedRegistrationReads} "$TMPDIR/registration-pages"
  check_lean --run ${./gateways/DurableQueueIdentity.lean} \
    ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/durable-queue-identity"
  mkdir "$TMPDIR/shared-realization"
  HYDRA_SHARED_NIX=${pkgs.nix}/bin/nix HYDRA_SHARED_BASH=${pkgs.bash}/bin/bash \
  HYDRA_SHARED_SLEEP=${pkgs.coreutils}/bin/sleep \
  check_lean --run ${./gateways/SharedRealization.lean} exercise \
    ${leanLibrary}/bin/hydra-lean ${./gateways/SharedRealization.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/shared-realization"
  for order in withdrawn issued sealed rollback; do
    mkdir "$TMPDIR/subscriber-$order"
    raceDir="$TMPDIR/subscriber-$order" raceOrder="$order" \
      check_lean --run ${./gateways/SharedRealization.lean} issue-race "$order" \
        ${pkgs.sqlite.bin}/bin/sqlite3 ${pauseSubscriberEdit} "$TMPDIR/subscriber-$order"
  done
  for kind in status evidence; do
    mkdir "$TMPDIR/shared-$kind"
    poolDir="$TMPDIR/shared-$kind" check_lean --run ${./gateways/SharedRealization.lean} replace "$kind" \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${replaceSharedPool} "$TMPDIR/shared-$kind"
  done
  mkdir "$TMPDIR/gateway-shared-subscribers"
  check_lean --run ${./gateways/GatewaySharedSubscribers.lean} \
    ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.lib.getExe pkgs.curl} "$TMPDIR/gateway-shared-subscribers"
  check_lean --run ${./control/EvaluatorProfileConfig.lean}
  check_lean --run ${./control/IetsContext.lean} quota ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/iets-context.sqlite3"
  check_lean --run ${./control/IetsCoverage.lean}
  check_lean --run ${./compute/IetsInventory.lean}
  check_lean --run ${./compute/IetsInventoryJournal.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/iets-inventory-journal.sqlite3"
  check_lean --run ${./gateways/ShardOpening.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  check_lean --run ${./control/IetsUnsatisfied.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/iets-unsatisfied.sqlite3"
  check_lean --run ${./compute/PromotionGuards.lean}
  check_lean --run ${./control/CompletionRestart.lean}
  check_lean --run ${./control/PromotionPartitionFence.lean}
  check_lean --run ${./control/ShardRegistry.lean}
  check_lean --run ${./compute/ShardReports.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-reports.sqlite3"
  check_lean --run ${./control/ShardMaterialize.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-materialize.sqlite3"
  for mode in typed-seed typed-close; do
    check_lean --run ${./control/ShardMaterialize.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-iets.sqlite3"
  done
  for mode in seed advance finish recover; do
    check_lean --run ${./control/ShardRestart.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-restart.sqlite3"
  done
  for mode in seed resume finish; do
    check_lean --run ${./compute/ShardReplayCheckpoint.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-replay-checkpoint.sqlite3"
  done
  mkdir "$TMPDIR/shard-replacement"
  for mode in seed replace reopen; do
    check_lean --run ${./control/ShardReplacement.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/shard-replacement"
  done
  for mode in seed publish recover; do
    check_lean --run ${./control/PromotionRoute.lean} "$mode" sqlite ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/promotion-route.sqlite3"
  done
  for mode in record recover verify; do
    check_lean --run ${./control/RetainedPublication.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/retained-publication.sqlite3"
  done
  check_lean --run ${./control/ManagedRetention.lean} sql ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/managed-retention.sqlite3"
  for mode in record recover; do
    check_lean --run ${./control/SQLiteEvidence.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/evidenced.sqlite3"
  done
  for mode in seed recover race; do
    check_lean --run ${./control/ReservedEvidence.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/reserved-evidence.sqlite3"
  done
  for mode in seed commit recover; do
    check_lean --run ${./compute/ShardAuthority.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shards.sqlite3"
  done
  check_lean ${./control/WorkerImports.lean}
  for mode in seed claim recover; do
    check_lean --run ${./compute/WorkerRecovery.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/worker.sqlite3"
  done
  check_lean --run ${./gateways/NamedFailure.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/named-failure.sqlite3"
  check_lean --run ${./gateways/NamedResources.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/named-resources.sqlite3"
  mkdir "$TMPDIR/named-observation"
  check_lean --run ${./gateways/NamedObservationSQLite.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/named-observation"
  check_lean --run ${./control/NamedAuthority.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/named-authority.sqlite3"
  check_lean --run ${./compute/NamedAuthorityGrpc.lean}
  check_lean --run ${./gateways/NamedDeliveryGrpc.lean}
  check_lean --run ${./control/WarmPool.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/warm-pool.sqlite3"
  check_lean --run ${./control/BaselineRelay.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/baseline-relay"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 180s \
    ${pkgs.python3}/bin/python3 ${./control/WarmPool.py} ${leanLibrary}/bin/hydra-lean \
      ${./control/WarmPool.lean} ${pkgs.sqlite.bin}/bin/sqlite3 ${leanLibrary}/bin/hydra-scheduler
  for mode in seed claim confirm settle; do
    check_lean --run ${./compute/ManagedWorkerRecovery.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/worker-managed.sqlite3"
  done
  for mode in seed-cold recover-cold retry-cold; do
    check_lean --run ${./compute/ManagedWorkerRecovery.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/worker-cold.sqlite3"
  done
  check_lean --run ${./compute/ManagedWorkerRecovery.lean} pending-revoke ${pkgs.sqlite.bin}/bin/sqlite3
  check_lean --run ${./compute/ManagedWorkerRecovery.lean} paged ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/worker-paged.sqlite3"
  check_lean --run ${./compute/ManagedWorkerRecovery.lean} namespaces ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$PWD/worker-pools.sqlite3"
  check_lean --run ${./control/WorkerDispatch.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$PWD/controller-worker.sqlite3"
  check_lean --run ${./gateways/NamedCompletionCut.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/named-completion-cut"
  check_lean --run ${./gateways/WorkerCompletionEcho.lean}
  PATH=${pkgs.gzip}/bin check_lean --run ${./compute/WorkerGzip.lean} \
    ${pkgs.lib.getExe packagedWorker} ${pkgs.lib.getExe programs.hydra-worker} \
    ${pkgs.gzip}/bin/gzip ${cleanWorkerManager} "$TMPDIR/worker-gzip"
  check_lean ${./compute/PostgresLaunchAuthority.lean}
  check_lean --run ${./gateways/WorkerFootprint.lean} ${pkgs.python3}/bin/python3 \
    ${pkgs.coreutils}/bin/chmod ${./control/WorkerFootprintNix.py}
  check_lean --run ${./gateways/NamedRealizationScope.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    ${pkgs.bash}/bin/bash ${pkgs.coreutils}/bin/ln "$TMPDIR/realization-scope"
  check_lean --run ${./gateways/JobsetPlacement.lean}
  check_lean --run ${./gateways/NativeAdmission.lean} sqlite ${pkgs.sqlite.bin}/bin/sqlite3
  check_lean --run ${./gateways/NativeWorkerAuthority.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$PWD/native-worker-authority.sqlite3"
    '';
    postgres-core = mkShard "postgres-core" (
      pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
    echo "Checking evaluator decisions and a held launch after PostgreSQL promotion"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 180s \
      ${pkgs.python3}/bin/python3 ${./control/PostgresPrelaunchPromotion.py} ${./compute/PostgresPromotion.py} \
      ${leanLibrary}/bin/hydra-lean ${./compute/PostgresPrelaunch.lean} ${pkgs.postgresql}/bin \
      ${./compute/PostgresLaunchRecovery.lean} ${dropLaunchReply}
    echo "Checking promotion with an applied WAL watermark and persistent writer fence"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./compute/PostgresPromotion.py} \
      ${leanLibrary}/bin/hydra-lean ${./compute/PostgresPromotion.lean} \
      ${pkgs.postgresql}/bin ${pkgs.sqlite.bin}/bin/sqlite3
    echo "Checking direct PostgreSQL promotion with transaction-scoped fencing"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./compute/PostgresPromotion.py} cooperative \
      ${leanLibrary}/bin/hydra-lean ${./gateways/PostgresGate.lean} \
      ${pkgs.postgresql}/bin ${pkgs.sqlite.bin}/bin/sqlite3
    echo "Checking an independent route authority through a fenced data writer handoff"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./compute/PostgresPromotion.py} route-authority \
      ${leanLibrary}/bin/hydra-lean ${./gateways/PromotionRouteComposition.lean} \
      ${leanLibrary}/bin/hydra-postgres-promote ${pkgs.postgresql}/bin ${pkgs.sqlite.bin}/bin/sqlite3
    echo "Checking routed registration across restart with a retained destination policy"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 150s \
      ${pkgs.python3}/bin/python3 ${./compute/PostgresPromotion.py} routed-publication \
      ${leanLibrary}/bin/hydra-lean ${./gateways/JobsetGateway.lean} \
      ${leanLibrary}/bin/hydra-postgres-promote ${pkgs.postgresql}/bin ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin
    echo "Checking automatic fencing and dynamic-epoch promotion guards"
    mkdir "$TMPDIR/auto-promote-fencing"
    check_lean --run ${./storage/AutoPromoteFencing.lean} \
      ${leanLibrary}/bin/hydra-postgres-promote ${pkgs.postgresql}/bin/psql \
      ${pkgs.postgresql}/bin/pg_basebackup ${pkgs.postgresql}/bin/pg_ctl \
      ${pkgs.postgresql}/bin/initdb ${pkgs.sqlite.bin}/bin/sqlite3 \
      "$TMPDIR/auto-promote-fencing"
    echo "Checking promotion through independent fencing after PostgreSQL endpoint loss"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./control/PostgresPartition.py} ${./compute/PostgresPromotion.py} \
      ${leanLibrary}/bin/hydra-lean ${./control/PostgresPartition.lean} \
      ${pkgs.postgresql}/bin ${pkgs.sqlite.bin}/bin/sqlite3
        echo "Checking independent controllers against a PostgreSQL jobset registry"
        ${withEphemeralPostgres 55432 ''
    "$pg_bin/createdb" deadline
    printf '[deadline]\nhost=%s\nport=%s\nuser=%s\ndbname=deadline\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/deadline.conf"
    check_lean --run ${./substrates/PostgresReadDeadline.lean} "$pg_bin/psql" "$TMPDIR/deadline.conf" ${deadlineClient}
    check_lean --run ${./substrates/PostgresFfi.lean} "$TMPDIR/deadline.conf" deadline ${./substrates/PostgresFfi.lean} ${leanLibrary}/bin/hydra-lean
    echo "Checking verified TLS (sslmode=verify-full + SCRAM) on hydra-lean and scaler"
    (
      tls_dir="$TMPDIR/pg-tls"
      export PGDATA="$tls_dir/data" PGHOST="$tls_dir/pgsock" PGPORT=55439 PGUSER=hydra_tls PGDATABASE=postgres
      tls_pw='hydraTlsTest!42'
      mkdir -p -m 0700 "$tls_dir" "$PGHOST"
      ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s "$pg_bin/initdb" \
        --no-locale --encoding=UTF8 --auth-local=trust --auth-host=scram-sha-256 --username="$PGUSER" >/dev/null
      ${pkgs.openssl}/bin/openssl req -x509 -newkey rsa:2048 -nodes \
        -keyout "$PGDATA/server.key" -out "$PGDATA/server.crt" \
        -subj /CN=localhost -addext 'subjectAltName=IP:127.0.0.1' -days 2 2>/dev/null
      chmod 0600 "$PGDATA/server.key"
      printf "listen_addresses = '127.0.0.1'\nunix_socket_directories = '%s'\nport = %s\nssl = on\npassword_encryption = scram-sha-256\n" \
        "$PGHOST" "$PGPORT" >> "$PGDATA/postgresql.conf"
      ${pkgs.gnused}/bin/sed -i '1i hostnossl all all 127.0.0.1/32 reject' "$PGDATA/pg_hba.conf"
      trap '${pkgs.coreutils}/bin/timeout --kill-after=5s 25s "$pg_bin/pg_ctl" -w -m immediate stop || true' EXIT
      if ! ${pkgs.coreutils}/bin/timeout --kill-after=5s 30s "$pg_bin/pg_ctl" -w -l "$tls_dir/postgres.log" start; then
        cat "$tls_dir/postgres.log" >&2 || true
        exit 1
      fi
      "$pg_bin/psql" -v ON_ERROR_STOP=1 <<< "ALTER ROLE hydra_tls WITH PASSWORD '$tls_pw';" >/dev/null
      printf '[tls_managed]\nhost=127.0.0.1\nport=%s\ndbname=postgres\nuser=hydra_tls\npassword=%s\nsslmode=verify-full\nsslrootcert=%s/server.crt\n' \
        "$PGPORT" "$tls_pw" "$PGDATA" > "$tls_dir/pg_service.conf"
      chmod 0400 "$tls_dir/pg_service.conf"
      check_lean --run ${./substrates/PostgresFfi.lean} --tls-check "$tls_dir/pg_service.conf" tls_managed
      printf '{\n  "postgres": { "serviceFile": "%s/pg_service.conf", "service": "tls_managed" },\n  "history": "0123456789abcdef0123456789abcdef",\n  "wireHistory": "0000000000000000000000000000000000000000000000000000000000000001",\n  "scope": "0000000000000000000000000000000000000000000000000000000000000002",\n  "pool": "warm",\n  "resourceLimits": [{ "name": "cpu", "maximum": 1 }],\n  "parallelism": 1,\n  "intervalMs": 1000,\n  "graceMs": 1000,\n  "kubernetes": { "kubectl": "${pkgs.coreutils}/bin/false", "kubeconfig": "%s/kubeconfig", "namespace": "default" },\n  "workers": [{ "name": "w1", "uid": "uid-1", "claimant": "1", "baseline": true }]\n}\n' \
        "$tls_dir" "$tls_dir" > "$tls_dir/scaler.json"
      set +e
      scaler_out=$(${pkgs.coreutils}/bin/timeout --kill-after=5s 20s ${pkgs.lib.getExe programs.hydra-managed-warm-scaler-postgres} "$pg_bin/psql" "$tls_dir/scaler.json" --inspect 2>&1)
      scaler_rc=$?
      set -e
      if [[ "$scaler_rc" -eq 0 || "$scaler_rc" -gt 125 ]]; then
        echo "unexpected scaler TLS exit code $scaler_rc: $scaler_out" >&2
        exit 1
      fi
      if [[ "$scaler_out" != *"hydra_resource_reserved"* && "$scaler_out" != *"SQLSTATE 42P01"* && "$scaler_out" != *"missing"* ]]; then
        echo "unexpected scaler TLS diagnostic (rc=$scaler_rc): $scaler_out" >&2
        exit 1
      fi
      echo "Verified TLS check passed on hydra-lean and hydra-managed-warm-scaler-postgres (rc=$scaler_rc)"
    )
    "$pg_bin/createdb" notifications
    mkdir "$TMPDIR/notifications"
    printf '[notifications]\nhost=%s\nport=%s\nuser=%s\ndbname=notifications\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/notifications/service.conf"
    for name in sp_inbox ps_sender pp_sender pp_inbox; do
      "$pg_bin/createdb" "$name"
      printf '[%s]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
        "$name" "$PGHOST" "$PGPORT" "$PGUSER" "$name" >> "$TMPDIR/notifications/service.conf"
    done
    notificationGate="$TMPDIR/notifications/interrupted" \
      check_lean --run ${./gateways/NotificationProviders.lean} seed "$pg_bin/psql" \
        ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/notifications" ${interruptInbox}
    HYDRA_WEB_PSQL="$pg_bin/psql" check_lean --run ${./gateways/BuildNotificationJournals.lean} \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/notifications"
    echo "Comparing ordinary gateway build notifications with SQLite and PostgreSQL inboxes"
    "$pg_bin/createdb" notification_inbox
    mkdir "$TMPDIR/paired-notifications"
    printf '[inbox]\nhost=%s\nport=%s\nuser=%s\ndbname=notification_inbox\noptions=-clock_timeout=2s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/paired-notifications/service.conf"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 300s \
      ${pkgs.python3}/bin/python3 ${./control/PairedBuildNotifications.py} ${./control/NativeWorkerGateway.py} \
      ${pkgs.lib.getExe programs.hydra-web-gateway} ${pkgs.lib.getExe programs.hydra-lean-evaluator} \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$pg_bin/psql" ${pkgs.lib.getExe iets} ${pkgs.nix}/bin/nix \
      ${pkgs.bash}/bin/bash ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/paired-notifications"
    "$pg_bin/createdb" publisher_a
    "$pg_bin/createdb" publisher_b
    printf '[publisher]\nhost=%s\nport=%s\nuser=%s\ndbname=publisher_a\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/notifications/source.conf"
    HYDRA_WEB_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3 check_lean --run ${./gateways/BuildNotificationSource.lean} \
      seed "$pg_bin/psql" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/notifications"
    "$pg_bin/createdb" recoverable_resolution
    PGDATABASE=recoverable_resolution check_lean --run ${./compute/PostgresRecoverableResolution.lean} "$pg_bin/psql"
    PGDATABASE=recoverable_resolution check_lean --run ${./control/RecoverableResolution.lean} seed \
      "$pg_bin/psql" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/resolution.sqlite"
    "$pg_bin/createdb" native_admission
    PGDATABASE=native_admission check_lean --run ${./gateways/NativeAdmission.lean} postgres "$pg_bin/psql"
    "$pg_bin/createdb" native_catalog
    PGDATABASE=native_catalog check_lean --run ${./gateways/PostgresCatalog.lean} "$pg_bin/psql"
    echo "Checking executor directory comparisons and recovery across controller restarts"
    "$pg_bin/createdb" executor_directory
    for mode in seed recover; do
      PGDATABASE=executor_directory check_lean --run ${./control/ExecutorDirectoryPostgres.lean} "$mode" "$pg_bin/psql"
    done
    "$pg_bin/createdb" executor_directory_cli
    PGDATABASE=executor_directory_cli ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./control/ExecutorDirectoryCommand.py} \
      ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3 "$pg_bin/psql"
    echo "Checking independently opened PostgreSQL promotion route clients"
    for mode in seed publish recover; do
      check_lean --run ${./control/PromotionRoute.lean} "$mode" postgres "$pg_bin/psql" postgres
    done
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
      ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./control/PostgresJobsetRunRegistry.lean} races "$pg_bin/psql"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 20s "$pg_bin/psql" \
      --no-psqlrc --set ON_ERROR_STOP=1 \
      --command "SELECT setval('hydra_jobset_run_registry.invocations', 9223372036854775807)"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
      ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./control/PostgresJobsetRunRegistry.lean} exhausted "$pg_bin/psql"
    "$pg_bin/createdb" trigger_registry_rpc
    mkdir "$TMPDIR/postgres-trigger-registry"
    printf '[trigger-registry-test]\nhost=%s\nport=%s\ndbname=trigger_registry_rpc\nuser=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/postgres-trigger-registry/service.conf"
    check_lean --run ${./control/JobsetRegistryGrpc.lean} exercise postgres "$pg_bin/psql" \
      "$TMPDIR/postgres-trigger-registry/service.conf" \
      ${leanLibrary}/bin/hydra-trigger-registry ${leanLibrary}/bin/hydra-lean \
      ${./control/JobsetRegistryGrpc.lean} "$TMPDIR/postgres-trigger-registry"
    for owner in east west; do
      "$pg_bin/createdb" "trigger_$owner"
      printf '[%s]\nhost=%s\nport=%s\ndbname=trigger_%s\nuser=%s\n' \
        "$owner" "$PGHOST" "$PGPORT" "$owner" "$PGUSER" >> "$TMPDIR/postgres-trigger-registry/service.conf"
    done
    check_registry_owners() {
      check_lean --run ${./control/JobsetRegistryGrpc.lean} postgres-owners "$1" "$pg_bin/psql" \
        ${leanLibrary}/bin/hydra-trigger-registry "$TMPDIR/postgres-trigger-registry"
    }
    check_registry_owners seed
    "$pg_bin/createdb" evaluation_ranges
    check_lean --run ${./compute/PostgresEvaluationRanges.lean} "$pg_bin/psql" ${pkgs.sqlite.bin}/bin/sqlite3
    echo "Checking PostgreSQL evaluation pool bootstrap, replay, and writer fencing"
    for mode in fixed routed race history; do
      "$pg_bin/createdb" "evaluation_$mode"
      check_lean --run ${./gateways/PostgresEvaluationAdmission.lean} "$mode" "$pg_bin/psql" "evaluation_$mode"
    done
    echo "Checking shared PostgreSQL grant proposals across controller and writer restart"
    "$pg_bin/createdb" grant_proposals
    PGDATABASE=grant_proposals check_lean --run ${./control/PostgresGrantProposalJournal.lean} seed "$pg_bin/psql"
    echo "Checking named PostgreSQL reservation races, rollback and ledger identity"
    "$pg_bin/createdb" resource_pool
    "$pg_bin/createdb" resource_peer
    "$pg_bin/createdb" resource_large
    PGDATABASE=resource_pool check_lean --run ${./compute/ResourceReservation.lean} seed "$pg_bin/psql" resource_large resource_peer
    echo "Checking PostgreSQL evaluator retry turnover and hidden replies"
    "$pg_bin/createdb" evaluation_retry
    "$pg_bin/createdb" evaluation_retry_source
    "$pg_bin/createdb" evaluation_retry_atomic
    "$pg_bin/createdb" evaluation_retry_spare
    check_lean --run ${./control/PostgresEvaluationTurnover.lean} equal \
      "$pg_bin/psql" evaluation_retry_atomic evaluation_retry_spare
    PGDATABASE=evaluation_retry check_lean --run ${./control/PostgresEvaluationTurnover.lean} seed \
      "$pg_bin/psql" evaluation_retry_source ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/evaluation-retry"
    "$pg_bin/createdb" evaluation_retry_cli
    "$pg_bin/createdb" evaluation_retry_cli_source
    PGDATABASE=evaluation_retry_cli PATH=${pkgs.gzip}/bin check_lean --run ${./control/PostgresEvaluationTurnover.lean} cli \
      "$pg_bin/psql" evaluation_retry_cli_source ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/evaluation-retry-cli" \
      ${leanLibrary}/bin/hydra-evaluation-reconciler-postgres ${leanLibrary}/bin/hydra-lean-evaluator \
      ${pkgs.bash}/bin/bash ${pkgs.coreutils}/bin/chmod
    "$pg_bin/createdb" warm_ledger
    "$pg_bin/createdb" warm_ledger_peer
    PGDATABASE=warm_ledger check_lean --run ${./control/WarmLedgerPostgres.lean} seed "$pg_bin/psql" "$TMPDIR/warm-ledger-history" warm_ledger_peer
    "$pg_bin/createdb" warm_managed
    "$pg_bin/createdb" warm_generic
    PGDATABASE=warm_managed check_lean --run ${./control/WarmLedgerPostgres.lean} managed-seed "$pg_bin/psql" "$TMPDIR/managed-history" warm_generic
    "$pg_bin/createdb" warm_intake
    PGDATABASE=warm_intake check_lean --run ${./control/WarmLedgerPostgres.lean} managed-intake "$pg_bin/psql"
    "$pg_bin/createdb" warm_lease
    PGDATABASE=warm_lease check_lean --run ${./control/WarmLedgerPostgres.lean} managed-lease \
      "$pg_bin/psql" "$TMPDIR/warm-lease"
    "$pg_bin/createdb" warm_supervisor
    PGDATABASE=warm_supervisor check_lean --run ${./control/WarmLedgerPostgres.lean} managed-supervisor \
      "$pg_bin/psql" "$TMPDIR/warm-supervisor"
    "$pg_bin/createdb" warm_interrupted
    PGDATABASE=warm_interrupted check_lean --run ${./control/WarmLedgerPostgres.lean} managed-interrupted \
      "$pg_bin/psql" "$TMPDIR/warm-interrupted"
    "$pg_bin/createdb" warm_start
    PGDATABASE=warm_start PATH=${pkgs.gzip}/bin check_lean --run ${./control/ManagedWarmStart.lean} \
      "$pg_bin/psql" "$TMPDIR/warm-start"
    "$pg_bin/createdb" warm_claim_wait
    printf '[probe]\nhost=%s\nport=%s\ndbname=warm_claim_wait\nuser=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/claim-wait.conf"
    check_lean --run ${./control/ManagedClaimWait.lean} "$pg_bin/psql" "$TMPDIR/claim-wait.conf" "$TMPDIR" \
      ${leanLibrary}/bin/hydra-managed-warm-worker-postgres
    "$pg_bin/createdb" managed_admission_rpc
    PGDATABASE=managed_admission_rpc PATH=${pkgs.gzip}/bin check_lean --run ${./control/ManagedAdmissionGrpc.lean} "$pg_bin/psql"
    "$pg_bin/createdb" managed_group_admission
    PGDATABASE=managed_group_admission check_lean --run ${./control/ManagedWarmGroup.lean} "$pg_bin/psql"
    check_lean --run ${./control/GroupHostConfigDoc.lean} ${../docs/manual/HydraDocs/Deployment/Autoscaling.lean}
    check_lean --run ${./gateways/ScheduledOfflineFallback.lean}
    for exp_db in exp_managed exp_eval_a exp_eval_b; do
      "$pg_bin/createdb" "$exp_db"
      printf '[%s]\nhost=%s\nport=%s\ndbname=%s\nuser=%s\noptions=-cstatement_timeout=15s\n' \
        "$exp_db" "$PGHOST" "$PGPORT" "$exp_db" "$PGUSER" >> "$TMPDIR/expansion-services.conf"
    done
    check_lean --run ${./control/GroupExpansion.lean} "$pg_bin/psql" "$TMPDIR/expansion-services.conf" "$TMPDIR/expansion"
    for sr_db in sr_src_a sr_led_a sr_man sr_src_b sr_led_b sr_part_src sr_part_led sr_part_man; do
      "$pg_bin/createdb" "$sr_db"
      printf '[%s]\nhost=%s\nport=%s\ndbname=%s\nuser=%s\n' \
        "$sr_db" "$PGHOST" "$PGPORT" "$sr_db" "$PGUSER" >> "$TMPDIR/setup-receipt-services.conf"
    done
    check_lean --run ${./control/SetupReceiptRecovery.lean} \
      ${leanLibrary}/bin/hydra-managed-warm-setup-postgres "$pg_bin/psql" \
      "$TMPDIR/setup-receipt-services.conf" "$TMPDIR/setup-receipt"
    for sp_db in sp_src_a sp_led_a sp_man sp_src_b sp_led_b sp_part_src sp_part_led sp_part_man; do
      "$pg_bin/createdb" "$sp_db"
      printf '[%s]\nhost=%s\nport=%s\ndbname=%s\nuser=%s\n' \
        "$sp_db" "$PGHOST" "$PGPORT" "$sp_db" "$PGUSER" >> "$TMPDIR/setup-precommit-services.conf"
    done
    check_lean --run ${./control/SetupPrecommitRecovery.lean} \
      ${leanLibrary}/bin/hydra-managed-warm-setup-postgres "$pg_bin/psql" \
      "$TMPDIR/setup-precommit-services.conf" "$TMPDIR/setup-precommit"
    "$pg_bin/createdb" hg_managed
    printf '[hg_managed]\nhost=%s\nport=%s\ndbname=hg_managed\nuser=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/host-group-services.conf"
    check_lean --run ${./control/HostGroupElection.lean} \
      "$pg_bin/psql" "$TMPDIR/host-group-services.conf" "$TMPDIR/host-group"
    "$pg_bin/createdb" h16_plain
    "$pg_bin/createdb" h16_barrier
    printf '[h16_plain]\nhost=%s\nport=%s\ndbname=h16_plain\nuser=%s\n[h16_barrier]\nhost=%s\nport=%s\ndbname=h16_barrier\nuser=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/host-group-h16-services.conf"
    check_lean --run ${./control/HostGroupFencedActivation.lean} \
      "$pg_bin/psql" "$TMPDIR/host-group-h16-services.conf" "$TMPDIR/host-group-h16"
    for out_db in outage_managed outage_eval_a outage_eval_b outage_src_a outage_src_b; do
      "$pg_bin/createdb" "$out_db"
      printf '[%s]\nhost=%s\nport=%s\ndbname=%s\nuser=%s\n' \
        "$out_db" "$PGHOST" "$PGPORT" "$out_db" "$PGUSER" >> "$TMPDIR/outage-services.conf"
    done
    printf '[outage_alias]\nhost=%s\nport=%s\ndbname=outage_managed\nuser=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" >> "$TMPDIR/outage-services.conf"
    check_lean --run ${./gateways/EvaluatorOutageProgress.lean} postgres \
      "$pg_bin/psql" "$TMPDIR/outage-services.conf" "$TMPDIR/outage"
    for mp_db in mp_managed mp_eval mp_journal; do
      "$pg_bin/createdb" "$mp_db"
      printf '[%s]\nhost=%s\nport=%s\ndbname=%s\nuser=%s\n' \
        "$mp_db" "$PGHOST" "$PGPORT" "$mp_db" "$PGUSER" >> "$TMPDIR/multipage-services.conf"
    done
    check_lean --run ${./gateways/SealedMultiPageRecovery.lean} \
      "$pg_bin/psql" "$TMPDIR/multipage-services.conf"
    for pi_db in pi_r_src pi_r_led pi_r_man pi_r_spare pi_p_src_a pi_p_src_b pi_p_led_a pi_p_led_b pi_p_man pi_p_spare pi_o_src pi_o_led pi_o_man pi_oa_src pi_oa_led; do
      "$pg_bin/createdb" "$pi_db"
    done
    check_lean --run ${./control/SetupPartialInterruption.lean} \
      ${leanLibrary}/bin/hydra-managed-warm-setup-postgres "$pg_bin/psql" \
      "$PGHOST" "$PGPORT" "$PGUSER" "$TMPDIR/setup-partial"
    "$pg_bin/createdb" hg_prejoin_replay
    printf '[hg_managed]\nhost=%s\nport=%s\ndbname=hg_prejoin_replay\nuser=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/prejoin-replay-services.conf"
    check_lean --run ${./control/PrejoinCrossVersionReplay.lean} \
      "$pg_bin/psql" "$TMPDIR/prejoin-replay-services.conf" "$TMPDIR/prejoin-replay"
    for gb_svc in managed managed_fair source_a ledger_a source_b ledger_b source_c ledger_c; do
      "$pg_bin/createdb" "gb_$gb_svc"
      printf '[%s]\nhost=%s\nport=%s\ndbname=%s\nuser=%s\n' \
        "$gb_svc" "$PGHOST" "$PGPORT" "gb_$gb_svc" "$PGUSER" >> "$TMPDIR/group-budget-services.conf"
    done
    check_lean --run ${./gateways/SharedGroupEvaluationBudget.lean} \
      "$pg_bin/psql" "$TMPDIR/group-budget-services.conf"
    "$pg_bin/createdb" managed_warm_entry
    PGDATABASE=managed_warm_entry HYDRA_WARM_ENTRY_DIR="$TMPDIR/warm-entry" PATH=${pkgs.gzip}/bin \
      check_lean --run ${./gateways/ManagedWarmEntry.lean} "$pg_bin/psql" ${pkgs.lib.getExe packagedWorker} \
      ${warmEntryManager} ${warmEntryCommand} "$TMPDIR/warm-entry"
          ${restartPostgres}
    check_lean --run ${./gateways/NotificationProviders.lean} recover "$pg_bin/psql" \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/notifications" ${interruptInbox}
    HYDRA_WEB_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3 check_lean --run ${./gateways/BuildNotificationSource.lean} \
      recover "$pg_bin/psql" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/notifications"
    PGDATABASE=resource_pool check_lean --run ${./compute/ResourceReservation.lean} recover "$pg_bin/psql"
    PGDATABASE=warm_ledger check_lean --run ${./control/WarmLedgerPostgres.lean} recover "$pg_bin/psql" "$TMPDIR/warm-ledger-history"
    PGDATABASE=warm_managed check_lean --run ${./control/WarmLedgerPostgres.lean} managed-recover "$pg_bin/psql" "$TMPDIR/managed-history"
    PGDATABASE=evaluation_retry check_lean --run ${./control/PostgresEvaluationTurnover.lean} recover \
      "$pg_bin/psql" evaluation_retry_source ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/evaluation-retry"
    PGDATABASE=grant_proposals check_lean --run ${./control/PostgresGrantProposalJournal.lean} recover "$pg_bin/psql"
    check_registry_owners recover
    PGDATABASE=recoverable_resolution check_lean --run ${./control/RecoverableResolution.lean} recover \
      "$pg_bin/psql" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/resolution.sqlite"
        ''}
      ''
    );
    postgres-named = postgresNamed;
    nix-integration = mkShard "nix-integration" (
      pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
    native_nix_config=$'experimental-features = nix-command ca-derivations\nplugin-files =\nsubstitute = false\nmax-jobs = 1\nbuilders =\nbuild-users-group =\nsandbox = false\nuse-cgroups = false\nrequire-drop-supplementary-groups = false\n'
    mkdir "$TMPDIR/store-retention" "$TMPDIR/retained-publication"
    mkdir "$TMPDIR/named-queue-gateway"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./control/WorkerStartup.py} \
      ${leanLibrary}/bin/hydra-worker ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/worker-startup"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./control/NamedQueueGateway.py} ${./control/NativeWorkerGateway.py} \
      ${leanLibrary}/bin/hydra-web-gateway ${leanLibrary}/bin/hydra-lean-evaluator \
      ${leanLibrary}/bin/hydra-scheduler \
      ${leanLibrary}/bin/hydra-worker ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${pkgs.lib.getExe iets} ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
      ${pkgs.stdenv.hostPlatform.system} ${leanLibrary}/bin/hydra-lean ${./control/NamedPublicationGateway.lean} \
      "$TMPDIR/named-queue-gateway"
    mkdir "$TMPDIR/named-realization"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./control/NamedRealization.py} \
      ${leanLibrary}/bin/hydra-scheduler \
      ${leanLibrary}/bin/hydra-worker ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
      ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/named-realization" ${./control/NativeWorkerGateway.py}
    mkdir "$TMPDIR/native-worker-web"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./control/NativeWorkerGateway.py} \
      ${leanLibrary}/bin/hydra-web-gateway ${leanLibrary}/bin/hydra-lean-evaluator \
      ${leanLibrary}/bin/hydra-worker ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
      ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/native-worker-web"
    ${runNativeWorkerGateway "dynamic"}
    ${runNativeWorkerGateway "published"}
    ${runNativeWorkerGateway "planned-published"}
    ${runBuildNotifications}
    mkdir "$TMPDIR/remote-evaluation-admission"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./gateways/RemoteEvaluationAdmission.py} \
      ${leanLibrary}/bin/hydra-lean ${./gateways/RemoteEvaluationAdmission.lean} ${leanLibrary}/bin/hydra-lean-evaluator \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.bash}/bin/bash "$TMPDIR/remote-evaluation-admission" \
      ${leanLibrary}/bin/hydra-web-gateway ${leanLibrary}/bin/hydra-scheduler
    echo "Checking superseded evaluation recovery over native gRPC"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./control/EvaluationPrelaunch.py} ${./gateways/RemoteEvaluationAdmission.py} \
      ${leanLibrary}/bin/hydra-lean ${./control/EvaluationPrelaunch.lean} ${leanLibrary}/bin/hydra-lean-evaluator \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.bash}/bin/bash ${leanLibrary}/bin/hydra-scheduler
    echo "Checking guarded replacement after evaluator interruption"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./control/EvaluationRecovery.py} ${./gateways/RemoteEvaluationAdmission.py} \
      ${leanLibrary}/bin/hydra-lean ${./control/EvaluationRecovery.lean} ${leanLibrary}/bin/hydra-lean-evaluator \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.bash}/bin/bash ${leanLibrary}/bin/hydra-scheduler \
      ${./control/EvaluationPrelaunch.py}
    check_lean --run ${./gateways/JoinedEvaluationRetry.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/joined-evaluation-retry" \
      ${leanLibrary}/bin/hydra-scheduler ${leanLibrary}/bin/hydra-lean-evaluator
    retention_nix_config=$'experimental-features = nix-command\nplugin-files =\nsubstitute = false\n'
    echo "Checking evaluation-side derivation publication"
    mkdir "$TMPDIR/derivation-publication"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./compute/DerivationPublication.lean} \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/derivation-publication"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./gateways/ManagedEvalJobs.lean} \
      ${leanLibrary}/bin/hydra-lean-evaluator ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${pkgs.bash}/bin/bash ${pkgs.coreutils}/bin/chmod \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.stdenv.hostPlatform.system}
    mkdir "$TMPDIR/publication-repair"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./compute/PublicationRepair.lean} \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.stdenv.hostPlatform.system} \
      ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/publication-repair" ${leanLibrary}/bin/hydra-lean-evaluator
    echo "Checking provisioned worker scopes for successive derivations"
    NIX_CONFIG="$retention_nix_config"$'extra-experimental-features = ca-derivations\n' check_lean --run ${./gateways/LaunchScope.lean} \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.stdenv.hostPlatform.system} \
      "$TMPDIR/launch-scope-store" ${pkgs.sqlite.bin}/bin/sqlite3
    mkdir "$TMPDIR/native-worker-scope"
    scope_nix_config=$'experimental-features = nix-command\nsandbox = false\nuse-cgroups = false\nrequire-drop-supplementary-groups = false\nmax-jobs = 1\nbuild-users-group =\nbuilders =\nsubstituters =\nplugin-files =\nrequire-sigs = false\n'
    mkdir "$TMPDIR/measured-queue"
    # Iets can create /homeless-shelter on builders with a writable root.
    # Subsequent private Nix builds require that directory to stay absent.
    XDG_CACHE_HOME="$TMPDIR/measured-queue/cache" NIX_CONFIG="$scope_nix_config" check_lean --run ${./gateways/MeasuredQueue.lean} \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.lib.getExe iets} ${pkgs.nix}/bin \
      ${pkgs.bash}/bin/bash ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/measured-queue"
    mkdir "$TMPDIR/managed-nix-handover"
    NIX_CONFIG="$scope_nix_config"$'extra-experimental-features = ca-derivations\n' check_lean --run ${./gateways/ManagedNixHandover.lean} \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
      ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/managed-nix-handover"
    NIX_CONFIG="$scope_nix_config" check_lean --run ${./compute/DynamicNativeWorker.lean} \
      ${leanLibrary}/bin/hydra-worker ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
      ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/native-worker-scope"
    # Repeated collection in both stores can scan the host process table
    # when the builder does not provide an isolated PID namespace.
    NIX_CONFIG="$retention_nix_config" ${pkgs.coreutils}/bin/timeout --kill-after=5s 240s \
      ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./gateways/NamedRetention.lean} \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/named-retention"
    NIX_CONFIG="$retention_nix_config" ${pkgs.coreutils}/bin/timeout --kill-after=5s 240s \
      ${pkgs.python3}/bin/python3 ${./control/NamedDelivery.py} ${leanLibrary}/bin/hydra-lean \
      ${./control/NamedDelivery.lean} ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/named-delivery"
    for mode in prepare recover release replace; do
      NIX_CONFIG="$retention_nix_config" check_lean --run ${./storage/StoreRetention.lean} "$mode" \
        ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/store-retention" ${pkgs.bash}/bin/bash
    done
    echo "Checking verified derivation transfer after stock Nix origin loss"
    (
      replica_dir="$TMPDIR/derivation-replica"
      export NIX_CONF_DIR="$replica_dir/conf" NIX_USER_CONF_FILES=""
      mkdir -p "$NIX_CONF_DIR"
      export NIX_CONFIG=$'experimental-features = nix-command\nsandbox = false\nuse-cgroups = false\nrequire-drop-supplementary-groups = false\nmax-jobs = 1\nbuild-users-group =\nbuilders =\nsubstituters =\nplugin-files =\n'
      ${pkgs.nix}/bin/nix key generate-secret --key-name hydra-derivation-replica-fixture > "$replica_dir/key"
      public_key=$(${pkgs.nix}/bin/nix key convert-secret-to-public < "$replica_dir/key")
      export NIX_CONFIG="$NIX_CONFIG"$'extra-trusted-public-keys = '"$public_key"$'\n'
      check_lean --run ${./gateways/DerivationReplica.lean} \
        ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.stdenv.hostPlatform.system} \
        ${pkgs.pkgsStatic.bashNonInteractive}/bin/bash ${pkgs.coreutils}/bin/chmod \
        "$replica_dir/key" "$replica_dir" ${leanLibrary}/bin/hydra-run ${pkgs.sqlite.bin}/bin/sqlite3
      echo "Checking automatic named placement against private Nix stores"
      ${pkgs.coreutils}/bin/timeout --kill-after=5s 180s \
        ${pkgs.python3}/bin/python3 ${./control/WorkerLocality.py} ${./control/NativeWorkerGateway.py} \
        ${leanLibrary}/bin/hydra-scheduler ${leanLibrary}/bin/hydra-worker ${pkgs.sqlite.bin}/bin/sqlite3 \
        ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.stdenv.hostPlatform.system} \
        ${pkgs.pkgsStatic.bashNonInteractive}/bin/bash "$replica_dir/key" "$TMPDIR/worker-locality" \
        ${leanLibrary}/bin/hydra-lean ${./gateways/WorkerFootprint.lean} \
        ${../nixos-tests/kubernetes-warm-http.py} ${../nixos-tests/kubernetes-warm-cache.py}
    )
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./control/RetainedPublication.lean} nix \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/retained-publication"
    mkdir "$TMPDIR/native-publication"
    for mode in seed prepare commit verify; do
      native_sqlite=${pkgs.sqlite.bin}/bin/sqlite3
      if [[ "$mode" == commit ]]; then
        native_sqlite=${dropNativeInsertReply}
      fi
      NIX_CONFIG="$native_nix_config" check_lean --run ${./gateways/NativePublication.lean} "$mode" \
        "$native_sqlite" ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/native-publication"
    done
    cmp "${postgresNamed}/comparison.json" "$TMPDIR/native-publication/comparison.json"
    NIX_CONFIG="$native_nix_config" check_lean --run ${./gateways/NamedNativeResult.lean} \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/named-native-result"
    durable_dir="$TMPDIR/durable-s3-publication"
    mkdir -p "$durable_dir/conf"
    ${pkgs.nix}/bin/nix --extra-experimental-features nix-command key generate-secret \
      --key-name durable-test-1 > "$durable_dir/secret"
    durable_pub_key="$(${pkgs.nix}/bin/nix --extra-experimental-features nix-command key convert-secret-to-public < "$durable_dir/secret")"
    printf '%s\n' "$durable_pub_key" > "$durable_dir/public"
    nix_empty_trust=$'experimental-features = nix-command\nplugin-files =\nsubstitute = false\nrequire-sigs = true\ntrusted-public-keys =\nextra-trusted-public-keys =\n'
    nix_durable_trust=$'experimental-features = nix-command\nplugin-files =\nsubstitute = false\nrequire-sigs = true\nextra-trusted-public-keys =\ntrusted-public-keys = '"$durable_pub_key"$'\n'
    NIX_CONF_DIR="$durable_dir/conf" NIX_USER_CONF_FILES="" NIX_CONFIG="$nix_durable_trust" \
      check_lean --run ${./compute/DurableS3Publication.lean} seed \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$durable_dir"
    NIX_CONF_DIR="$durable_dir/conf" NIX_USER_CONF_FILES="" NIX_CONFIG="$nix_empty_trust" \
      check_lean --run ${./compute/DurableS3Publication.lean} recover \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$durable_dir"
    NIX_CONF_DIR="$durable_dir/conf" NIX_USER_CONF_FILES="" NIX_CONFIG="$nix_durable_trust" \
      check_lean --run ${./compute/DurableS3Publication.lean} preloaded-sigs \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$durable_dir"
    mkdir "$TMPDIR/reserved-evidence"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./control/ReservedEvidence.lean} nix \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/reserved-evidence"
    mkdir "$TMPDIR/web-retained-publication" "$TMPDIR/web-reserved-publication"
    for mode in record reopen; do
      NIX_CONFIG="$retention_nix_config" check_lean --run ${./gateways/WebRetainedPublication.lean} "$mode" \
        ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/web-retained-publication"
    done
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./gateways/WebRetainedPublication.lean} record-reserved \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/web-reserved-publication"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./gateways/WebRetainedPublication.lean} reopen-reserved \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store \
      "$TMPDIR/web-reserved-publication" ${pkgs.lib.getExe pkgs.curl}
    mkdir "$TMPDIR/managed-retention"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./control/ManagedRetention.lean} nix \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/managed-retention"
    mkdir "$TMPDIR/execution-boundary"
    check_lean --run ${./gateways/ExecutionBoundary.lean} exercise \
      ${leanLibrary}/bin/hydra-lean ${./gateways/ExecutionBoundary.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
      "$TMPDIR/execution-boundary"
    check_lean --run ${./gateways/ManagedNixResult.lean} "$TMPDIR/execution-boundary"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./control/ShardAuthorityCut.py} \
      ${leanLibrary}/bin/hydra-lean ${pkgs.sqlite.bin}/bin/sqlite3 ${./control/ShardAuthorityCut.lean}
      ''
    );
  };
in
pkgs.runCommand "hydra-lean-laws" {
  passthru = {
    inherit tests shards;
  };
} ''
  # Retain direct runtime dependencies on the production library and farm
  # required by scripts/check-isolation.py.
  test -d ${leanLibrary}
  test -d ${leanRuntime.production}
  mkdir -p "$out"
  ${pkgs.lib.concatStringsSep "\n" (
    pkgs.lib.mapAttrsToList (name: drv: "ln -s ${drv} \"$out/${name}\"") shards
  )}
''
