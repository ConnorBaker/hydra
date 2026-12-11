{ pkgs, leanLibrary }:

let
  dropLaunchReply = pkgs.writeShellScript "drop-postgres-launch-reply" ''
    response=$(${pkgs.postgresql_17}/bin/psql "$@") || exit $?
    if [ "$response" = acquired ]; then
      printf '%s\n' 'injected lost PostgreSQL launch reply after commit' >&2
      exit 24
    fi
    printf '%s\n' "$response"
  '';
  managedWorkerSystemd = pkgs.writeShellScript "managed-worker-test-systemd" ''
    test -z "''${PGPASSWORD+x}" || exit 30
    while [ "$#" -gt 0 ] && [ "$1" != -- ]; do shift; done
    test "$#" -gt 1 || exit 31
    shift
    exec "$@"
  '';
  managedWorkerNix = pkgs.writeShellScript "managed-worker-test-nix" ''
    test -z "''${PGPASSWORD+x}" || exit 32
    for argument in "$@"; do
      case "$argument" in
        derivation)
          printf '%s\n' '{"version":4,"derivations":{"selected.drv":{"version":4,"system":"fixture","outputs":{"out":{"path":"expected"}},"inputs":{"drvs":{},"srcs":[]}}}}'
          exit ;;
        build)
          printf '%s\n' '[{"drvPath":"/nix/store/selected.drv","outputs":{"out":"/nix/store/expected"}}]'
          exit ;;
      esac
    done
    exit 33
  '';
in
pkgs.runCommand "hydra-lean-laws" { } ''
  export TMPDIR="$PWD/lean-tmp"
  mkdir -p "$TMPDIR"
  check_lean() {
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
      ${leanLibrary}/bin/hydra-lean -DwarningAsError=true "$@"
  }
  echo "Checking Lean denotation, reconciliation, and placement"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --stdin < ${./denotation.lean}
  echo "Checking the model-backed realization handoff"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./RealizationHandoff.lean}
  echo "Checking model-backed report materialization"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./ReportMaterialization.lean}
  check_lean --run ${./EvaluatorGrpcDeadline.lean}
  check_lean --run ${./GrpcReceiveBudget.lean}
  check_lean --run ${./PlacementUpload.lean}
  check_lean --run ${./EvaluatorReportChunks.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/report-chunks.sqlite3"
  echo "Checking optional and attributed evaluation metrics"
  mkdir "$TMPDIR/usage"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./EvaluatorUsage.lean} \
    files "$TMPDIR/usage"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./IetsStats.lean}
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./ShardPlanner.lean}
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./ParallelEvaluation.lean}
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true ${./PhaseAdvice.lean}
  check_lean --run ${./PhaseTelemetry.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$PWD/phase-telemetry.sqlite" "$PWD/phase-forecast.json"
  mkdir "$TMPDIR/realization-telemetry"
  check_lean --run ${./RealizationTelemetry.lean} ${pkgs.bash}/bin/bash \
    ${pkgs.coreutils}/bin/chmod "$TMPDIR/realization-telemetry"
  check_lean --run ${./PhaseSampler.lean} "$TMPDIR/portable-profile.json"
  echo "Checking jobset registration and evaluator journal recovery across processes"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./JobsetRunRegistry.lean} \
    record ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/jobset-runs.sqlite3"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./JobsetRunRegistry.lean} \
    recover ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/jobset-runs.sqlite3"
  check_lean --run ${./JobsetRecovery.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/jobset-recovery.sqlite3"
  mkdir "$TMPDIR/sqlite-trigger-registry"
  check_lean --run ${./JobsetRegistryGrpc.lean} exercise sqlite ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/sqlite-trigger-registry/registry.sqlite3" \
    ${leanLibrary}/bin/hydra-trigger-registry ${leanLibrary}/bin/hydra-lean \
    ${./JobsetRegistryGrpc.lean} "$TMPDIR/sqlite-trigger-registry"
  check_lean --run ${./JobsetRegistryGrpc.lean} volume \
    ${leanLibrary}/bin/hydra-lean ${./JobsetRegistryGrpc.lean}
  ${pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
    echo "Checking promotion with an applied WAL watermark and persistent writer fence"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./PostgresPromotion.py} \
      ${leanLibrary}/bin/hydra-lean ${./PostgresPromotion.lean} \
      ${pkgs.postgresql_17}/bin ${pkgs.sqlite.bin}/bin/sqlite3
    echo "Checking direct PostgreSQL promotion with transaction-scoped fencing"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./PostgresPromotion.py} cooperative \
      ${leanLibrary}/bin/hydra-lean ${./PostgresGate.lean} \
      ${pkgs.postgresql_17}/bin ${pkgs.sqlite.bin}/bin/sqlite3
    echo "Checking an independent route authority through a fenced data writer handoff"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./PostgresPromotion.py} route-authority \
      ${leanLibrary}/bin/hydra-lean ${./PromotionRouteComposition.lean} \
      ${../lean/HydraPostgresPromotionMain.lean} ${pkgs.postgresql_17}/bin ${pkgs.sqlite.bin}/bin/sqlite3
    echo "Checking promotion through independent fencing after PostgreSQL endpoint loss"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./PostgresPartition.py} ${./PostgresPromotion.py} \
      ${leanLibrary}/bin/hydra-lean ${./PostgresPartition.lean} \
      ${pkgs.postgresql_17}/bin ${pkgs.sqlite.bin}/bin/sqlite3
    echo "Checking independent controllers against a PostgreSQL jobset registry"
    pg_bin=${pkgs.postgresql_17}/bin
    export PGDATA="$PWD/jobset-postgres" PGHOST="$TMPDIR/pgsock" PGPORT=55432
    export PGDATABASE=postgres PGUSER=hydra_fixture PGCONNECT_TIMEOUT=5
    mkdir "$PGHOST"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s "$pg_bin/initdb" \
      --no-locale --encoding=UTF8 --auth=trust --username="$PGUSER"
    printf "listen_addresses = '%s'\nunix_socket_directories = '%s'\nport = %s\n" \
      "" "$PGHOST" "$PGPORT" >> "$PGDATA/postgresql.conf"
    trap '${pkgs.coreutils}/bin/timeout --kill-after=5s 25s "$pg_bin/pg_ctl" -w -m immediate stop || true' EXIT
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 30s "$pg_bin/pg_ctl" -w -l "$TMPDIR/postgres.log" start
    echo "Checking independently opened PostgreSQL promotion route clients"
    for mode in seed publish recover; do
      check_lean --run ${./PromotionRoute.lean} "$mode" postgres "$pg_bin/psql" postgres
    done
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
      ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./PostgresJobsetRunRegistry.lean} races "$pg_bin/psql"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 20s "$pg_bin/psql" \
      --no-psqlrc --set ON_ERROR_STOP=1 \
      --command "SELECT setval('hydra_jobset_run_registry.invocations', 9223372036854775807)"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
      ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./PostgresJobsetRunRegistry.lean} exhausted "$pg_bin/psql"
    "$pg_bin/createdb" trigger_registry_rpc
    mkdir "$TMPDIR/postgres-trigger-registry"
    printf '[trigger-registry-test]\nhost=%s\nport=%s\ndbname=trigger_registry_rpc\nuser=%s\n' \
      "$PGHOST" "$PGPORT" "$PGUSER" > "$TMPDIR/postgres-trigger-registry/service.conf"
    check_lean --run ${./JobsetRegistryGrpc.lean} exercise postgres "$pg_bin/psql" \
      "$TMPDIR/postgres-trigger-registry/service.conf" \
      ${leanLibrary}/bin/hydra-trigger-registry ${leanLibrary}/bin/hydra-lean \
      ${./JobsetRegistryGrpc.lean} "$TMPDIR/postgres-trigger-registry"
    echo "Checking PostgreSQL evaluation pool bootstrap, replay, and writer fencing"
    for mode in fixed routed race history; do
      "$pg_bin/createdb" "evaluation_$mode"
      check_lean --run ${./PostgresEvaluationAdmission.lean} "$mode" "$pg_bin/psql" "evaluation_$mode"
    done
    echo "Checking exact PostgreSQL worker launch recovery"
    check_lean --run ${./PostgresLaunchRecovery.lean} seed "$pg_bin/psql"
    check_lean --run ${./PostgresLaunchRecovery.lean} lose-reply ${dropLaunchReply}
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 30s "$pg_bin/pg_ctl" \
      -w -m immediate -l "$TMPDIR/postgres.log" restart
    check_lean --run ${./PostgresLaunchRecovery.lean} recover "$pg_bin/psql"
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
    check_lean --run ${./PostgresWorkerDeployment.lean} "$pg_bin/psql" "$launch_service" \
      ${leanLibrary}/bin/hydra-worker ${managedWorkerNix} ${managedWorkerSystemd} "$TMPDIR/postgres-worker" 55811
  ''}
  echo "Checking attributed publication, notification reconciliation, and durable recovery"
  check_lean ${./JobPublication.lean}
  check_lean --run ${./PublicationEvidence.lean}
  check_lean --run ${./ArtifactCapabilities.lean}
  check_lean --run ${./Notifications.lean}
  check_lean --run ${./PositiveDiscovery.lean}
  check_lean --run ${./LiveAdmission.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  check_lean ${./PreparedPlacement.lean}
  mkdir "$TMPDIR/placement-retirement"
  check_lean --run ${./SQLiteProposalRetirement.lean} exercise \
    ${leanLibrary}/bin/hydra-lean ${./SQLiteProposalRetirement.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/placement-retirement"
  mkdir "$TMPDIR/retiring-admission"
  check_lean --run ${./RetiringAdmission.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/retiring-admission"
  mkdir "$TMPDIR/resource-reservation"
  check_lean --run ${./ResourceReservation.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/resource-reservation"
  mkdir "$TMPDIR/durable-queue"
  check_lean --run ${./DurableQueue.lean} \
    ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/durable-queue"
  check_lean --run ${./AdmissionReport.lean} \
    ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3
  mkdir "$TMPDIR/durable-queue-identity"
  check_lean --run ${./DurableQueueIdentity.lean} \
    ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/durable-queue-identity"
  mkdir "$TMPDIR/shared-realization"
  check_lean --run ${./SharedRealization.lean} exercise \
    ${leanLibrary}/bin/hydra-lean ${./SharedRealization.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/shared-realization"
  check_lean --run ${./EvaluatorProfileConfig.lean}
  check_lean --run ${./IetsContext.lean} quota ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/iets-context.sqlite3"
  check_lean --run ${./IetsCoverage.lean}
  check_lean --run ${./IetsInventory.lean}
  check_lean --run ${./IetsInventoryJournal.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/iets-inventory-journal.sqlite3"
  check_lean --run ${./IetsUnsatisfied.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/iets-unsatisfied.sqlite3"
  check_lean --run ${./PromotionGuards.lean}
  check_lean --run ${./PromotionPartitionFence.lean}
  check_lean --run ${./ShardReports.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-reports.sqlite3"
  check_lean --run ${./ShardMaterialize.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-materialize.sqlite3"
  for mode in typed-seed typed-close; do
    check_lean --run ${./ShardMaterialize.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-iets.sqlite3"
  done
  for mode in seed advance finish recover; do
    check_lean --run ${./ShardRestart.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-restart.sqlite3"
  done
  for mode in seed resume finish; do
    check_lean --run ${./ShardReplayCheckpoint.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shard-replay-checkpoint.sqlite3"
  done
  mkdir "$TMPDIR/shard-replacement"
  for mode in seed replace reopen; do
    check_lean --run ${./ShardReplacement.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/shard-replacement"
  done
  for mode in seed publish recover; do
    check_lean --run ${./PromotionRoute.lean} "$mode" sqlite ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/promotion-route.sqlite3"
  done
  for mode in record recover verify; do
    check_lean --run ${./RetainedPublication.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/retained-publication.sqlite3"
  done
  check_lean --run ${./ManagedRetention.lean} sql ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/managed-retention.sqlite3"
  for mode in record recover; do
    check_lean --run ${./SQLiteEvidence.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/evidenced.sqlite3"
  done
  for mode in seed recover race; do
    check_lean --run ${./ReservedEvidence.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/reserved-evidence.sqlite3"
  done
  for mode in seed commit recover; do
    check_lean --run ${./ShardAuthority.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/shards.sqlite3"
  done
  for mode in seed claim recover; do
    check_lean --run ${./WorkerRecovery.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/worker.sqlite3"
  done
  for mode in seed claim confirm settle; do
    check_lean --run ${./ManagedWorkerRecovery.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/worker-managed.sqlite3"
  done
  for mode in seed-cold recover-cold retry-cold; do
    check_lean --run ${./ManagedWorkerRecovery.lean} "$mode" ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/worker-cold.sqlite3"
  done
  check_lean --run ${./ManagedWorkerRecovery.lean} paged ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/worker-paged.sqlite3"
  check_lean --run ${./ManagedWorkerRecovery.lean} namespaces ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$PWD/worker-pools.sqlite3"
  check_lean --run ${./WorkerDispatch.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$PWD/controller-worker.sqlite3"
  check_lean --run ${./JobsetPlacement.lean}
  check_lean --run ${./NativeWorkerAuthority.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$PWD/native-worker-authority.sqlite3"
  ${pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
    mkdir "$TMPDIR/store-retention" "$TMPDIR/retained-publication"
    mkdir "$TMPDIR/native-worker-web"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./NativeWorkerGateway.py} \
      ${leanLibrary}/bin/hydra-web-gateway ${leanLibrary}/bin/hydra-evaluator \
      ${leanLibrary}/bin/hydra-worker ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
      ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/native-worker-web"
    mkdir "$TMPDIR/native-worker-dynamic-web"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./NativeWorkerGateway.py} --dynamic \
      ${leanLibrary}/bin/hydra-web-gateway ${leanLibrary}/bin/hydra-evaluator \
      ${leanLibrary}/bin/hydra-worker ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
      ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/native-worker-dynamic-web"
    mkdir "$TMPDIR/remote-evaluation-admission"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
      ${pkgs.python3}/bin/python3 ${./RemoteEvaluationAdmission.py} \
      ${leanLibrary}/bin/hydra-lean ${./RemoteEvaluationAdmission.lean} ${leanLibrary}/bin/hydra-evaluator \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.bash}/bin/bash "$TMPDIR/remote-evaluation-admission" \
      ${leanLibrary}/bin/hydra-web-gateway
    retention_nix_config=$'experimental-features = nix-command\nplugin-files =\nsubstitute = false\n'
    echo "Checking provisioned worker scopes for successive derivations"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./LaunchScope.lean} \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.stdenv.hostPlatform.system} \
      "$TMPDIR/launch-scope-store"
    mkdir "$TMPDIR/native-worker-scope"
    scope_nix_config=$'experimental-features = nix-command\nsandbox = false\nuse-cgroups = false\nrequire-drop-supplementary-groups = false\nmax-jobs = 1\nbuild-users-group =\nbuilders =\nsubstituters =\nplugin-files =\nrequire-sigs = false\n'
    NIX_CONFIG="$scope_nix_config" check_lean --run ${./DynamicNativeWorker.lean} \
      ${leanLibrary}/bin/hydra-worker ${pkgs.sqlite.bin}/bin/sqlite3 \
      ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
      ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/native-worker-scope"
    for mode in prepare recover release replace; do
      NIX_CONFIG="$retention_nix_config" check_lean --run ${./StoreRetention.lean} "$mode" \
        ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/store-retention"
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
      check_lean --run ${./DerivationReplica.lean} \
        ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.stdenv.hostPlatform.system} \
        ${pkgs.pkgsStatic.bashNonInteractive}/bin/bash ${pkgs.coreutils}/bin/chmod \
        "$replica_dir/key" "$replica_dir"
    )
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./RetainedPublication.lean} nix \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/retained-publication"
    mkdir "$TMPDIR/reserved-evidence"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./ReservedEvidence.lean} nix \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/reserved-evidence"
    mkdir "$TMPDIR/web-retained-publication" "$TMPDIR/web-reserved-publication"
    for mode in record reopen; do
      NIX_CONFIG="$retention_nix_config" check_lean --run ${./WebRetainedPublication.lean} "$mode" \
        ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/web-retained-publication"
    done
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./WebRetainedPublication.lean} record-reserved \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/web-reserved-publication"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./WebRetainedPublication.lean} reopen-reserved \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store \
      "$TMPDIR/web-reserved-publication" ${pkgs.lib.getExe pkgs.curl}
    mkdir "$TMPDIR/managed-retention"
    NIX_CONFIG="$retention_nix_config" check_lean --run ${./ManagedRetention.lean} nix \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store "$TMPDIR/managed-retention"
    mkdir "$TMPDIR/execution-boundary"
    check_lean --run ${./ExecutionBoundary.lean} exercise \
      ${leanLibrary}/bin/hydra-lean ${./ExecutionBoundary.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
      "$TMPDIR/execution-boundary"
    check_lean --run ${./ManagedNixResult.lean} "$TMPDIR/execution-boundary"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
      ${pkgs.python3}/bin/python3 ${./ShardAuthorityCut.py} \
      ${leanLibrary}/bin/hydra-lean ${pkgs.sqlite.bin}/bin/sqlite3 ${./ShardAuthorityCut.lean}
  ''}
  touch "$out"
''
