{ pkgs, leanLibrary }:

pkgs.runCommand "hydra-lean-laws" { } ''
  export TMPDIR="$PWD/lean-tmp"
  mkdir -p "$TMPDIR"
  echo "Checking Lean denotation, reconciliation, and placement"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --stdin < ${./denotation.lean}
  echo "Checking the model-backed realization handoff"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./RealizationHandoff.lean}
  echo "Checking model-backed report materialization"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./ReportMaterialization.lean}
  echo "Checking jobset registration and evaluator journal recovery across processes"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./JobsetRunRegistry.lean} \
    record ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/jobset-runs.sqlite3"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./JobsetRunRegistry.lean} \
    recover ${pkgs.sqlite.bin}/bin/sqlite3 "$PWD/jobset-runs.sqlite3"
  ${pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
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
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
      ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./PostgresJobsetRunRegistry.lean} races "$pg_bin/psql"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 20s "$pg_bin/psql" \
      --no-psqlrc --set ON_ERROR_STOP=1 \
      --command "SELECT setval('hydra_jobset_run_registry.invocations', 9223372036854775807)"
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
      ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./PostgresJobsetRunRegistry.lean} exhausted "$pg_bin/psql"
  ''}
  touch "$out"
''
