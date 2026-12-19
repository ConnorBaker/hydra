{
  pkgs,
  leanRuntime,
  service,
}:

let
  lean = pkgs.lib.getExe (leanRuntime.interpreterFor [ "lean-tests/control/ManagedAdmissionGrpc.lean" ]);
  postgres = pkgs.postgresql;
  timeout = "${pkgs.coreutils}/bin/timeout";
in
pkgs.runCommand "hydra-managed-admission-service" { } ''
  export TMPDIR="$PWD/admission-tmp"
  mkdir -p "$TMPDIR/pgsock"
  export PGDATA="$TMPDIR/data" PGHOST="$TMPDIR/pgsock" PGPORT=55432
  export PGDATABASE=postgres PGUSER=hydra_fixture
  ${timeout} --kill-after=5s 30s ${postgres}/bin/initdb \
    --no-locale --encoding=UTF8 --auth=trust --username="$PGUSER"
  trap '${timeout} --kill-after=5s 15s ${postgres}/bin/pg_ctl -w -m immediate stop || true' EXIT
  printf "listen_addresses = '%s'\nunix_socket_directories = '%s'\nport = %s\n" \
    "" "$PGHOST" "$PGPORT" >> "$PGDATA/postgresql.conf"
  ${timeout} --kill-after=5s 20s ${postgres}/bin/pg_ctl -w -l "$TMPDIR/postgres.log" start
  printf '[fixture]\nhost=%s\nport=%s\nuser=%s\ndbname=%s\n' \
    "$PGHOST" "$PGPORT" "$PGUSER" "$PGDATABASE" > "$TMPDIR/service.conf"
  PATH=${pkgs.gzip}/bin ${timeout} --kill-after=5s 60s \
    ${lean} -DwarningAsError=true --run ${./ManagedAdmissionGrpc.lean} \
    ${postgres}/bin/psql ${pkgs.lib.getExe service} "$TMPDIR/service.conf" "$TMPDIR/listener.json"
  touch "$out"
''
