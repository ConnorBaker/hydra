# Exercise the pin's pre_promote program, not a reimplementation of its
# predicate. Relocate just its Unix socket for this disposable PG pair.
{ hydra, pkgs }:
let
  modules = hydra.lib.groupedHA {
    inherit hydra;
    db1 = "10.42.0.30";
    db2 = "10.42.1.30";
    db3 = "10.42.2.30";
    first = "10.42.0.21";
    second = "10.42.1.21";
    virtualIP = "10.42.0.99";
    interface = "eth1";
    authority = "local";
    environmentFiles = { };
  };
  patroni = (modules.db1 { inherit pkgs; }).services.patroni;
  python = pkgs.python3.withPackages (p: [ p.psycopg2 ]);
in
pkgs.runCommand "hydra-postgres-replay-guard" { nativeBuildInputs = [ patroni.postgresqlPackage ]; }
  ''
    set -eu
    substitute ${patroni.settings.postgresql.pre_promote} guard \
      --replace-fail '-h /var/lib/patroni' '-h "$PGHOST"'
    chmod +x guard
    export PGUSER=postgres PGDATABASE=postgres PGHOST="$TMPDIR/source"
    mkdir "$PGHOST" "$TMPDIR/target"
    initdb --no-locale --encoding=UTF8 --username=postgres --auth-host=reject --auth-local=trust -D writer
    cleanup() {
      for dir in reader writer; do
        if test -s "$dir/postmaster.pid"; then pg_ctl -D "$dir" -w -m immediate stop; fi
      done
    }
    trap cleanup EXIT
    opts="-c listen_addresses= -c autovacuum=off -c wal_level=replica -c fsync=on -c synchronous_commit=remote_apply"
    pg_ctl -D writer -w -l writer.log -o "-k '$PGHOST' $opts" start
    psql -Xqw -v ON_ERROR_STOP=1 -c 'CREATE EXTENSION pg_walinspect; CREATE TABLE marker (id int PRIMARY KEY)'
    pg_basebackup -D reader -X stream -c fast -R
    echo "primary_conninfo = 'host=$PGHOST user=postgres application_name=witness'" >>reader/postgresql.auto.conf
    echo "synchronous_standby_names = 'witness'" >>writer/postgresql.conf
    pg_ctl -D writer reload
    pg_ctl -D reader -w -l reader.log -o "-k '$TMPDIR/target' $opts" start
    # The lab never promotes. Reopen only its original PGDATA, with the
    # same private socket and server options, after checking the cold gap.
    export LAB_WRITER_OPTIONS="-k '$PGHOST' $opts"
    timeout 65 ${python}/bin/python3 -Bu ${./replay.py} || {
      tail -n 14 writer.log reader.log >&2
      exit 1
    }
    touch "$out"
  ''
