{ pkgs }:
pkgs.writeShellScript "old-session" ''
  set -eu
  export PGAPPNAME=hydra_stale
  if ${pkgs.postgresql_17}/bin/psql -Xqw -v ON_ERROR_STOP=1 -h "$1" -U hydra_registry -d "dbname=hydra_registry tcp_user_timeout=5000" <<'SQL'
  BEGIN;
  CREATE TABLE public.uncommitted(n int);
  \! ${pkgs.coreutils}/bin/touch /run/session-ready; while ! test -e /run/commit; do ${pkgs.coreutils}/bin/sleep 0.2; done
  COMMIT;
  SQL
  then
    ${pkgs.coreutils}/bin/touch /run/unexpected-commit
  else
    ${pkgs.coreutils}/bin/touch /run/session-rejected
  fi
''
