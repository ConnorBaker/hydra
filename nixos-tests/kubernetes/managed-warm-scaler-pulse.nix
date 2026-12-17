# Test-only psql in the elected jobset image. Use the Helm Pod's existing
# emptyDir to park one complete request before it reaches PostgreSQL.
{ pkgs }:
pkgs.writeShellApplication {
  name = "psql";
  inheritPath = false;
  runtimeInputs = [
    pkgs.coreutils
    pkgs.gnugrep
  ];
  text = ''
    umask 077
    client=${pkgs.postgresql_17}/bin/psql
    arm=/tmp/hold-pulse
    parked=/tmp/parked-pulse
    case "$1" in
      arm)
        touch "$arm"
        exit 0
        ;;
      export)
        base64 -w0 "$parked"
        exit 0
        ;;
      replay)
        # Preserve argument boundaries and the final newline of the SQL.
        # The driver verifies the captured options before delivery.
        base64 -d | {
          mapfile -d "" -t fields
          printf '%s' "''${fields[-1]}" | env -i PGSERVICEFILE="''${fields[0]}" \
            PGCONNECT_TIMEOUT="''${fields[1]}" "$client" "''${fields[@]:2:''${#fields[@]}-3}"
        }
        exit 0
        ;;
    esac
    if ! test -f "$arm"; then
      exec "$client" "$@"
    fi
    pending=$(mktemp -d /tmp/psql.XXXXXX)
    trap 'rm -rf "$pending"' EXIT
    cat > "$pending/sql"
    if grep -Fq 'UPDATE hydra_resource_reserved.warm_fleet SET pulse = pulse + 1' "$pending/sql"; then
      {
        printf '%s\0' "$PGSERVICEFILE" "$PGCONNECT_TIMEOUT" "$@"
        cat "$pending/sql"
      } > "$pending/request"
      ln "$pending/request" "$parked"
      exec sleep 180
    fi
    "$client" "$@" < "$pending/sql"
  '';
}
