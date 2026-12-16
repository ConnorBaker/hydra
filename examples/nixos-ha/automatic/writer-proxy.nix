{
  lib,
  members,
  source ? null,
}:
lib.mkAfter ''
  listen registry_writer
    bind 127.0.0.1:5432
    mode tcp
    ${lib.optionalString (source != null) "source ${source}\n  "}option httpchk GET /primary
    http-check expect status 200
    default-server inter 1s fall 1 rise 2 on-marked-down shutdown-sessions
    ${lib.concatStringsSep "\n  " (
      lib.mapAttrsToList (node: ip: "server ${node} ${ip}:5432 check port 8008") members
    )}
''
