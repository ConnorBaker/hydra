{
  lib,
  fleetDatabases,
  roleDatabases,
  pgCaPath,
}:
let
  # libpq parseServiceFile() reads values after '=' literally without backslash
  # unescaping; reject newlines and leading/trailing whitespace.
  literal =
    value: !(lib.hasInfix "\n" value || lib.hasInfix "\r" value) && value == lib.strings.trim value;
  pgServiceConf =
    {
      writer,
      password ? null,
      caPath ? pgCaPath,
      user ? "hydra_control",
      databases ? fleetDatabases,
      entries ? null,
      port ? 5432,
      sslmode ? "verify-full",
      detectSilentPeer ? false,
      localWriterProxy ? false,
    }:
    let
      rows =
        if entries != null then
          entries
        else
          lib.genAttrs databases (_: {
            inherit user password;
          });
      renderRow =
        db: entry:
        assert
          entry.password != null
          && lib.all literal [
            db
            writer
            (toString port)
            entry.user
            entry.password
            sslmode
          ];
        assert caPath == null || literal (toString caPath);
        lib.concatStringsSep "\n" (
          [
            "[${db}]"
            "host=${writer}"
            "port=${toString port}"
            "user=${entry.user}"
            "password=${entry.password}"
            "dbname=${db}"
            "sslmode=${sslmode}"
          ]
          # Linux libpq socket options. Bound detection of an unreachable
          # peer on an *established* connection, not query execution time.
          ++ lib.optionals detectSilentPeer [
            "keepalives=1"
            "keepalives_idle=10"
            "keepalives_interval=5"
            "keepalives_count=3"
            "tcp_user_timeout=30000"
          ]
          # An application VM can disappear together with its local
          # HAProxy. Client-side keepalives do not run on the remaining
          # half of that connection. Probe from PostgreSQL as well, before
          # another proxy's 30s inactivity timeout can abort a blocked pass.
          # These are session GUCs, not replication or statement timeouts.
          ++ lib.optional localWriterProxy (
            "options=-c tcp_keepalives_idle=5 -c tcp_keepalives_interval=2"
            + " -c tcp_keepalives_count=3 -c tcp_user_timeout=10000"
          )
          ++ lib.optional (
            caPath != null && (sslmode == "verify-ca" || sslmode == "verify-full")
          ) "sslrootcert=${caPath}"
        )
        + "\n\n";
    in
    lib.concatMapAttrsStringSep "" renderRow rows;

  roleServiceConf =
    { role, ... }@args:
    # Explicit rows take precedence over databases/user in the low-level
    # renderer. A role-scoped profile must not allow that override.
    assert lib.assertMsg (
      roleDatabases ? ${role} && (args.entries or null) == null
    ) "Expected a known fleet role without explicit login overrides";
    pgServiceConf (
      builtins.removeAttrs args [ "role" ]
      // {
        user = "hydra_${lib.replaceStrings [ "-" ] [ "_" ] role}";
        databases = roleDatabases.${role};
      }
    );
in
{
  inherit pgServiceConf roleServiceConf;
}
