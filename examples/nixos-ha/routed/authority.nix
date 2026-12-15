# The route database owns the promotion history. The data cluster has its own gate.
{
  lib,
  primary,
  standby,
  interface,
  promoter,
  readers,
}:
let
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
  private = "(10[.]${octet}|172[.](1[6-9]|2[0-9]|3[01])|192[.]168)[.]${octet}[.]${octet}";
  clients = [ promoter ] ++ readers;
  pair = import ../postgres-pair.nix {
    inherit
      lib
      primary
      standby
      interface
      ;
    name = "route";
    applicationHBA = ''
      host hydra_route hydra_route_owner ${promoter}/32 trust
      ${lib.concatMapStringsSep "\n" (
        host: "host hydra_route hydra_route_reader ${host}/32 trust"
      ) readers}
    '';
    bootstrap = ''
      CREATE ROLE hydra_route_owner LOGIN;
      CREATE ROLE hydra_route_reader LOGIN;
      CREATE DATABASE hydra_route OWNER hydra_route_owner;
      \connect hydra_route
      GRANT EXECUTE ON FUNCTION pg_catalog.pg_control_system() TO hydra_route_owner, hydra_route_reader;
      ALTER DEFAULT PRIVILEGES FOR ROLE hydra_route_owner REVOKE EXECUTE ON FUNCTIONS FROM PUBLIC;
    '';
  };
  node = role: address: {
    imports = [ role ];
    assertions = [
      {
        assertion =
          primary != standby
          && readers != [ ]
          && lib.allUnique readers
          && lib.all (ip: builtins.match private ip != null) (
            [
              primary
              standby
            ]
            ++ clients
          )
          && lib.all (ip: ip != primary && ip != standby) clients;
        message = "Use separate private route hosts and private promoter and reader addresses.";
      }
    ];
    services.postgresql.settings = {
      listen_addresses = lib.mkForce address;
      fsync = true;
    };
    systemd.services.postgresql = {
      after = [ "network-online.target" ];
      wants = [ "network-online.target" ];
    };
  };
  service = user: ''
    host=${standby},${primary}
    target_session_attrs=read-write
    connect_timeout=2
    dbname=hydra_route
    user=${user}
  '';
in
{
  primary = node pair.primary primary;
  standby = node pair.standby standby;
  # Only distribute the owner alias to the trusted promoter.
  ownerService = ''
    [hydra_route_admin]
    ${service "hydra_route_owner"}
  '';
  readerService = ''
    [hydra_route]
    ${service "hydra_route_reader"}
  '';
  readerGrants = ''
    GRANT USAGE ON SCHEMA hydra_promotion_route TO hydra_route_reader;
    GRANT SELECT ON hydra_promotion_route.routes, hydra_promotion_route.operations TO hydra_route_reader;
  '';
}
