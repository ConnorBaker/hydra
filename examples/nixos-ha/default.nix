{
  hydra,
  primary,
  standby,
  first,
  second,
  virtualIP,
  interface,
  authority,
  routerId ? 63,
  localWriterProxy ? false,
}:
let
  inherit (hydra.inputs.nixpkgs) lib;
  addresses = [
    primary
    standby
    first
    second
    virtualIP
  ];
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
  private = "(10[.]${octet}|172[.](1[6-9]|2[0-9]|3[01])|192[.]168)[.]${octet}[.]${octet}";
  pair = import ./postgres-pair.nix {
    inherit
      lib
      primary
      standby
      interface
      ;
    name = "registry";
    applicationHBA = ''
      host hydra_registry hydra_registry ${first}/32 trust
      host hydra_registry hydra_registry ${second}/32 trust
    '';
    bootstrap = ''
      CREATE ROLE hydra_registry LOGIN;
      CREATE DATABASE hydra_registry OWNER hydra_registry;
    '';
  };

  edge =
    local: peer: priority:
    { config, pkgs, ... }:
    let
      serviceFile = pkgs.writeText "hydra-registry.conf" ''
        [registry]
        host=${if localWriterProxy then "127.0.0.1" else "${primary},${standby}"}
        connect_timeout=2
        target_session_attrs=read-write
        dbname=hydra_registry
        user=hydra_registry
      '';
      registry = hydra.packages.${pkgs.stdenv.hostPlatform.system}.hydra-trigger-registry-postgres;
      listener = pkgs.writeText "hydra-registry.json" (
        builtins.toJSON {
          inherit authority;
          backend = "postgres";
          executable = config.services.hydra-ha.psql;
          postgres = {
            inherit serviceFile;
            service = "registry";
          };
        }
      );
    in
    {
      options.services.hydra-ha.psql = lib.mkOption {
        type = lib.types.nullOr lib.types.path;
        default = null;
        description = "Optional PostgreSQL client override for fault injection.";
      };
      config = {
        assertions = [
          {
            assertion =
              lib.all (address: builtins.match private address != null) addresses && lib.allUnique addresses;
            message = "Hydra HA requires five distinct private IPv4 addresses.";
          }
        ];
        networking.firewall.interfaces.${interface}.allowedTCPPorts = [ 50081 ];
        systemd.services.hydra-registry = {
          wantedBy = [ "multi-user.target" ];
          after = [ "network-online.target" ];
          wants = [ "network-online.target" ];
          unitConfig.StartLimitIntervalSec = 0;
          serviceConfig = {
            DynamicUser = true;
            RuntimeDirectory = "hydra-registry";
            ExecStart = "${lib.getExe registry} ${listener} 127.0.0.1:50080";
            Restart = "on-failure";
            RestartSec = "3s";
          };
        };
        services.haproxy = {
          enable = true;
          config = ''
            defaults
              mode http
              timeout connect 2s
              timeout client 60s
              timeout server 60s
              retries 0
            frontend registry_rpc
              bind :50081 proto h2
              default_backend registry
            backend registry
              server local 127.0.0.1:50080 proto h2 check inter 200ms on-marked-down shutdown-sessions
          '';
        };
        users.groups.hydra-vrrp = { };
        users.users.hydra-vrrp = {
          isSystemUser = true;
          group = "hydra-vrrp";
        };
        services.keepalived = {
          enable = true;
          openFirewall = true;
          enableScriptSecurity = true;
          vrrpScripts.registry = {
            user = "hydra-vrrp";
            script = toString (
              pkgs.writeShellScript "hydra-registry-active" ''
                ${pkgs.systemd}/bin/systemctl is-active --quiet hydra-registry.service &&
                  ${pkgs.systemd}/bin/systemctl is-active --quiet haproxy.service
              ''
            );
            rise = 2;
            fall = 2;
          };
          vrrpInstances.hydra = {
            inherit priority interface;
            virtualRouterId = routerId;
            unicastSrcIp = local;
            unicastPeers = [ peer ];
            virtualIps = [ { addr = "${virtualIP}/32"; } ];
            trackScripts = [ "registry" ];
          };
        };
      };
    };
in
{
  inherit (pair) primary standby;
  first = edge first second 150;
  second = edge second first 100;
}
