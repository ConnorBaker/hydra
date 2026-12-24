{
  config,
  lib,
  pkgs,
  utils,
  ...
}:

let
  cfg = config.services.hydra-lean-gateway;
  account = "hydra-lean-gateway";
  isNonStoreAbs =
    p: lib.hasPrefix "/" p && !lib.hasPrefix "${builtins.storeDir}/" p;
  configArg = if cfg.configFileCredential != null then "%d/config.json" else cfg.configFile;
in
{
  options.services.hydra-lean-gateway = {
    enable = lib.mkEnableOption "the Lean Hydra web gateway (hydra-web-gateway)";

    package = lib.mkOption {
      type = lib.types.package;
      description = "The standalone hydra-web-gateway package.";
    };

    mode = lib.mkOption {
      type = lib.types.enum [
        "serve"
        "reconcile"
      ];
      default = "serve";
      description = ''
        Gateway mode. "serve" listens on the IPv4 loopback port; "reconcile"
        runs headless reconciliation (--reconcile) with no listener.
      '';
    };

    port = lib.mkOption {
      type = lib.types.port;
      default = 8089;
      description = "IPv4 loopback port used when mode is \"serve\".";
    };

    configFile = lib.mkOption {
      type = lib.types.nullOr (lib.types.addCheck lib.types.singleLineStr isNonStoreAbs);
      default = null;
      example = "/etc/hydra/gateway.json";
      description = "Absolute non-store path to the gateway JSON configuration file.";
    };

    configFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-gateway.json";
      description = ''
        Optional absolute non-store path loaded via systemd LoadCredential
        instead of direct read access. Mutually exclusive with configFile.
      '';
    };

    pgServiceFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-gateway-pg_service.conf";
      description = ''
        Optional absolute non-store path to a libpq service file loaded via
        systemd LoadCredential as pg_service.conf.
      '';
    };

    user = lib.mkOption {
      type = lib.types.nonEmptyStr;
      default = account;
      description = "Service account. The module creates the default account. Provision any other account separately.";
    };

    startAtBoot = lib.mkOption {
      type = lib.types.bool;
      default = true;
      description = "Start at multi-user.target. Disable to start explicitly after provisioning configuration.";
    };
  };

  config = lib.mkIf cfg.enable {
    assertions = [
      {
        assertion = (cfg.configFile != null) != (cfg.configFileCredential != null);
        message = "services.hydra-lean-gateway requires exactly one of configFile or configFileCredential.";
      }
      {
        assertion = cfg.configFileCredential == null || isNonStoreAbs cfg.configFileCredential;
        message = "services.hydra-lean-gateway.configFileCredential must be an absolute path outside the Nix store.";
      }
      {
        assertion = cfg.pgServiceFileCredential == null || isNonStoreAbs cfg.pgServiceFileCredential;
        message = "services.hydra-lean-gateway.pgServiceFileCredential must be an absolute path outside the Nix store.";
      }
    ];

    users = lib.mkIf (cfg.user == account) {
      groups.${account} = { };
      users.${account} = {
        group = account;
        isSystemUser = true;
      };
    };

    systemd.services.hydra-lean-gateway = {
      description = "Lean Hydra web gateway (${cfg.mode})";
      wantedBy = lib.optional cfg.startAtBoot "multi-user.target";
      wants = [ "network-online.target" ];
      after = [ "network-online.target" ];
      # The standalone gateway decodes compressed gRPC replies.
      path = [ pkgs.gzip ];
      environment = lib.mkIf (cfg.pgServiceFileCredential != null) {
        PGSERVICEFILE = "/run/credentials/hydra-lean-gateway.service/pg_service.conf";
      };
      serviceConfig = {
        Type = "exec";
        User = cfg.user;
        ExecStart = utils.escapeSystemdExecArgs (
          if cfg.mode == "reconcile" then
            [
              (lib.getExe cfg.package)
              "--reconcile"
              configArg
            ]
          else
            [
              (lib.getExe cfg.package)
              configArg
              (toString cfg.port)
            ]
        );
        Restart = lib.mkDefault "on-failure";
        RestartSec = lib.mkDefault "5s";
        LoadCredential =
          lib.optional (cfg.configFileCredential != null) "config.json:${cfg.configFileCredential}"
          ++ lib.optional (cfg.pgServiceFileCredential != null) "pg_service.conf:${cfg.pgServiceFileCredential}";
        NoNewPrivileges = lib.mkDefault true;
        PrivateTmp = lib.mkDefault true;
        ProtectSystem = lib.mkDefault "strict";
        ProtectHome = lib.mkDefault true;
        ProtectKernelTunables = lib.mkDefault true;
        ProtectKernelModules = lib.mkDefault true;
        ProtectControlGroups = lib.mkDefault true;
        RestrictSUIDSGID = lib.mkDefault true;
        LockPersonality = lib.mkDefault true;
        UMask = lib.mkDefault "0077";
      };
    };
  };
}
