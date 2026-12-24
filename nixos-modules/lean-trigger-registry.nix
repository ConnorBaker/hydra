{
  config,
  lib,
  utils,
  ...
}:

let
  cfg = config.services.hydra-lean-trigger-registry;
  account = "hydra-lean-trigger-registry";
  isNonStoreAbs =
    p: lib.hasPrefix "/" p && !lib.hasPrefix "${builtins.storeDir}/" p;
  configArg = if cfg.configFileCredential != null then "%d/config.json" else cfg.configFile;
  bindAddress =
    if lib.hasInfix ":" cfg.host then
      "[${cfg.host}]:${toString cfg.port}"
    else
      "${cfg.host}:${toString cfg.port}";
in
{
  options.services.hydra-lean-trigger-registry = {
    enable = lib.mkEnableOption "the Lean Hydra trigger registry gRPC service (hydra-trigger-registry)";

    package = lib.mkOption {
      type = lib.types.package;
      description = ''
        The wrapped hydra-trigger-registry package (or its -sqlite / -postgres
        single-backend variant).
      '';
    };

    host = lib.mkOption {
      type = lib.types.nonEmptyStr;
      default = "127.0.0.1";
      description = "IPv4 or unbracketed IPv6 bind address for the trigger registry gRPC listener.";
    };

    port = lib.mkOption {
      type = lib.types.port;
      default = 50080;
      description = "TCP port for the trigger registry gRPC listener.";
    };

    openFirewall = lib.mkOption {
      type = lib.types.bool;
      default = false;
      description = "Open the trigger registry gRPC TCP port in the firewall.";
    };

    configFile = lib.mkOption {
      type = lib.types.nullOr (lib.types.addCheck lib.types.singleLineStr isNonStoreAbs);
      default = null;
      example = "/etc/hydra/trigger-registry.json";
      description = "Absolute non-store path to the trigger registry JSON configuration file.";
    };

    configFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-trigger-registry.json";
      description = ''
        Optional absolute non-store path loaded via systemd LoadCredential
        instead of direct read access. Mutually exclusive with configFile.
      '';
    };

    pgServiceFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-trigger-registry-pg_service.conf";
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
      description = "Start at multi-user.target. Disable to start explicitly after initializing the registry.";
    };
  };

  config = lib.mkIf cfg.enable {
    assertions = [
      {
        assertion = (cfg.configFile != null) != (cfg.configFileCredential != null);
        message = "services.hydra-lean-trigger-registry requires exactly one of configFile or configFileCredential.";
      }
      {
        assertion = cfg.configFileCredential == null || isNonStoreAbs cfg.configFileCredential;
        message = "services.hydra-lean-trigger-registry.configFileCredential must be an absolute path outside the Nix store.";
      }
      {
        assertion = cfg.pgServiceFileCredential == null || isNonStoreAbs cfg.pgServiceFileCredential;
        message = "services.hydra-lean-trigger-registry.pgServiceFileCredential must be an absolute path outside the Nix store.";
      }
      {
        assertion = !(lib.hasPrefix "[" cfg.host || lib.hasSuffix "]" cfg.host);
        message = "services.hydra-lean-trigger-registry.host must not include brackets; IPv6 addresses are bracketed automatically.";
      }
    ];

    networking.firewall.allowedTCPPorts = lib.mkIf cfg.openFirewall [ cfg.port ];

    users = lib.mkIf (cfg.user == account) {
      groups.${account} = { };
      users.${account} = {
        group = account;
        isSystemUser = true;
      };
    };

    systemd.services.hydra-lean-trigger-registry = {
      description = "Lean Hydra trigger registry gRPC service";
      wantedBy = lib.optional cfg.startAtBoot "multi-user.target";
      wants = [ "network-online.target" ];
      after = [ "network-online.target" ];
      environment = lib.mkIf (cfg.pgServiceFileCredential != null) {
        PGSERVICEFILE = "/run/credentials/hydra-lean-trigger-registry.service/pg_service.conf";
      };
      serviceConfig = {
        Type = "exec";
        User = cfg.user;
        StateDirectory = account;
        StateDirectoryMode = "0700";
        ExecStart = utils.escapeSystemdExecArgs [
          (lib.getExe cfg.package)
          configArg
          bindAddress
        ];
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
