{
  config,
  lib,
  utils,
  ...
}:

let
  cfg = config.services.hydra-lean-evaluator;
  account = "hydra-lean-evaluator";
  isNonStoreAbs =
    p: lib.hasPrefix "/" p && !lib.hasPrefix "${builtins.storeDir}/" p;
  configArg = if cfg.configFileCredential != null then "%d/config.json" else cfg.configFile;
  bindAddress = "${cfg.host}:${toString cfg.port}";
in
{
  options.services.hydra-lean-evaluator = {
    enable = lib.mkEnableOption "the Lean Hydra gRPC evaluator (hydra-evaluator-worker)";

    package = lib.mkOption {
      type = lib.types.package;
      description = "The wrapped hydra-evaluator-worker package.";
    };

    mode = lib.mkOption {
      type = lib.types.enum [
        "sqlite"
        "postgres"
      ];
      default = "sqlite";
      description = ''
        Journal backend mode. "sqlite" serves a local SQLite journal;
        "postgres" serves a protected PostgreSQL journal (--serve-postgres).
      '';
    };

    host = lib.mkOption {
      type = lib.types.nonEmptyStr;
      default = "127.0.0.1";
      description = "IPv4 bind address for the evaluator gRPC listener.";
    };

    port = lib.mkOption {
      type = lib.types.port;
      default = 50060;
      description = "TCP port for the evaluator gRPC listener.";
    };

    openFirewall = lib.mkOption {
      type = lib.types.bool;
      default = false;
      description = "Open the evaluator gRPC TCP port in the firewall.";
    };

    ietsCache = lib.mkOption {
      type = lib.types.nullOr lib.types.bool;
      default = null;
      description = "Optional value for IETS_CACHE environment variable.";
    };

    configFile = lib.mkOption {
      type = lib.types.nullOr (lib.types.addCheck lib.types.singleLineStr isNonStoreAbs);
      default = null;
      example = "/etc/hydra/evaluator.json";
      description = "Absolute non-store path to the evaluator JSON configuration file.";
    };

    configFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-evaluator.json";
      description = ''
        Optional absolute non-store path loaded via systemd LoadCredential
        instead of direct read access. Mutually exclusive with configFile.
      '';
    };

    pgServiceFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-evaluator-pg_service.conf";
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
        message = "services.hydra-lean-evaluator requires exactly one of configFile or configFileCredential.";
      }
      {
        assertion = cfg.configFileCredential == null || isNonStoreAbs cfg.configFileCredential;
        message = "services.hydra-lean-evaluator.configFileCredential must be an absolute path outside the Nix store.";
      }
      {
        assertion = cfg.pgServiceFileCredential == null || isNonStoreAbs cfg.pgServiceFileCredential;
        message = "services.hydra-lean-evaluator.pgServiceFileCredential must be an absolute path outside the Nix store.";
      }
      {
        assertion = !(lib.hasPrefix "[" cfg.host || lib.hasInfix ":" cfg.host);
        message = "services.hydra-lean-evaluator.host must be an IPv4 address.";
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

    systemd.services.hydra-lean-evaluator = {
      description = "Lean Hydra gRPC evaluator (${cfg.mode})";
      wantedBy = lib.optional cfg.startAtBoot "multi-user.target";
      wants = [ "network-online.target" ];
      after = [
        "network-online.target"
        "nix-daemon.socket"
      ];
      environment = {
        HOME = lib.mkDefault "/tmp";
        TMPDIR = lib.mkDefault "/tmp";
      }
      // lib.optionalAttrs (cfg.ietsCache != null) {
        IETS_CACHE = if cfg.ietsCache then "true" else "false";
      }
      // lib.optionalAttrs (cfg.pgServiceFileCredential != null) {
        PGSERVICEFILE = "/run/credentials/hydra-lean-evaluator.service/pg_service.conf";
      };
      serviceConfig = {
        Type = "exec";
        User = cfg.user;
        StateDirectory = account;
        StateDirectoryMode = "0700";
        ExecStart = utils.escapeSystemdExecArgs (
          if cfg.mode == "postgres" then
            [
              (lib.getExe cfg.package)
              "--serve-postgres"
              configArg
              bindAddress
            ]
          else
            [
              (lib.getExe cfg.package)
              configArg
              bindAddress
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
