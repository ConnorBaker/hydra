{
  config,
  lib,
  utils,
  ...
}:

let
  cfg = config.services.hydra-lean-evaluation-reconciler;
  account = "hydra-lean-eval-reconciler";
  isNonStoreAbs =
    p: lib.hasPrefix "/" p && !lib.hasPrefix "${builtins.storeDir}/" p;
  configArg = if cfg.configFileCredential != null then "%d/config.json" else cfg.configFile;
in
{
  options.services.hydra-lean-evaluation-reconciler = {
    enable = lib.mkEnableOption "the Lean Hydra PostgreSQL evaluation reconciler";

    package = lib.mkOption {
      type = lib.types.package;
      description = "The wrapped hydra-evaluation-reconciler-postgres package.";
    };

    configFile = lib.mkOption {
      type = lib.types.nullOr (lib.types.addCheck lib.types.singleLineStr isNonStoreAbs);
      default = null;
      example = "/etc/hydra/evaluation-reconciler.json";
      description = "Absolute non-store path to the evaluation reconciler JSON configuration file.";
    };

    configFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-evaluation-reconciler.json";
      description = ''
        Optional absolute non-store path loaded via systemd LoadCredential
        instead of direct read access. Mutually exclusive with configFile.
      '';
    };

    pgServiceFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-evaluation-reconciler-pg_service.conf";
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
        message = "services.hydra-lean-evaluation-reconciler requires exactly one of configFile or configFileCredential.";
      }
      {
        assertion = cfg.configFileCredential == null || isNonStoreAbs cfg.configFileCredential;
        message = "services.hydra-lean-evaluation-reconciler.configFileCredential must be an absolute path outside the Nix store.";
      }
      {
        assertion = cfg.pgServiceFileCredential == null || isNonStoreAbs cfg.pgServiceFileCredential;
        message = "services.hydra-lean-evaluation-reconciler.pgServiceFileCredential must be an absolute path outside the Nix store.";
      }
    ];

    users = lib.mkIf (cfg.user == account) {
      groups.${account} = { };
      users.${account} = {
        group = account;
        isSystemUser = true;
      };
    };

    systemd.services.hydra-lean-evaluation-reconciler = {
      description = "Lean Hydra PostgreSQL evaluation reconciler";
      wantedBy = lib.optional cfg.startAtBoot "multi-user.target";
      wants = [ "network-online.target" ];
      after = [ "network-online.target" ];
      environment = {
        HOME = lib.mkDefault "/tmp";
        TMPDIR = lib.mkDefault "/tmp";
      }
      // lib.optionalAttrs (cfg.pgServiceFileCredential != null) {
        PGSERVICEFILE = "/run/credentials/hydra-lean-evaluation-reconciler.service/pg_service.conf";
      };
      serviceConfig = {
        Type = "exec";
        User = cfg.user;
        ExecStart = utils.escapeSystemdExecArgs [
          (lib.getExe cfg.package)
          "--poll-roster"
          configArg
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
