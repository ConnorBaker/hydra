{
  config,
  lib,
  utils,
  ...
}:

let
  cfg = config.services.hydra-lean-scheduler;
  account = "hydra-lean-scheduler";
  isNonStoreAbs =
    p: lib.hasPrefix "/" p && !lib.hasPrefix "${builtins.storeDir}/" p;
  configArg = if cfg.configFileCredential != null then "%d/config.json" else cfg.configFile;
  subcommand =
    {
      "group" = "schedule-managed-warm-group";
      "shared-group" = "schedule-managed-warm-shared-group";
      "warm" = "schedule-managed-warm";
      "host-group" = "reconcile-managed-host-group";
    }
    .${cfg.mode};
  isOneshot = cfg.mode == "host-group";
in
{
  options.services.hydra-lean-scheduler = {
    enable = lib.mkEnableOption "the Lean Hydra PostgreSQL scheduler (hydra-scheduler-postgres)";

    package = lib.mkOption {
      type = lib.types.package;
      description = "The wrapped hydra-scheduler-postgres package.";
    };

    mode = lib.mkOption {
      type = lib.types.enum [
        "group"
        "shared-group"
        "warm"
        "host-group"
      ];
      default = "group";
      description = ''
        Scheduler command mode:
        - "group": schedule-managed-warm-group
        - "shared-group": schedule-managed-warm-shared-group
        - "warm": schedule-managed-warm
        - "host-group": reconcile-managed-host-group --once (runs as a periodic oneshot timer)
      '';
    };

    hostGroupInterval = lib.mkOption {
      type = lib.types.nonEmptyStr;
      default = "30s";
      description = "Timer interval (systemd time span) used when mode is \"host-group\".";
    };

    configFile = lib.mkOption {
      type = lib.types.nullOr (lib.types.addCheck lib.types.singleLineStr isNonStoreAbs);
      default = null;
      example = "/etc/hydra/scheduler.json";
      description = "Absolute non-store path to the scheduler JSON configuration file.";
    };

    configFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-scheduler.json";
      description = ''
        Optional absolute non-store path loaded via systemd LoadCredential
        instead of direct read access. Mutually exclusive with configFile.
      '';
    };

    pgServiceFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-scheduler-pg_service.conf";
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
      description = "Start at multi-user.target (or timers.target in \"host-group\" mode).";
    };
  };

  config = lib.mkIf cfg.enable {
    assertions = [
      {
        assertion = (cfg.configFile != null) != (cfg.configFileCredential != null);
        message = "services.hydra-lean-scheduler requires exactly one of configFile or configFileCredential.";
      }
      {
        assertion = cfg.configFileCredential == null || isNonStoreAbs cfg.configFileCredential;
        message = "services.hydra-lean-scheduler.configFileCredential must be an absolute path outside the Nix store.";
      }
      {
        assertion = cfg.pgServiceFileCredential == null || isNonStoreAbs cfg.pgServiceFileCredential;
        message = "services.hydra-lean-scheduler.pgServiceFileCredential must be an absolute path outside the Nix store.";
      }
    ];

    users = lib.mkIf (cfg.user == account) {
      groups.${account} = { };
      users.${account} = {
        group = account;
        isSystemUser = true;
      };
    };

    systemd.timers.hydra-lean-scheduler = lib.mkIf isOneshot {
      description = "Periodically reconcile managed host group";
      wantedBy = lib.optional cfg.startAtBoot "timers.target";
      timerConfig = {
        OnActiveSec = "1s";
        OnUnitInactiveSec = cfg.hostGroupInterval;
        AccuracySec = "1s";
      };
    };

    systemd.services.hydra-lean-scheduler = {
      description = "Lean Hydra PostgreSQL scheduler (${cfg.mode})";
      wantedBy = lib.optional (cfg.startAtBoot && !isOneshot) "multi-user.target";
      wants = [ "network-online.target" ];
      after = [ "network-online.target" ];
      environment = {
        HOME = lib.mkDefault "/tmp";
        TMPDIR = lib.mkDefault "/tmp";
      }
      // lib.optionalAttrs (cfg.pgServiceFileCredential != null) {
        PGSERVICEFILE = "/run/credentials/hydra-lean-scheduler.service/pg_service.conf";
      };
      serviceConfig = {
        Type = if isOneshot then "oneshot" else "exec";
        User = cfg.user;
        ExecStart = utils.escapeSystemdExecArgs (
          [
            (lib.getExe cfg.package)
            subcommand
            configArg
          ]
          ++ lib.optional isOneshot "--once"
        );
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
      }
      // lib.optionalAttrs (!isOneshot) {
        Restart = lib.mkDefault "on-failure";
        RestartSec = lib.mkDefault "5s";
      };
    };
  };
}
