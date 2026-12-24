{
  config,
  lib,
  pkgs,
  utils,
  ...
}:

let
  cfg = config.services.hydra-lean-worker;
  account = "hydra-lean-worker";
  isNonStoreAbs =
    p: lib.hasPrefix "/" p && !lib.hasPrefix "${builtins.storeDir}/" p;
  configArg = if cfg.configFileCredential != null then "%d/config.json" else cfg.configFile;
  startScript = pkgs.writeShellScript "hydra-lean-worker-start" ''
    export HYDRA_WORKER_INSTANCE="''${HYDRA_WORKER_INSTANCE:-$INVOCATION_ID}"
    exec ${lib.getExe cfg.package} "$1"
  '';
in
{
  options.services.hydra-lean-worker = {
    enable = lib.mkEnableOption "the Lean managed warm worker (hydra-managed-warm-worker-postgres)";

    package = lib.mkOption {
      type = lib.types.package;
      description = ''
        The wrapped hydra-managed-warm-worker-postgres package (or its
        hydra-managed-warm-worker-postgres-local variant).
      '';
    };

    instanceId = lib.mkOption {
      type = lib.types.nullOr lib.types.nonEmptyStr;
      default = null;
      description = ''
        Optional explicit HYDRA_WORKER_INSTANCE value. When null, the unit
        exports systemd's per-invocation INVOCATION_ID.
      '';
    };

    configFile = lib.mkOption {
      type = lib.types.nullOr (lib.types.addCheck lib.types.singleLineStr isNonStoreAbs);
      default = null;
      example = "/etc/hydra/worker.json";
      description = "Absolute non-store path to the managed warm worker JSON configuration file.";
    };

    configFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-worker.json";
      description = ''
        Optional absolute non-store path loaded via systemd LoadCredential
        instead of direct read access. Mutually exclusive with configFile.
      '';
    };

    pgServiceFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-worker-pg_service.conf";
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
      description = ''
        Start at multi-user.target. Disable when an external host actuator
        controls unit lifecycle or before initializing the execution directory.
      '';
    };
  };

  config = lib.mkIf cfg.enable {
    assertions = [
      {
        assertion = (cfg.configFile != null) != (cfg.configFileCredential != null);
        message = "services.hydra-lean-worker requires exactly one of configFile or configFileCredential.";
      }
      {
        assertion = cfg.configFileCredential == null || isNonStoreAbs cfg.configFileCredential;
        message = "services.hydra-lean-worker.configFileCredential must be an absolute path outside the Nix store.";
      }
      {
        assertion = cfg.pgServiceFileCredential == null || isNonStoreAbs cfg.pgServiceFileCredential;
        message = "services.hydra-lean-worker.pgServiceFileCredential must be an absolute path outside the Nix store.";
      }
    ];

    users = lib.mkIf (cfg.user == account) {
      groups.${account} = { };
      users.${account} = {
        group = account;
        isSystemUser = true;
      };
    };

    systemd.services.hydra-lean-worker = {
      description = "Lean Hydra managed warm PostgreSQL worker";
      wantedBy = lib.optional cfg.startAtBoot "multi-user.target";
      wants = [ "network-online.target" ];
      after = [
        "network-online.target"
        "nix-daemon.socket"
      ];
      environment = {
        TMPDIR = lib.mkDefault "/var/lib/${account}";
      }
      // lib.optionalAttrs (cfg.instanceId != null) {
        HYDRA_WORKER_INSTANCE = cfg.instanceId;
      }
      // lib.optionalAttrs (cfg.pgServiceFileCredential != null) {
        PGSERVICEFILE = "/run/credentials/hydra-lean-worker.service/pg_service.conf";
      };
      serviceConfig = {
        Type = "exec";
        User = cfg.user;
        StateDirectory = account;
        StateDirectoryMode = "0700";
        ExecStart = utils.escapeSystemdExecArgs [
          startScript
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
