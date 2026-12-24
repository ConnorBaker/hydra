{
  config,
  lib,
  ...
}:

let
  cfg = config.services.hydra-lean-fleet;
  isNonStoreAbs =
    p: lib.hasPrefix "/" p && !lib.hasPrefix "${builtins.storeDir}/" p;
  commonRoleOptions =
    {
      withPostgres ? true,
    }:
    {
      enable = lib.mkEnableOption "this Lean Hydra fleet role on this host";

      configFile = lib.mkOption {
        type = lib.types.nullOr (lib.types.addCheck lib.types.singleLineStr isNonStoreAbs);
        default = null;
        description = "Absolute non-store path to the role's JSON configuration file.";
      };

      configFileCredential = lib.mkOption {
        type = lib.types.nullOr lib.types.singleLineStr;
        default = null;
        description = "Optional absolute non-store path loaded via systemd LoadCredential.";
      };
    }
    // lib.optionalAttrs withPostgres {
      pgServiceFileCredential = lib.mkOption {
        type = lib.types.nullOr lib.types.singleLineStr;
        default = null;
        description = ''
          Optional role-specific libpq service file credential overriding
          services.hydra-lean-fleet.pgServiceFileCredential.
        '';
      };
    };
  pgCredFor =
    roleCfg:
    if roleCfg.pgServiceFileCredential != null then
      roleCfg.pgServiceFileCredential
    else
      cfg.pgServiceFileCredential;
  forwardCommon =
    roleCfg:
    {
      enable = lib.mkDefault true;
      startAtBoot = lib.mkDefault cfg.startAtBoot;
    }
    // lib.optionalAttrs (roleCfg.configFile != null) {
      configFile = lib.mkDefault roleCfg.configFile;
    }
    // lib.optionalAttrs (roleCfg.configFileCredential != null) {
      configFileCredential = lib.mkDefault roleCfg.configFileCredential;
    };
  forwardPg =
    roleCfg:
    forwardCommon roleCfg
    // lib.optionalAttrs ((pgCredFor roleCfg) != null) {
      pgServiceFileCredential = lib.mkDefault (pgCredFor roleCfg);
    };
in
{
  imports = [
    ./lean-gateway.nix
    ./lean-evaluator.nix
    ./lean-worker.nix
    ./lean-scheduler.nix
    ./lean-evaluation-reconciler.nix
    ./lean-warm-scaler.nix
    ./lean-trigger-registry.nix
    ./lean-build-ingress.nix
  ];

  options.services.hydra-lean-fleet = {
    enable = lib.mkEnableOption "the Lean Hydra control-plane fleet umbrella module";

    startAtBoot = lib.mkOption {
      type = lib.types.bool;
      default = true;
      description = "Default startAtBoot setting forwarded to enabled fleet roles.";
    };

    pgServiceFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-pg_service.conf";
      description = ''
        Optional shared absolute non-store path to a libpq service file loaded
        via systemd LoadCredential as pg_service.conf for PostgreSQL-capable roles
        that do not specify their own pgServiceFileCredential.
      '';
    };

    gateway = lib.mkOption {
      type = lib.types.submodule {
        options = commonRoleOptions { } // {
          mode = lib.mkOption {
            type = lib.types.enum [
              "serve"
              "reconcile"
            ];
            default = "serve";
            description = "Gateway mode (\"serve\" or \"reconcile\").";
          };
          port = lib.mkOption {
            type = lib.types.port;
            default = 8089;
            description = "IPv4 loopback port used when mode is \"serve\".";
          };
        };
      };
      default = { };
      description = "Configuration forwarded to services.hydra-lean-gateway.";
    };

    evaluator = lib.mkOption {
      type = lib.types.submodule {
        options = commonRoleOptions { } // {
          mode = lib.mkOption {
            type = lib.types.enum [
              "sqlite"
              "postgres"
            ];
            default = "postgres";
            description = "Evaluator journal backend mode.";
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
            description = "Optional value for IETS_CACHE.";
          };
        };
      };
      default = { };
      description = "Configuration forwarded to services.hydra-lean-evaluator.";
    };

    worker = lib.mkOption {
      type = lib.types.submodule {
        options = commonRoleOptions { } // {
          instanceId = lib.mkOption {
            type = lib.types.nullOr lib.types.nonEmptyStr;
            default = null;
            description = "Optional explicit HYDRA_WORKER_INSTANCE override.";
          };
        };
      };
      default = { };
      description = "Configuration forwarded to services.hydra-lean-worker.";
    };

    scheduler = lib.mkOption {
      type = lib.types.submodule {
        options = commonRoleOptions { } // {
          mode = lib.mkOption {
            type = lib.types.enum [
              "group"
              "shared-group"
              "warm"
              "host-group"
            ];
            default = "group";
            description = "Scheduler command mode.";
          };
          hostGroupInterval = lib.mkOption {
            type = lib.types.nonEmptyStr;
            default = "30s";
            description = "Timer interval used when mode is \"host-group\".";
          };
        };
      };
      default = { };
      description = "Configuration forwarded to services.hydra-lean-scheduler.";
    };

    evaluationReconciler = lib.mkOption {
      type = lib.types.submodule {
        options = commonRoleOptions { };
      };
      default = { };
      description = "Configuration forwarded to services.hydra-lean-evaluation-reconciler.";
    };

    warmScaler = lib.mkOption {
      type = lib.types.submodule {
        options = commonRoleOptions { };
      };
      default = { };
      description = "Configuration forwarded to services.hydra-lean-warm-scaler.";
    };

    triggerRegistry = lib.mkOption {
      type = lib.types.submodule {
        options = commonRoleOptions { } // {
          host = lib.mkOption {
            type = lib.types.nonEmptyStr;
            default = "127.0.0.1";
            description = "IPv4 or unbracketed IPv6 bind address.";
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
        };
      };
      default = { };
      description = "Configuration forwarded to services.hydra-lean-trigger-registry.";
    };

    buildIngress = lib.mkOption {
      type = lib.types.submodule {
        options = commonRoleOptions { withPostgres = false; } // {
          port = lib.mkOption {
            type = lib.types.port;
            default = 50115;
            description = "IPv4 loopback TCP port for hydra-build-ingress.";
          };
        };
      };
      default = { };
      description = "Configuration forwarded to services.hydra-lean-build-ingress.";
    };
  };

  config = lib.mkIf cfg.enable {
    services.hydra-lean-gateway = lib.mkIf cfg.gateway.enable (
      forwardPg cfg.gateway
      // {
        mode = lib.mkDefault cfg.gateway.mode;
        port = lib.mkDefault cfg.gateway.port;
      }
    );

    services.hydra-lean-evaluator = lib.mkIf cfg.evaluator.enable (
      forwardPg cfg.evaluator
      // {
        mode = lib.mkDefault cfg.evaluator.mode;
        host = lib.mkDefault cfg.evaluator.host;
        port = lib.mkDefault cfg.evaluator.port;
        openFirewall = lib.mkDefault cfg.evaluator.openFirewall;
        ietsCache = lib.mkIf (cfg.evaluator.ietsCache != null) (lib.mkDefault cfg.evaluator.ietsCache);
      }
    );

    services.hydra-lean-worker = lib.mkIf cfg.worker.enable (
      forwardPg cfg.worker
      // {
        instanceId = lib.mkIf (cfg.worker.instanceId != null) (lib.mkDefault cfg.worker.instanceId);
      }
    );

    services.hydra-lean-scheduler = lib.mkIf cfg.scheduler.enable (
      forwardPg cfg.scheduler
      // {
        mode = lib.mkDefault cfg.scheduler.mode;
        hostGroupInterval = lib.mkDefault cfg.scheduler.hostGroupInterval;
      }
    );

    services.hydra-lean-evaluation-reconciler = lib.mkIf cfg.evaluationReconciler.enable (
      forwardPg cfg.evaluationReconciler
    );

    services.hydra-lean-warm-scaler = lib.mkIf cfg.warmScaler.enable (
      forwardPg cfg.warmScaler
    );

    services.hydra-lean-trigger-registry = lib.mkIf cfg.triggerRegistry.enable (
      forwardPg cfg.triggerRegistry
      // {
        host = lib.mkDefault cfg.triggerRegistry.host;
        port = lib.mkDefault cfg.triggerRegistry.port;
        openFirewall = lib.mkDefault cfg.triggerRegistry.openFirewall;
      }
    );

    services.hydra-lean-build-ingress = lib.mkIf cfg.buildIngress.enable (
      forwardCommon cfg.buildIngress
      // {
        port = lib.mkDefault cfg.buildIngress.port;
      }
    );
  };
}
