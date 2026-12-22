{
  config,
  lib,
  pkgs,
  utils,
  ...
}:

let
  cfg = config.services.hydra-reconciler;
  account = "hydra-reconciler";
in
{
  options.services.hydra-reconciler = {
    enable = lib.mkEnableOption "independent reconciliation of registered Hydra jobsets";

    package = lib.mkOption {
      type = lib.types.package;
      description = "The standalone hydra-web-gateway package.";
    };

    configFile = lib.mkOption {
      type = lib.types.nullOr (
        lib.types.addCheck lib.types.singleLineStr (
          p: lib.hasPrefix "/" p && !lib.hasPrefix "${builtins.storeDir}/" p
        )
      );
      default = null;
      example = "/etc/hydra/controller.json";
      description = ''
        Absolute non-store path to the gateway deployment file, readable by the
        service user. Set remote.headlessReconciliation and use the same
        registry, admission policy and worker configuration as the listeners.
      '';
    };

    configFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-controller.json";
      description = ''
        Optional path loaded via systemd LoadCredential instead of direct read
        access. When set, overrides configFile.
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
      description = "Start at multi-user.target. Disable to start explicitly after provisioning the deployment file.";
    };
  };

  config = lib.mkIf cfg.enable {
    assertions = [
      {
        assertion = (cfg.configFile != null) != (cfg.configFileCredential != null);
        message = "services.hydra-reconciler requires exactly one of configFile or configFileCredential.";
      }
      {
        assertion =
          cfg.configFileCredential == null
          || (
            lib.hasPrefix "/" cfg.configFileCredential
            && !lib.hasPrefix "${builtins.storeDir}/" cfg.configFileCredential
          );
        message = "services.hydra-reconciler.configFileCredential must be an absolute path outside the Nix store.";
      }
    ];

    users = lib.mkIf (cfg.user == account) {
      groups.${account} = { };
      users.${account} = {
        group = account;
        isSystemUser = true;
      };
    };

    systemd.services.hydra-reconciler = {
      description = "Reconcile registered Hydra jobsets";
      wantedBy = lib.optional cfg.startAtBoot "multi-user.target";
      wants = [ "network-online.target" ];
      after = [ "network-online.target" ];
      # The standalone gateway decodes compressed gRPC replies.
      path = [ pkgs.gzip ];
      serviceConfig = {
        Type = "exec";
        User = cfg.user;
        ExecStart = utils.escapeSystemdExecArgs [
          (lib.getExe cfg.package)
          "--reconcile"
          (if cfg.configFileCredential != null then "%d/config.json" else cfg.configFile)
        ];
        Restart = lib.mkDefault "on-failure";
        RestartSec = "5s";
      }
      // lib.optionalAttrs (cfg.configFileCredential != null) {
        LoadCredential = [ "config.json:${cfg.configFileCredential}" ];
      };
    };
  };
}
