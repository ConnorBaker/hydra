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
      type = lib.types.addCheck lib.types.singleLineStr (lib.hasPrefix "/");
      example = "/etc/hydra/controller.json";
      description = ''
        Absolute path to the gateway deployment file, readable by the service
        user. Set remote.headlessReconciliation and use the same registry,
        admission policy and worker configuration as the listeners.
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
          cfg.configFile
        ];
        Restart = lib.mkDefault "on-failure";
        RestartSec = "5s";
      };
    };
  };
}
