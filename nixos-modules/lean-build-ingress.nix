{
  config,
  lib,
  utils,
  ...
}:

let
  cfg = config.services.hydra-lean-build-ingress;
  account = "hydra-lean-build-ingress";
  isNonStoreAbs =
    p: lib.hasPrefix "/" p && !lib.hasPrefix "${builtins.storeDir}/" p;
  configArg = if cfg.configFileCredential != null then "%d/config.json" else cfg.configFile;
in
{
  options.services.hydra-lean-build-ingress = {
    enable = lib.mkEnableOption "the Lean Hydra build ingress gRPC service (hydra-build-ingress)";

    package = lib.mkOption {
      type = lib.types.package;
      description = "The wrapped hydra-build-ingress package.";
    };

    port = lib.mkOption {
      type = lib.types.port;
      default = 50115;
      description = "IPv4 loopback TCP port (hydra-build-ingress binds strictly to 127.0.0.1).";
    };

    configFile = lib.mkOption {
      type = lib.types.nullOr (lib.types.addCheck lib.types.singleLineStr isNonStoreAbs);
      default = null;
      example = "/etc/hydra/build-ingress.json";
      description = "Absolute non-store path to the build ingress JSON configuration file.";
    };

    configFileCredential = lib.mkOption {
      type = lib.types.nullOr lib.types.singleLineStr;
      default = null;
      example = "/run/secrets/hydra-build-ingress.json";
      description = ''
        Optional absolute non-store path loaded via systemd LoadCredential
        instead of direct read access. Mutually exclusive with configFile.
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
        message = "services.hydra-lean-build-ingress requires exactly one of configFile or configFileCredential.";
      }
      {
        assertion = cfg.configFileCredential == null || isNonStoreAbs cfg.configFileCredential;
        message = "services.hydra-lean-build-ingress.configFileCredential must be an absolute path outside the Nix store.";
      }
    ];

    users = lib.mkIf (cfg.user == account) {
      groups.${account} = { };
      users.${account} = {
        group = account;
        isSystemUser = true;
      };
    };

    systemd.services.hydra-lean-build-ingress = {
      description = "Lean Hydra build ingress gRPC service";
      wantedBy = lib.optional cfg.startAtBoot "multi-user.target";
      wants = [ "network-online.target" ];
      after = [ "network-online.target" ];
      serviceConfig = {
        Type = "exec";
        User = cfg.user;
        StateDirectory = account;
        StateDirectoryMode = "0700";
        ExecStart = utils.escapeSystemdExecArgs [
          (lib.getExe cfg.package)
          configArg
          "127.0.0.1:${toString cfg.port}"
        ];
        Restart = lib.mkDefault "on-failure";
        RestartSec = lib.mkDefault "5s";
        LoadCredential = lib.optional (cfg.configFileCredential != null) "config.json:${cfg.configFileCredential}";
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
