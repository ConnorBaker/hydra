{ hydra }:
{
  config,
  lib,
  pkgs,
  utils,
  ...
}:
let
  cfg = config.services.hydra-fleet;
  system = pkgs.stdenv.hostPlatform.system;
  packages = hydra.packages.${system};
  user = "hydra-fleet";
  state = "/var/lib/${user}";
  evaluatorPort = 18060;
  workerPort = 18070;
  authorityPort = 18075;
  address = port: "${cfg.bindAddress}:${toString port}";
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
  privateIPv4 = "(10[.]${octet}|172[.](1[6-9]|2[0-9]|3[01])|192[.]168)[.]${octet}[.]${octet}";
  supervisor = hydra.lib.mkLocalHydra {
    inherit system;
    scheduler = true;
  };
  unit = file: command: {
    wantedBy = [ "multi-user.target" ];
    wants = [ "network-online.target" ];
    after = [
      "network-online.target"
      "nix-daemon.socket"
      "systemd-tmpfiles-setup.service"
    ];
    unitConfig.ConditionPathExists = "${state}/data/${file}";
    environment.TMPDIR = "${state}/tmp";
    serviceConfig = {
      Type = "exec";
      User = user;
      Group = user;
      StateDirectory = user;
      StateDirectoryMode = "0700";
      WorkingDirectory = state;
      UMask = "0077";
      ExecStart = utils.escapeSystemdExecArgs command;
      Restart = "on-failure";
      RestartSec = "5s";
    };
  };
  controller = cfg.role == "controller";
  controllerUnit = unit "deployment.json" [
    (lib.getExe supervisor)
    "${state}/data/deployment.json"
  ];
  authorityUnit = unit "authority.json" [
    (lib.getExe packages.hydra-realization-worker)
    "--serve-named-authority"
    "${state}/data/authority.json"
    (address authorityPort)
  ];
in
{
  options.services.hydra-fleet = {
    enable = lib.mkEnableOption "the Hydra two-host Lean deployment example";
    role = lib.mkOption {
      type = lib.types.enum [
        "controller"
        "worker"
      ];
      description = "The example role this machine runs.";
    };
    bindAddress = lib.mkOption {
      type = lib.types.strMatching privateIPv4;
      description = "The private IPv4 address of this machine on the fleet network.";
    };
    firewallInterface = lib.mkOption {
      type = lib.types.nullOr (lib.types.strMatching "[a-zA-Z0-9_][a-zA-Z0-9_.-]{0,14}");
      default = null;
      description = "Trusted fleet interface on which NixOS opens this role's ports. Leave null to manage firewall rules separately.";
    };
  };

  config = lib.mkIf cfg.enable {
    users.users.${user} = {
      isSystemUser = true;
      group = user;
      home = state;
    };
    users.groups.${user} = { };
    environment.systemPackages = [ packages.hydra-init-two-hosts ];
    systemd.tmpfiles.rules = [
      "d ${state} 0700 ${user} ${user} -"
      "d ${state}/tmp 0700 ${user} ${user} -"
    ];

    networking.firewall.interfaces = lib.optionalAttrs (cfg.firewallInterface != null) {
      ${cfg.firewallInterface}.allowedTCPPorts =
        if controller then
          [ authorityPort ]
        else
          [
            evaluatorPort
            workerPort
          ];
    };

    systemd.services =
      if controller then
        {
          hydra-fleet-control = controllerUnit // {
            serviceConfig = controllerUnit.serviceConfig // {
              KillMode = "mixed";
              # The supervisor returns 128 + SIGTERM after stopping its children.
              SuccessExitStatus = [ 143 ];
            };
          };
          hydra-fleet-authority = authorityUnit // {
            after = authorityUnit.after ++ [ "hydra-fleet-control.service" ];
          };
        }
      else
        {
          hydra-fleet-evaluator = unit "evaluator.json" [
            (lib.getExe packages.hydra-evaluator-worker)
            "${state}/data/evaluator.json"
            (address evaluatorPort)
          ];
          hydra-fleet-worker = unit "worker.json" [
            (lib.getExe packages.hydra-realization-worker)
            "${state}/data/worker.json"
            (address workerPort)
          ];
        };
  };
}
