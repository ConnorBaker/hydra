# Import the appropriate role on each private NixOS EC2 host.
{
  hydra,
  writer ? null,
  route ? null,
  executor,
  builder ? executor,
  retainDerivation ? true,
}:
let
  role =
    kind:
    {
      pkgs,
      lib,
      utils,
      ...
    }:
    let
      system = pkgs.stdenv.hostPlatform.system;
      packages = hydra.packages.${system};
      bundle = import ./package.nix {
        inherit
          pkgs
          writer
          route
          executor
          builder
          retainDerivation
          ;
      };
      inherit (bundle.profile.gateway) remote;
      endpoint = role: "${role.host}:${toString role.port}";
      gatewayPort = 8089;
      web = lib.getExe packages.hydra-web;
      worker = lib.getExe packages.hydra-realization-worker;
      evaluator = lib.getExe packages.hydra-evaluator-worker;
      evaluates = kind == "execution" || kind == "evaluator";
      builds = kind == "execution" || kind == "builder";
      state = "/var/lib/hydra-cloud";
      unit = args: {
        wantedBy = [ "multi-user.target" ];
        after = [
          "network-online.target"
          "nix-daemon.socket"
        ];
        wants = [ "network-online.target" ];
        serviceConfig = {
          ExecStart = utils.escapeSystemdExecArgs args;
          Restart = "on-failure";
          RestartSec = "5s";
          StateDirectory = "hydra-cloud";
          StateDirectoryMode = "0700";
          WorkingDirectory = state;
          UMask = "0077";
        }
        // lib.optionalAttrs (kind == "frontend") {
          User = "hydra-cloud";
          Group = "hydra-cloud";
        };
      };
    in
    {
      users = lib.mkIf (kind == "frontend") {
        users.hydra-cloud = {
          isSystemUser = true;
          group = "hydra-cloud";
          home = state;
        };
        groups.hydra-cloud = { };
      };
      environment.systemPackages = [
        pkgs.postgresql_17
        pkgs.sqlite
        hydra.inputs.iets.packages.${system}.default
      ]
      ++ lib.optional builds packages.hydra-realization-worker;
      environment.etc."hydra-cloud/pg_service.conf".source = "${bundle}/pg_service.conf";

      systemd.services =
        lib.optionalAttrs evaluates {
          hydra-cloud-evaluator = unit [
            evaluator
            "${bundle}/evaluator.json"
            (endpoint remote.evaluator)
          ];
        }
        // lib.optionalAttrs builds {
          hydra-cloud-worker =
            (unit [
              worker
              "${bundle}/worker.json"
              (endpoint remote.realizationWorker)
            ])
            // {
              unitConfig.ConditionPathIsDirectory = bundle.profile.worker.managedNix.directory;
            };
        }
        // lib.optionalAttrs (kind == "frontend") {
          hydra-cloud-web =
            (unit [
              web
              "${bundle}/gateway.json"
              "3000"
              (toString gatewayPort)
            ])
            // {
              environment.HYDRA_WEB_STATE_DIR = "${state}/web";
            };
          hydra-cloud-controller = unit [
            web
            "--reconcile"
            "${bundle}/gateway.json"
          ];
        };

      systemd.tmpfiles.rules =
        lib.optionals (evaluates || builds) [
          "d ${state} 0700 root root -"
        ]
        ++ lib.optional evaluates "d ${state}/evaluation-roots 0700 root root -";

      services.nginx = lib.mkIf (kind == "frontend") {
        enable = true;
        virtualHosts.hydra = {
          default = true;
          listen = [
            {
              addr = "0.0.0.0";
              port = 8080;
            }
          ];
          locations = import ./ingress.nix gatewayPort;
        };
      };
    };
in
{
  frontend = role "frontend";
  execution =
    assert executor == builder;
    role "execution";
  evaluator = role "evaluator";
  builder = role "builder";
}
