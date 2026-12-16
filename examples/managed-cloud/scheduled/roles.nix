{ hydra, settings }:
let
  role =
    actor:
    {
      pkgs,
      lib,
      utils,
      ...
    }:
    let
      packages = hydra.packages.${pkgs.stdenv.hostPlatform.system};
      config = import ./. (settings // { psql = "${pkgs.postgresql_17}/bin/psql"; });
      user = "hydra-scheduled-${actor}";
      path = "/etc/hydra-scheduled/${actor}.json";
      visit = actor == "reconciler";
      frontend = actor == "gateway";
      state = "/var/lib/${user}";
      visits =
        f:
        if config.triggers == null then
          { ${user} = f null; }
        else
          lib.listToAttrs (map (t: lib.nameValuePair "${user}-${t}" (f t)) config.triggers);
      unit = args: {
        after = [ "network-online.target" ];
        wants = [ "network-online.target" ];
        wantedBy = lib.optional (!visit) "multi-user.target";
        environment = lib.optionalAttrs frontend { HYDRA_WEB_STATE_DIR = "${state}/web"; };
        serviceConfig = {
          ExecStart = utils.escapeSystemdExecArgs args;
          User = user;
          Group = user;
          UMask = "0077";
          StateDirectory = user;
          StateDirectoryMode = "0700";
          WorkingDirectory = state;
        }
        // (
          if visit then
            {
              Type = "oneshot";
              TimeoutStartSec = "2min";
            }
          else
            {
              Restart = "on-failure";
              RestartSec = "5s";
            }
        );
      };
    in
    {
      users.users.${user} = {
        isSystemUser = true;
        group = user;
        home = state;
      };
      users.groups.${user} = { };
      environment.etc."hydra-scheduled/${actor}.conf".text = config.services.${actor};
      environment.etc."hydra-scheduled/${actor}.json".text = builtins.toJSON config.${actor};
      systemd.services =
        if visit then
          visits (
            token:
            unit (
              [ (lib.getExe packages.hydra-evaluation-reconciler-postgres) ]
              ++ (
                if token == null then
                  [
                    "--visit-roster"
                    path
                  ]
                else
                  [
                    path
                    token
                  ]
              )
            )
          )
        else
          {
            ${user} = unit (
              if frontend then
                [
                  (lib.getExe packages.hydra-web)
                  path
                  "3000"
                  "8089"
                ]
              else
                [
                  (lib.getExe packages.hydra-scheduler-postgres)
                  "schedule-managed-warm"
                  path
                ]
            );
          };
      systemd.timers = lib.optionalAttrs visit (
        visits (_: {
          wantedBy = [ "timers.target" ];
          timerConfig = {
            OnBootSec = "5s";
            OnUnitInactiveSec = "2s";
            AccuracySec = "1s";
          };
        })
      );
      services.nginx = lib.mkIf frontend {
        enable = true;
        virtualHosts.hydra = {
          default = true;
          listen = [
            {
              addr = "0.0.0.0";
              port = 8080;
            }
          ];
          locations = import ../ingress.nix 8089;
        };
      };
    };
in
{
  gateway = role "gateway";
  reconciler = role "reconciler";
  scheduler = role "scheduler";
}
