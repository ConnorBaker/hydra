{
  pkgs,
  packages,
  lib,
}:
let
  example = import ../../deploy/grouped/example.nix;
  plan =
    sharedEvaluation:
    example {
      inherit sharedEvaluation;
      elastic = sharedEvaluation;
      serviceFile = "/run/hydra/postgres/pg_service.conf";
    };
  plans = pkgs.writeText "grouped-plans.json" (
    builtins.toJSON [
      (plan false)
      (plan true)
      (fleet.bootstrapConfig { inherit (plan true) sources; })
    ]
  );
  fleet = (import lib.groupedPostgres).mkFleet ((plan true).settings // { inherit (pkgs) lib; });
  # Same seven databases in both modes. Only the test process knows the
  # private socket address and disposable passwords.
  profiles = pkgs.writeText "grouped-services.in" (
    pkgs.lib.concatMapStrings (
      role:
      (fleet.postgres null).roleServiceConf {
        inherit role;
        writer = "@socket@";
        password = "@${role}@";
        sslmode = "disable";
      }
    ) ([ "control" ] ++ fleet.evaluatorNames)
  );
in
pkgs.runCommand "hydra-grouped-installation"
  {
    nativeBuildInputs = [
      packages.hydra-fleet-initialize
      packages.hydra-managed-warm-setup-postgres
      packages.hydra-fleet-observe
      pkgs.postgresql
      pkgs.python3
    ];
  }
  ''
    python3 -I ${./GroupedInstallation.py} ${lib.fleetBootstrap} ${plans} ${profiles}
    touch "$out"
  ''
