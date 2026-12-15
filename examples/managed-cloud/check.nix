{
  pkgs,
  leanRuntime,
}:
let
  bundle = import ./package.nix {
    inherit pkgs;
    writer = "db.example.invalid";
    executor = "10.12.0.4";
  };
in
pkgs.runCommand "hydra-managed-cloud-check"
  {
    nativeBuildInputs = [
      pkgs.postgresql_17
      pkgs.python3
      pkgs.sqlite
    ];
  }
  ''
    python3 -I ${./check.py} \
      ${pkgs.lib.getExe leanRuntime.components.hydra-web-gateway} \
      ${pkgs.lib.getExe leanRuntime.components.hydra-lean-evaluator} \
      ${../../lean-tests/PostgresPromotion.py} \
      ${bundle}
    touch "$out"
  ''
