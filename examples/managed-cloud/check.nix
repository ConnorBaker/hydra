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
    ];
  }
  ''
    python3 -I ${./check.py} ${pkgs.lib.getExe leanRuntime.components.hydra-web-gateway} ${bundle}
    touch "$out"
  ''
