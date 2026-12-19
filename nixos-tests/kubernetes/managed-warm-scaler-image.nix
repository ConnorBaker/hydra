{
  pkgs,
  leanRuntime,
  psql ? pkgs.postgresql,
}:
let
  scaler = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-scaler-postgres.wrap {
    postgresql = psql;
  };
in
pkgs.dockerTools.buildLayeredImage {
  name = "hydra-managed-warm-scaler";
  tag = "fixture";
  contents = [
    scaler
    pkgs.kubectl
    pkgs.dockerTools.fakeNss
  ];
  config.Env = [ "PATH=/bin" ];
}
