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
  # The injected pulse recorder is named psql for the service wrapper.
  # It must see stdin, not be bypassed by the native libpq pool.
  config.Env = [ "PATH=/bin" ] ++ pkgs.lib.optional (psql != pkgs.postgresql) "HYDRA_SQL_DISABLE_FFI=1";
}
