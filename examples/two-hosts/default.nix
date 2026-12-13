{
  pkgs,
  evaluator,
  leanRuntime,
}:

pkgs.writeShellApplication {
  name = "hydra-init-two-hosts";
  inheritPath = false;
  text = ''
    export HYDRA_SCHEDULER_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3
    exec ${pkgs.lib.getExe pkgs.python3} ${./initialize.py} \
      ${../local}/jobs.nix \
      ${pkgs.lib.getExe evaluator} \
      ${pkgs.lib.getExe leanRuntime.components.hydra-scheduler} "$@"
  '';
}
