{
  pkgs,
  leanRuntime,
  web,
  evaluator,
  worker,
  highsPlanner,
}:

pkgs.writeShellApplication {
  name = "hydra";
  inheritPath = false;
  text = ''
    export HYDRA_SCHEDULER_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3
    exec ${pkgs.lib.getExe pkgs.python3} ${./lean-local.py} \
      ${pkgs.lib.getExe web} \
      ${pkgs.lib.getExe evaluator} \
      ${pkgs.lib.getExe worker} \
      ${pkgs.lib.getExe pkgs.grpc-health-probe} \
      ${leanRuntime}/bin/hydra-scheduler \
      ${pkgs.lib.getExe highsPlanner} "$@"
  '';
}
