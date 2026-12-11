{
  pkgs,
  web,
  evaluator,
  worker,
}:

pkgs.writeShellApplication {
  name = "hydra";
  inheritPath = false;
  text = ''
    exec ${pkgs.lib.getExe pkgs.python3} ${./lean-local.py} \
      ${pkgs.lib.getExe web} \
      ${pkgs.lib.getExe evaluator} \
      ${pkgs.lib.getExe worker} \
      ${pkgs.lib.getExe pkgs.grpc-health-probe} "$@"
  '';
}
