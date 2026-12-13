{
  pkgs,
  web,
  evaluator ? null,
  worker ? null,
  scheduler ? null,
  highsPlanner ? null,
}:

let
  # The scheduler executable also serves the reference planner.
  probe =
    if
      builtins.any (role: role != null) [
        evaluator
        worker
        scheduler
        highsPlanner
      ]
    then
      pkgs.grpc-health-probe
    else
      null;
  # Preserve the supervisor's positional arguments without a PATH fallback.
  executable = role: if role == null then "" else pkgs.lib.getExe role;
  programs = map executable [
    web
    evaluator
    worker
    probe
    scheduler
    highsPlanner
  ];
in
pkgs.writeShellApplication {
  name = "hydra";
  inheritPath = false;
  derivationArgs.postCheck = ''
    ${pkgs.lib.getExe pkgs.python3} ${./lean-local-test.py} ${./lean-local.py}
  '';
  text = ''
    ${pkgs.lib.optionalString (
      scheduler != null
    ) "export HYDRA_SCHEDULER_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3"}
    exec ${pkgs.lib.getExe pkgs.python3} ${./lean-local.py} ${pkgs.lib.escapeShellArgs programs} "$@"
  '';
}
