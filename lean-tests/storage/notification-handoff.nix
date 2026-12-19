{
  pkgs,
  programs,
  iets,
}:
pkgs.runCommand "hydra-notification-handoff" { } ''
  mkdir "$TMPDIR/handoff"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 480s \
    ${pkgs.python3}/bin/python3 ${../control/NotificationHandoff.py} ${../compute/PostgresPromotion.py} \
    ${../control/PairedBuildNotifications.py} ${../control/NativeWorkerGateway.py} \
    ${pkgs.lib.getExe programs.hydra-web-gateway} ${pkgs.lib.getExe programs.hydra-lean-evaluator} \
    ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.postgresql}/bin/psql ${pkgs.lib.getExe iets} ${pkgs.nix}/bin/nix \
    ${pkgs.bash}/bin/bash ${pkgs.stdenv.hostPlatform.system} "$TMPDIR/handoff"
  touch "$out"
''
