{
  lib,
  writeShellApplication,
  highs,
  coreutils,
  hydra-scheduler-highs,
}:

writeShellApplication {
  name = "hydra-scheduler-highs";
  inheritPath = false;
  text = ''
    exec ${lib.getExe hydra-scheduler-highs} \
      ${highs}/bin/highs ${coreutils}/bin/timeout "$@"
  '';
}
