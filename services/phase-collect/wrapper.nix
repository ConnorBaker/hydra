{
  lib,
  writeShellScriptBin,
  systemd,
  hydra-phase-collect,
}:

writeShellScriptBin "hydra-phase-collect" ''
  export HYDRA_TELEMETRY_SYSTEMCTL=${systemd}/bin/systemctl
  exec ${lib.getExe hydra-phase-collect} "$@"
''
