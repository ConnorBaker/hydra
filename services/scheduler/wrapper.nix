{
  lib,
  writeShellScriptBin,
  sqlite,
  hydra-scheduler,
}:

writeShellScriptBin "hydra-scheduler" ''
  export HYDRA_SCHEDULER_SQLITE=${sqlite.bin}/bin/sqlite3
  exec ${lib.getExe hydra-scheduler} "$@"
''
