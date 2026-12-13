{
  lib,
  writeShellScriptBin,
  sqlite,
  hydra-phase-forecast,
}:

writeShellScriptBin "hydra-phase-forecast" ''
  export HYDRA_SCHEDULER_SQLITE=${sqlite.bin}/bin/sqlite3
  exec ${lib.getExe hydra-phase-forecast} "$@"
''
