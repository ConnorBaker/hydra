{
  lib,
  writeShellApplication,
  sqlite,
  postgresql_17,
  hydra-trigger-registry,
}:

writeShellApplication {
  name = "hydra-trigger-registry";
  inheritPath = false;
  text = ''
    export HYDRA_TRIGGER_REGISTRY_SQLITE=${sqlite.bin}/bin/sqlite3
    export HYDRA_TRIGGER_REGISTRY_PSQL=${postgresql_17}/bin/psql
    exec ${lib.getExe hydra-trigger-registry} "$@"
  '';
}
