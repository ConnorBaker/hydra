{
  lib,
  writeShellApplication,
  postgresql_17,
  sqlite,
  hydra-postgres-promote,
}:

writeShellApplication {
  name = "hydra-postgres-promote";
  inheritPath = false;
  text = ''
    exec ${lib.getExe hydra-postgres-promote} \
      ${postgresql_17}/bin/psql ${sqlite.bin}/bin/sqlite3 "$@"
  '';
}
