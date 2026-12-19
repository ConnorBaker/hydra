{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQLite batch access and database initialization";
}
