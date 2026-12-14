{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQL helpers and SQLite completion history adapters";
}
