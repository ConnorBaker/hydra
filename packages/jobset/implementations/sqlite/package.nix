{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQLite archive for exact jobset attempt logs";
}
