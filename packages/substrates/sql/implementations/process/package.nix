{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Subprocess batch execution for SQL clients";
}
