{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQLite worker launch permissions, recovery and reservation scopes";
}
