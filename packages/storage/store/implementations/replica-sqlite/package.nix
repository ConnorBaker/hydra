{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQLite registry for accepted derivation replica origins";
}
