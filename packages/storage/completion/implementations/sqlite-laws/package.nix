{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQLite completion adapter proofs";
}
