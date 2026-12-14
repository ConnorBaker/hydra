{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Native Nix worker control and SQLite observation adapters";
}
