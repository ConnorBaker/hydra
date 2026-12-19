{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Nix named retention and publication adapters";
}
