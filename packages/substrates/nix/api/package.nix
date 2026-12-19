{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Nix store paths, derivation JSON, outputs, and Iets report types";
}
