{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Nix named delivery and confirmation conformance laws";
}
