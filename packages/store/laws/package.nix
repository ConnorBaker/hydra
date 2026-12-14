{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Nix capture, transfer, retention and replica recovery laws";
}
