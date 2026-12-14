{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Managed Nix build invocation";
}
