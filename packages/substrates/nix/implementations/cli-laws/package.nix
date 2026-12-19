{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Nix CLI realization, Iets launch, and activity log conformance laws";
}
