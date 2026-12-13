{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Iets evaluation, Nix realization and derivation evidence";
}
