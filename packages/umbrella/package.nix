{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Complete Hydra library and verification imports";
}
