{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Combined Hydra model and verification imports";
}
