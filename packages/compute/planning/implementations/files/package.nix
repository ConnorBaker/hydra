{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Filesystem profile, baseline, and manifest loaders";
}
