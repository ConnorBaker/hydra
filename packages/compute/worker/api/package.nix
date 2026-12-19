{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Pure worker control commands and evidence types";
}
