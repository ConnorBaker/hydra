{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Baseline publication and warm pool pressure samples on disk";
}
