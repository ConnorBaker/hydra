{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Evaluation backend and journal interfaces";
}
