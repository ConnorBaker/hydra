{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Evaluation cache, staging, and Iets journal runtime";
}
