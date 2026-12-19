{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Abstract store realization and publication refinement laws";
}
