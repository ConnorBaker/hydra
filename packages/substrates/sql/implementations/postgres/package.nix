{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Batch execution, blob codecs and bounded SQL identifiers";
}
