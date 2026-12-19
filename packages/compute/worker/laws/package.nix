{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Worker launch, completion and observation laws";
}
