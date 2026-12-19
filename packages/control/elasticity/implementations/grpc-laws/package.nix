{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "gRPC baseline-sampling adapter correspondence laws";
}
