{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Worker gRPC server conformance laws";
}
