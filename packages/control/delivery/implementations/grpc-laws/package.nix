{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "gRPC named-delivery adapter correspondence laws";
}
