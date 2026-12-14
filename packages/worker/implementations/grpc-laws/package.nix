{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Worker gRPC registration, dispatch and observation laws";
}
