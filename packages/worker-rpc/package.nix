{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Worker gRPC dispatch and activity observation services";
}
