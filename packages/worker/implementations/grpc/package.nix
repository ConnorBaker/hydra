{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Worker gRPC protocols, dispatch clients and observation services";
}
