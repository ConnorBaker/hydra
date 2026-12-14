{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "gRPC adapters for direct build ingress and worker locality probes";
}
