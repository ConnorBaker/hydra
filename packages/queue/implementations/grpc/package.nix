{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Protobuf and gRPC transport for direct build submission and observation";
}
