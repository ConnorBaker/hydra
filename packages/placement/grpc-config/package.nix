{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Endpoint and protobuf payload options for the placement gRPC adapter";
}
