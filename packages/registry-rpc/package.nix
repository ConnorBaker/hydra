{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Protobuf and gRPC transport for the jobset trigger registry";
}
