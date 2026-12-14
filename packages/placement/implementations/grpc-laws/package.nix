{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Placement gRPC and upload correspondence laws";
}
