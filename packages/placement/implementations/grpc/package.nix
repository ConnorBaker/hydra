{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Placement gRPC service and upload clients";
}
