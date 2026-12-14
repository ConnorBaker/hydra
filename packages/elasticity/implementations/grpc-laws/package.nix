{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Laws for polling baseline measurements over gRPC";
}
