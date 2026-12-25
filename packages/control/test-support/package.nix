{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Shared test assertion, temporary directory, loopback, and gRPC harness helpers";
}
