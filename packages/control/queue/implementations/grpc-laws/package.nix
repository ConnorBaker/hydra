{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Queue gRPC adapter proofs";
}
