{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "gRPC adapter for admitted evaluation work";
}
