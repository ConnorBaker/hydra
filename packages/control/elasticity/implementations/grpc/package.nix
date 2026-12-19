{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Baseline observation and relay over gRPC";
}
