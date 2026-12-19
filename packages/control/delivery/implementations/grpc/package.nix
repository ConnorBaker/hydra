{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "gRPC client and receiver for named artifact delivery";
}
