{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "gRPC connections, routes and response handling";
}
