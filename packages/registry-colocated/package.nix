{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Bind local gRPC trigger listeners to the gateway’s SQLite history";
}
