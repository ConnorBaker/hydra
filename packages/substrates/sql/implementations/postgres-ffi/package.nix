{
  pkgs,
  mkLeanLibrary,
  postgresql ? pkgs.postgresql,
}:

let
  pgLib = pkgs.lib.getLib postgresql;
  pgDev = pkgs.lib.getDev postgresql;
in
mkLeanLibrary {
  src = ./.;
  cFiles = [ "c/postgres_ffi.c" ];
  cFlags = [ "-I${pgDev}/include" ];
  extraLinkFlags = [
    "-L${pgLib}/lib"
    "-Wl,-rpath,${pgLib}/lib"
    "-lpq"
  ];
  meta.description = "Persistent libpq C FFI adapter";
}
