{
  pkgs,
  mkLeanLibrary,
}:

let
  sqliteLib = pkgs.lib.getLib pkgs.sqlite;
  sqliteDev = pkgs.lib.getDev pkgs.sqlite;
in
mkLeanLibrary {
  src = ./.;
  cFiles = [ "c/sqlite_ffi.c" ];
  cFlags = [ "-I${sqliteDev}/include" ];
  extraLinkFlags = [
    "-L${sqliteLib}/lib"
    "-Wl,-rpath,${sqliteLib}/lib"
    "-lsqlite3"
  ];
  meta.description = "Persistent libsqlite3 C FFI adapter";
}
