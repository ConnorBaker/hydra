{
  pkgs,
  mkLeanLibrary,
  postgresql ? pkgs.postgresql,
}:

let
  pgLib = pkgs.lib.getLib postgresql;
  pgDev = pkgs.lib.getDev postgresql;
  ssl = pkgs.lib.getLib pkgs.openssl;
  inherit (pkgs.stdenv.hostPlatform) isLinux;
in
mkLeanLibrary {
  src = ./.;
  usesOpenSsl = true;
  cFiles = [ "c/postgres_ffi.c" ];
  cFlags = [ "-I${pgDev}/include" ];
  extraLinkFlags =
    pkgs.lib.optional isLinux "-Wl,--push-state,--no-as-needed"
    ++ [
      "-L${ssl}/lib"
      "-Wl,-rpath,${ssl}/lib"
    ]
    ++ (
      if isLinux then
        [
          "-lssl"
          "-lcrypto"
        ]
      else
        [
          "-Wl,-needed-lssl"
          "-Wl,-needed-lcrypto"
        ]
    )
    ++ pkgs.lib.optional isLinux "-Wl,--pop-state"
    ++ [
      "-L${pgLib}/lib"
      "-Wl,-rpath,${pgLib}/lib"
      "-lpq"
    ];
  meta.description = "Persistent libpq C FFI adapter";
}
