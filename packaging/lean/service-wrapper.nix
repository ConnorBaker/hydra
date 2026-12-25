# Composable wrapper helper for Lean service executables.
{
  lib,
  writeShellApplication,
}:
{
  name,
  program,
  inheritPath ? false,
  runtimeInputs ? [ ],
  runtimeEnv ? { },
  cliName ? false,
  leanGrpcZlibHelper ? false,
  nixExperimentalFeatures ? false,
  cacert ? null,
  extraText ? "",
  extraArgs ? [ ],
}:
let
  features =
    if nixExperimentalFeatures == true then
      "nix-command flakes"
    else if builtins.isList nixExperimentalFeatures then
      lib.concatStringsSep " " nixExperimentalFeatures
    else if builtins.isString nixExperimentalFeatures then
      nixExperimentalFeatures
    else
      null;
  argsStr = lib.optionalString (extraArgs != [ ]) (" " + lib.concatStringsSep " " extraArgs);
  text = lib.concatStrings (
    lib.optional (leanGrpcZlibHelper != false) (
      if leanGrpcZlibHelper == null then
        "unset LEAN_GRPC_ZLIB_HELPER\n"
      else
        "export LEAN_GRPC_ZLIB_HELPER=${lib.getExe leanGrpcZlibHelper}\n"
    )
    ++ lib.optional (features != null) ''
      export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = ${features}"
    ''
    ++ lib.optional (cacert != null) ''
      export NIX_SSL_CERT_FILE="''${NIX_SSL_CERT_FILE:-${cacert}/etc/ssl/certs/ca-bundle.crt}"
    ''
    ++ lib.optional (extraText != "") (
      if lib.hasSuffix "\n" extraText then extraText else "${extraText}\n"
    )
    ++ [
      ''
        exec ${lib.getExe program}${argsStr} "$@"
      ''
    ]
  );
in
writeShellApplication {
  inherit
    name
    inheritPath
    runtimeInputs
    text
    ;
  runtimeEnv = lib.optionalAttrs cliName { HYDRA_CLI_NAME = name; } // runtimeEnv;
}
