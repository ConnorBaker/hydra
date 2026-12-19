{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Enter an admitted managed Nix realization";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      callPackage,
      gzip,
      leanGrpcZlibHelper ? callPackage ../../packaging/lean/zlib-helper.nix { },
    }:

    writeShellApplication {
      name = "hydra-managed-warm-executor";
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        ${
          if leanGrpcZlibHelper == null then
            "unset LEAN_GRPC_ZLIB_HELPER"
          else
            "export LEAN_GRPC_ZLIB_HELPER=${lib.getExe leanGrpcZlibHelper}"
        }
        export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
        exec ${lib.getExe program} "$@"
      '';
    };
}
