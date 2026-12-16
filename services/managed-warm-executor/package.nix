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
      gzip,
    }:

    writeShellApplication {
      name = "hydra-managed-warm-executor";
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        unset LEAN_GRPC_ZLIB_HELPER
        export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
        exec ${lib.getExe program} "$@"
      '';
    };
}
