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

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-managed-warm-executor";
      inherit program leanGrpcZlibHelper;
      runtimeInputs = [ gzip ];
      nixExperimentalFeatures = true;
    };
}
