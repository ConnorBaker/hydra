{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Serve HiGHS placement decisions over gRPC";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      highs,
      coreutils,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-scheduler-highs";
      inherit program;
      runtimeEnv = {
        HYDRA_HIGHS = "${highs}/bin/highs";
        HYDRA_TIMEOUT = "${coreutils}/bin/timeout";
      };
    };
}
