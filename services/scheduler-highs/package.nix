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
      extraArgs = [
        "${highs}/bin/highs"
        "${coreutils}/bin/timeout"
      ];
    };
}
