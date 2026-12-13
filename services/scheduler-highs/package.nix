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

    writeShellApplication {
      name = "hydra-scheduler-highs";
      inheritPath = false;
      text = ''
        exec ${lib.getExe program} \
          ${highs}/bin/highs ${coreutils}/bin/timeout "$@"
      '';
    };
}
