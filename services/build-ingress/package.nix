{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Submit approved realizations to a named Hydra queue over gRPC";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      sqlite,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-build-ingress";
      inherit program;
      inheritPath = true;
      runtimeEnv.HYDRA_SCHEDULER_SQLITE = "${sqlite.bin}/bin/sqlite3";
    };
}
