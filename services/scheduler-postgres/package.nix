{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Admit named PostgreSQL work or visit realization grants";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      postgresql,
      nix,
      gzip,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-scheduler-postgres";
      inherit program;
      # The worker can return gzip frames beyond the stored-block fallback.
      runtimeInputs = [ gzip ];
      nixExperimentalFeatures = true;
      extraArgs = [
        "${postgresql}/bin/psql"
        "${nix}/bin/nix"
        "${nix}/bin/nix-store"
      ];
    };
}
