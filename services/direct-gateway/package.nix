{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Serve the direct jobset HTTP gateway";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      iets,
      nix,
      sqlite,
      coreutils,
      curl,
      gitMinimal,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-direct-gateway";
      inherit program;
      runtimeInputs = [
        coreutils
        curl
        gitMinimal
      ];
      runtimeEnv = {
        HYDRA_WEB_IETS = lib.getExe iets;
        HYDRA_WEB_NIX = "${nix}/bin/nix";
        HYDRA_WEB_NIX_STORE = "${nix}/bin/nix-store";
        HYDRA_WEB_SQLITE = "${sqlite.bin}/bin/sqlite3";
      };
      extraText = "umask 077";
    };
}
