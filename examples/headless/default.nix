{
  pkgs,
  leanRuntime,
}:

pkgs.writeShellApplication {
  name = "hydra-headless-example";
  inheritPath = false;
  runtimeEnv.HYDRA_HEADLESS_TOOLS = pkgs.writeText "hydra-headless-tools.json" (
    builtins.toJSON {
      system = pkgs.stdenv.hostPlatform.system;
      lean = "${leanRuntime.lean}/bin/hydra-lean";
      register = "${./Register.lean}";
      scheduler = "${leanRuntime}/bin/hydra-scheduler";
      worker = "${leanRuntime}/bin/hydra-worker";
      sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
      nix = "${pkgs.nix}/bin/nix";
      nixStore = "${pkgs.nix}/bin/nix-store";
      nixInstantiate = "${pkgs.nix}/bin/nix-instantiate";
      bash = "${pkgs.pkgsStatic.bashNonInteractive}/bin/bash";
    }
  );
  text = ''
    exec ${pkgs.python3}/bin/python3 -I ${./run.py} "$@"
  '';
  meta.description = "Schedule and build a fixed local example without the web service";
}
