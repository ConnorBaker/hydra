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
      register = pkgs.lib.getExe leanRuntime.components.hydra-headless-register;
      scheduler = pkgs.lib.getExe leanRuntime.components.hydra-scheduler;
      worker = pkgs.lib.getExe leanRuntime.components.hydra-worker;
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
