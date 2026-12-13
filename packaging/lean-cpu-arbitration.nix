{
  pkgs,
  leanRuntime,
  tribuchet,
}:

let
  policy = import ./lean-cpu-policy.nix { inherit pkgs tribuchet; };
  adapter = pkgs.replaceVars ./lean-cpu-arbitration.py {
    systemd = pkgs.systemd;
    nix = pkgs.nix;
    inherit policy;
    managedBuild = pkgs.lib.getExe leanRuntime.components.hydra-managed-build;
  };
  command =
    name: mode:
    pkgs.writeShellScriptBin name ''
      exec ${pkgs.python3}/bin/python3 -I ${adapter} ${mode} "$@"
    '';
in
assert pkgs.stdenv.hostPlatform.isLinux;
pkgs.symlinkJoin {
  name = "hydra-cpu-arbitration";
  postBuild = ''
    ${pkgs.python3}/bin/python3 -I ${./lean-cpu-arbitration-test.py} ${adapter}
  '';
  paths = [
    (command "hydra-cpu-systemd-run" "register")
    (command "hydra-cpu-arbiter" "arbitrate")
  ];
  meta.platforms = pkgs.lib.platforms.linux;
}
