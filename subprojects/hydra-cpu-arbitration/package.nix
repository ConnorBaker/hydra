{
  lib,
  stdenv,
  systemd,
  nix,
  python3,
  replaceVars,
  runCommand,
  writeShellScriptBin,
  symlinkJoin,
  hydra-cpu-policy,
  hydra-managed-build,
}:

let
  adapter = replaceVars ./arbitration.py {
    inherit systemd nix;
    policy = hydra-cpu-policy;
    managedBuild = lib.getExe hydra-managed-build;
  };
  command =
    name: mode:
    writeShellScriptBin name ''
      exec ${python3}/bin/python3 -I ${adapter} ${mode} "$@"
    '';
in
assert stdenv.hostPlatform.isLinux;
symlinkJoin {
  name = "hydra-cpu-arbitration";
  passthru.tests.unit = runCommand "hydra-cpu-arbitration-tests" { } ''
    ${python3}/bin/python3 -I ${./test.py} ${adapter}
    touch "$out"
  '';
  paths = [
    (command "hydra-cpu-systemd-run" "register")
    (command "hydra-cpu-arbiter" "arbitrate")
  ];
  meta.platforms = lib.platforms.linux;
}
