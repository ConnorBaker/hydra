# One packaged launcher owns all local roles, including the named queue.
{
  system,
  nixpkgs,
  localHydra,
  collector,
  iets,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs.lib) getExe;
  name = "hydra-local-scheduled";
  state = "/var/lib/${name}";
  jobs = pkgs.writeText "local-scheduled-jobs.nix" ''
    {
      ci.job = derivation {
        name = "local-scheduled-artifact";
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        args = [ "-c" "echo scheduled > \"$out\"" ];
        allowSubstitutes = false;
      };
      ci.waitForVerification = assert import ${state}/release.nix == "release"; { };
    }
  '';
  tools = {
    inherit name state system;
    jobs = toString jobs;
    cmp = "${pkgs.diffutils}/bin/cmp";
    local = "${../examples/local}";
    scheduled = "${../examples/local-scheduled}";
    iets = getExe iets;
    sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
    collector = getExe collector;
    stat = "${pkgs.coreutils}/bin/stat";
    systemctl = "${pkgs.systemd}/bin/systemctl";
    systemdRun = "${pkgs.systemd}/bin/systemd-run";
    curl = getExe pkgs.curl;
    jq = getExe pkgs.jq;
    pgrep = "${pkgs.procps}/bin/pgrep";
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;
  nodes.machine = {
    virtualisation = {
      writableStore = true;
      memorySize = 3072;
      additionalPaths = [ pkgs.bash ];
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      sandbox = true;
      sandbox-build-dir = "/build";
      substitute = false;
    };
    systemd.services.hydra-example = {
      environment = {
        IETS_CACHE = "false";
        NIX_REMOTE = "daemon";
      };
      serviceConfig = {
        Type = "exec";
        KillMode = "process";
        WorkingDirectory = "${state}/example";
        ExecStart = "${getExe localHydra} ./examples/local-scheduled/deployment.json";
        SuccessExitStatus = [ 143 ];
      };
    };
    systemd.services.${name} = {
      after = [ "nix-daemon.socket" ];
      environment.IETS_CACHE = "false";
      serviceConfig = {
        Type = "exec";
        ExecStart = "${getExe localHydra} ${state}/deployment.json";
        # Verify the launcher cleans up its own process groups.
        KillMode = "process";
        SuccessExitStatus = [ 143 ];
      };
    };
  };
  testScript = ''
    tools = ${builtins.toJSON tools}
  ''
  + builtins.readFile ./local-scheduled-hydra.py;
}
