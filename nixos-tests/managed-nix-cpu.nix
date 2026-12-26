{
  system,
  nixpkgs,
  worker,
  leanPrograms,
  arbiter,
}:
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  name = "hydra-managed-nix-cpu";
  state = "/var/lib/${name}";
  jobs = pkgs.writeText "${name}-jobs.nix" ''
    { label }: derivation {
      inherit label;
      name = "cpu-arbitration-" + label;
      system = "${system}";
      builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
      coreutils = builtins.storePath "${pkgs.coreutils}";
      allowSubstitutes = false;
      args = [ "-ec" ${builtins.toJSON ''
        # Start all three builders before introducing CPU pressure.
        "$coreutils/bin/mkfifo" go
        exec 4<>go
        : > "waiting-$label"
        IFS= read -r -t 150 token <&4
        test "$token" = run
        exec 4>&-
        spin() {
          # Only the first busy child owns the reply descriptor.
          if [[ $1 == 1 ]]; then exec 9>reply; fi
          while [[ ! -f release ]]; do
            ((SECONDS < 180)) || exit 71
            for ((i=0; i<4096; i++)); do :; done
            if [[ $1 == 1 && -f challenge ]]; then
              IFS= read -r token < challenge
              printf '%s\n' "$token" >&9
              set -- answered
            fi
          done
        }
        set --
        for n in 1 2 3 4 5 6; do spin "$n" & set -- "$@" "$!"; done
        : > "busy-$label"
        for pid in "$@"; do wait "$pid"; done
        echo "built-$label" > "$out"
      ''} ];
    }
  '';
  roles = {
    ordinary = 50070;
    first = 50071;
    second = 50072;
    expiry-ordinary = 50073;
    expiry-first = 50074;
    expiry-second = 50075;
  };
  workerBin = lib.getExe worker;
  config = pkgs.writeText "${name}.json" (
    builtins.toJSON {
      inherit
        state
        roles
        jobs
        workerBin
        ;
      nixbin = "${pkgs.nix}/bin";
      driver = pkgs.writeShellScript "hydra-check-kubernetes-builder" ''
        exec ${pkgs.lib.getExe leanPrograms.hydra-check-suite} kubernetes-builder "$@"
      '';
      sqlite = "${pkgs.sqlite}/bin/sqlite3";
      collector = lib.getExe leanPrograms.hydra-phase-collect;
      systemctl = "${pkgs.systemd}/bin/systemctl";
      stat = "${pkgs.coreutils}/bin/stat";
      systemdRun = "${pkgs.systemd}/bin/systemd-run";
      managedRun = "${arbiter}/bin/hydra-cpu-systemd-run";
    }
  );
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;
  nodes.machine = {
    virtualisation = {
      writableStore = true;
      memorySize = 3072;
      cores = 2;
      additionalPaths = [
        pkgs.bash
        pkgs.coreutils
      ];
    };
    nix = {
      package = pkgs.nix;
      distributedBuilds = false;
      settings = {
        experimental-features = [ "nix-command" ];
        sandbox = true;
        sandbox-build-dir = "/build";
        substitute = false;
      };
    };
    systemd.services =
      lib.mapAttrs' (
        label: port:
        lib.nameValuePair "fixture-${label}" {
          environment.TMPDIR = "${state}/${label}";
          serviceConfig = {
            Type = "exec";
            ExecStart = "${workerBin} ${state}/${label}/worker.json 127.0.0.1:${toString port}";
          };
        }
      ) roles
      // {
        fixture-arbiter.serviceConfig = {
          Type = "exec";
          ExecStart = "${arbiter}/bin/hydra-cpu-arbiter 2";
          Restart = "no";
        };
      };
  };
  testScript = ''
    from datetime import timedelta
    machine.start()
    machine.wait_for_unit("multi-user.target")
    machine.succeed("uname -r; install -d -m 0700 ${state}")
    try:
        status, output = machine.execute(
            "${pkgs.python3}/bin/python3 -B ${./managed-nix-cpu.py} ${config}",
            timeout=timedelta(minutes=5),
        )
        print(output, flush=True)
        assert status == 0, status
    finally:
        machine.succeed("journalctl --no-pager -u 'fixture-*' -u 'hydra-build-*' -u 'hydra-executor-*'")
  '';
}
