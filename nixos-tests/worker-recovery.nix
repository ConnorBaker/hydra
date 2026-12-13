{
  system,
  nixpkgs,
  worker,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  name = "hydra-worker-recovery";
  state = "/run/${name}";
  port = 50070;
  nix = "${pkgs.nix}/bin/nix";
  sqlite = "${pkgs.sqlite}/bin/sqlite3";
  client = pkgs.writeText "worker-recovery.lean" (builtins.readFile ./WorkerRecovery.lean);
  driver = "${pkgs.lib.getExe leanPrograms.hydra-lean} --run ${client}";
  traceNix = pkgs.writeShellScript "trace-recovery-nix" ''
    set -eu
    for argument in "$@"; do
      if test "$argument" = build; then
        printf '%s\n' "$$" >> "${state}/build-requests"
        break
      fi
    done
    exec "$HYDRA_WORKER_NIX" "$@"
  '';
  job = pkgs.writeText "worker-recovery-job.nix" ''
    derivation {
      name = "hydra-worker-recovery-output";
      system = "${system}";
      builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
      gate = "${state}/release";
      marker = "${state}/starts";
      allowSubstitutes = false;
      args = [ "-c" ${builtins.toJSON ''
        set -eu
        exec 4<> "$gate"
        printf '%s\n' "$$" >> "$marker"
        IFS= read -r -t 90 release <&4
        test "$release" = release
        printf '%s\n' 'completed by the original daemon attempt' > "$out"
      ''} ];
    }
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;

  nodes.machine = {
    virtualisation = {
      writableStore = true;
      memorySize = 2048;
      additionalPaths = [
        leanPrograms.hydra-lean
        pkgs.bash
      ];
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      # The test gate lets the driver observe a physical daemon build independently.
      sandbox = false;
      substitute = false;
      max-jobs = 2;
    };
    systemd.services.${name} = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment.TMPDIR = state;
      serviceConfig = {
        Type = "exec";
        # Keep the Nix client and its daemon job alive when the supervisor is killed.
        KillMode = "process";
        ExecStart = "${pkgs.lib.getExe worker} ${state}/worker.json 127.0.0.1:${toString port}";
      };
    };
  };

  testScript = ''
    import json
    import shlex
    from datetime import timedelta

    machine.start()
    timeout = timedelta(seconds=60)
    name = "${name}"
    state = "${state}"
    database = f"{state}/pool.sqlite"
    port = ${toString port}
    ledger = ["${sqlite}", database, name]
    machine.succeed(f"install -d -m 0755 {state}")
    machine.succeed(f"mkfifo -m 0666 {state}/release")
    machine.succeed(f"install -m 0666 /dev/null {state}/starts")

    drv = machine.succeed("${pkgs.nix}/bin/nix-instantiate ${job}").strip()
    output = machine.succeed(f"${pkgs.nix}/bin/nix-store --query --outputs {shlex.quote(drv)}").strip()
    output_file = shlex.quote(output)
    machine.fail(f"test -e {output_file}")
    config = {
        "nix": "${traceNix}",
        "ledger": {"database": database, "pool": name, "slots": 2, "durableLaunches": True},
        "profiles": [{
            "key": "gated", "originStore": "daemon", "targetStore": "daemon",
            "derivationPath": drv, "outputName": "out", "outputPath": output,
        }],
    }
    machine.succeed(f"printf '%s\n' {shlex.quote(json.dumps(config))} > {state}/worker.json")

    def control(mode, *args):
        machine.succeed(f"${driver} {shlex.join([mode, *args])}", timeout=timeout)

    def start_worker():
        machine.succeed(f"systemctl start {name}.service")
        machine.wait_for_open_port(port, timeout=timeout)
        return int(machine.succeed(f"systemctl show --property=MainPID --value {name}.service").strip())

    def only_builder():
        marks = machine.succeed(f"cat {state}/starts").splitlines()
        assert len(marks) == 1, marks
        requests = machine.succeed(f"cat {state}/build-requests").splitlines()
        assert len(requests) == 1, requests
        pid = int(marks[0])
        machine.succeed(f"kill -0 {pid}")
        return pid

    original = start_worker()
    assert original > 0
    control("seed", *ledger)
    control("start", str(port))
    machine.wait_until_succeeds(f"test -s {state}/starts", timeout=timeout)
    child = only_builder()
    machine.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {name}.service")
    machine.wait_until_succeeds(
        f"systemctl is-failed --quiet {name}.service && "
        f'test "$(systemctl show --property=ExecMainStatus --value {name}.service)" = 9',
        timeout=timeout,
    )
    assert only_builder() == child
    replacement = start_worker()
    assert replacement > 0 and replacement != original, (original, replacement)

    control("recover", str(port), *ledger)
    assert only_builder() == child
    machine.fail(f"test -e {output_file}")
    machine.succeed(f"printf 'release\n' > {state}/release", timeout=timeout)
    machine.wait_until_succeeds(f"${nix} --store daemon path-info {output_file}", timeout=timeout)
    assert machine.succeed(f"cat {output_file}") == "completed by the original daemon attempt\n"
    assert machine.succeed(f"cat {state}/starts").splitlines() == [str(child)]
    assert len(machine.succeed(f"cat {state}/build-requests").splitlines()) == 1
    control("verify-exit", str(port), *ledger)
  '';
}
