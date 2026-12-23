{
  system,
  nixpkgs,
  worker,
  nixGrpcDaemon,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  name = "hydra-realization-worker-grpc";
  state = "/run/${name}";
  storePort = 50051;
  workerPort = 50070;
  nix = "${pkgs.nix}/bin/nix";
  client = pkgs.writeText "realization-worker-grpc.lean" (
    builtins.readFile ./RealizationWorkerGrpc.lean
  );
  verifier = "${pkgs.lib.getExe leanPrograms.hydra-lean} --run ${client}";
  traceNix = pkgs.writeShellScript "trace-worker-nix" ''
    set -eu
    printf '%s\n' "worker nix:" "$@" >> "$TMPDIR/nix.stderr"
    exec "$HYDRA_WORKER_NIX" "$@" 2>> "$TMPDIR/nix.stderr"
  '';
  job = pkgs.writeText "realization-worker-grpc.nix" ''
    let
      args = {
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        allowSubstitutes = false;
      };
      dep = derivation (args // {
        name = "hydra-worker-grpc-dependency";
        args = [ "-c" "printf '%s\n' dependency > \"$out\"" ];
      });
    in derivation (args // {
      name = "hydra-worker-grpc-output";
      inherit dep;
      args = [ "-c" "printf '%s\n' grpc-worker \"$(<\"$dep\")\" > \"$out\"" ];
    })
  '';
  machine = { ... }: {
    virtualisation = {
      writableStore = true;
      memorySize = 2048;
      additionalPaths = [
        pkgs.bash
        leanPrograms.hydra-lean
      ];
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      substitute = false;
      require-sigs = true;
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;

  nodes.origin = { config, ... }: {
    imports = [ machine ];
    networking.firewall.allowedTCPPorts = [ storePort ];
    users.groups.hydra-store-test = { };
    users.users.hydra-store-test = {
      isSystemUser = true;
      group = "hydra-store-test";
    };
    systemd.services.hydra-worker-origin = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment.TMPDIR = "/var/cache/hydra-worker-origin";
      serviceConfig = {
        Type = "exec";
        User = "hydra-store-test";
        Group = "hydra-store-test";
        CacheDirectory = "hydra-worker-origin";
        ExecStart = "${pkgs.lib.getExe nixGrpcDaemon} --listen 0.0.0.0:${toString storePort} --advertise ${config.networking.hostName}:${toString storePort} --max-jobs 1";
      };
    };
  };

  nodes.realizer = {
    imports = [ machine ];
    networking.firewall.allowedTCPPorts = [ workerPort ];
    nix.extraOptions = "!include ${state}/store-trust.conf";
    systemd.services.hydra-realization-grpc = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment.TMPDIR = state;
      serviceConfig = {
        Type = "exec";
        RuntimeDirectory = name;
        ExecStart = "${pkgs.lib.getExe worker} ${state}/worker.json 0.0.0.0:${toString workerPort}";
      };
    };
  };

  testScript = { nodes, ... }: ''
    import json
    import shlex
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=90)
    state = "${state}"
    for node in [origin, realizer]:
        node.succeed(f"install -d {state}")

    drv = origin.succeed("${pkgs.nix}/bin/nix-instantiate ${job}").strip()
    output = origin.succeed(f"${pkgs.nix}/bin/nix-store --query --outputs {shlex.quote(drv)}").strip()
    origin.fail(f"test -e {shlex.quote(output)}")
    realizer.fail(f"test -e {shlex.quote(drv)}")

    origin.succeed(f"umask 077; ${nix} key generate-secret --key-name hydra-worker-grpc-test > {state}/key")
    key = origin.succeed(f"${nix} key convert-secret-to-public < {state}/key").strip()
    origin.succeed(f"${nix} --store daemon store sign --recursive --key-file {state}/key {shlex.quote(drv)}")
    origin.succeed(f"unlink {state}/key")
    trust = shlex.quote("extra-trusted-public-keys = " + key)
    realizer.succeed(f"printf '%s\n' {trust} > {state}/store-trust.conf && systemctl restart nix-daemon.service")
    origin.succeed("systemctl start hydra-worker-origin.service")
    origin.wait_for_open_port(${toString storePort}, timeout=timeout)

    database = f"{state}/ledger.sqlite"
    profile = {
        "key": "grpc-origin",
        "originStore": "grpc://origin:${toString storePort}?insecure=1",
        "targetStore": "daemon",
        "derivationPath": drv,
        "outputName": "out",
        "outputPath": output,
    }
    config = {"nix": "${traceNix}", "ledger": {"database": database, "pool": "${name}", "slots": 1},
              "profiles": [profile]}
    realizer.succeed(f"printf '%s\n' {shlex.quote(json.dumps(config))} > {state}/worker.json")
    realizer.succeed(f"${verifier} seed ${pkgs.sqlite}/bin/sqlite3 {database} ${name} {shlex.quote(drv)} {shlex.quote(output)}")
    realizer.succeed("systemctl start hydra-realization-grpc.service")
    realizer.wait_for_open_port(${toString workerPort}, timeout=timeout)

    status, detail = origin.execute(
        f"${verifier} drive ${nodes.realizer.networking.primaryIPAddress} ${toString workerPort} {shlex.quote(drv)} {shlex.quote(output)}",
        timeout=timeout,
    )
    assert status == 0, detail + "\n" + realizer.succeed(f"cat {state}/nix.stderr")
    artifact = realizer.succeed(f"cat {shlex.quote(output)}").splitlines()
    assert artifact == ["grpc-worker", "dependency"], artifact
    origin.fail(f"test -e {shlex.quote(output)}")
    realizer.succeed(f"${verifier} verify ${pkgs.sqlite}/bin/sqlite3 {database} ${name}")
  '';
}
