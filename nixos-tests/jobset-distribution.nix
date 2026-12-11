{
  system,
  nixpkgs,
  web,
  nixWithGrpc,
  nixGrpcDaemon,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  project = "lean-distribution";
  jobset = "two-workers";
  runtimeDirectory = "hydra-jobset-distribution";
  stateDirectory = "/run/${runtimeDirectory}";
  releaseEvaluation = "${stateDirectory}/release-evaluation.nix";
  workerGates = "${stateDirectory}/build-gates";
  sandboxGate = "/hydra-test-gates/release";
  webPort = 3000;
  gatewayPort = 8089;
  grpcPort = 50051;
  nix = "${pkgs.nix}/bin/nix";
  nixStore = "${pkgs.nix}/bin/nix-store";
  grpcNix = "${nixWithGrpc}/bin/nix";
  workerNames = [
    "workerone"
    "workertwo"
  ];
  workerUri = name: "grpc://${name}:${toString grpcPort}?insecure=1";

  jobs = pkgs.writeText "distributed-jobset.nix" ''
    { system, builder, evaluationGate, buildGate }:
    let
      job = artifact: selected:
        let
          dependency = derivation {
            name = "hydra-distribution-dependency-" + artifact;
            inherit system builder artifact;
            allowSubstitutes = false;
            args = [ "-c" "printf '%s\\n' \"$artifact-dependency\" > \"$out\"" ];
          };
        in derivation {
          name = "hydra-distribution-" + artifact;
          inherit system builder artifact selected buildGate;
          source = dependency.out;
          outputs = [ "out" "debug" ];
          allowSubstitutes = false;
          args = [ "-c" "
            set -eu
            IFS= read -r release < \"$buildGate\"
            test \"$release\" = release
            if test \"$selected\" = out; then target=$out; other=$debug; else target=$debug; other=$out; fi
            printf '%s\\n' \"$artifact\" \"$source\" > \"$target\"
            printf '%s\\n' unselected > \"$other\"
          " ];
        };
    in {
      ci = {
        first = job "first" "out";
        second = job "second" "debug";
        zzWait = assert import evaluationGate == "release"; { };
      };
    }
  '';

  config = pkgs.writeText "jobset-distribution.json" (
    builtins.toJSON {
      workers = map (name: {
        inherit name;
        store = workerUri name;
        systems = [ system ];
        slots = 1;
      }) workerNames;
      jobsets = [
        {
          inherit project;
          name = jobset;
          source = toString jobs;
          selections = [
            {
              name = [
                "ci"
                "first"
              ];
              output = "out";
            }
            {
              name = [
                "ci"
                "second"
              ];
              output = "debug";
            }
          ];
          evaluationArgs = [
            "--impure"
            "--workers"
            "1"
            "--force-recurse"
            "--eval-store"
            "daemon"
            "--option"
            "allow-import-from-derivation"
            "false"
            "--argstr"
            "system"
            system
            "--arg"
            "builder"
            ''builtins.storePath "${pkgs.bash}" + "/bin/bash"''
            "--argstr"
            "evaluationGate"
            releaseEvaluation
            "--argstr"
            "buildGate"
            sandboxGate
          ];
        }
      ];
    }
  );

  machine = { lib, ... }: {
    virtualisation = {
      memorySize = lib.mkDefault 2048;
      writableStore = true;
      additionalPaths = [ pkgs.bash ];
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      substitute = false;
      require-sigs = true;
    };
  };

  worker = { config, ... }: {
    imports = [ machine ];
    networking.firewall.allowedTCPPorts = [ grpcPort ];
    users.groups.hydra-grpc-fixture = { };
    users.users.hydra-grpc-fixture = {
      isSystemUser = true;
      group = "hydra-grpc-fixture";
    };
    systemd.services.hydra-grpc-worker-test = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment.TMPDIR = "/var/cache/hydra-grpc-worker-test";
      serviceConfig = {
        Type = "exec";
        User = "hydra-grpc-fixture";
        Group = "hydra-grpc-fixture";
        CacheDirectory = "hydra-grpc-worker-test";
        ExecStart = "${pkgs.lib.getExe nixGrpcDaemon} --listen 0.0.0.0:${toString grpcPort} --advertise ${config.networking.hostName}:${toString grpcPort} --max-jobs 1 --log-level debug";
      };
    };
    nix.settings.extra-sandbox-paths = [ "/hydra-test-gates=${workerGates}" ];
    nix.extraOptions = "!include ${stateDirectory}/cache-trust.conf";
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-jobset-distribution";

  nodes.server = {
    imports = [ machine ];
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    virtualisation.memorySize = 3072;
    systemd.services.hydra-jobset-distribution-test = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment = {
        HYDRA_WEB_STATE_DIR = stateDirectory;
        TMPDIR = stateDirectory;
        IETS_CACHE = "false";
      };
      serviceConfig = {
        Type = "exec";
        ExecStart = "${web}/bin/hydra-web ${config} ${toString webPort} ${toString gatewayPort}";
        RuntimeDirectory = runtimeDirectory;
      };
    };
  };
  nodes.workerone = worker;
  nodes.workertwo = worker;

  testScript = ''
    import json
    import shlex
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=90)
    root = "${stateDirectory}"
    gates = "${workerGates}"
    evaluation_gate = "${releaseEvaluation}"
    web_url = "http://127.0.0.1:${toString webPort}"
    path = "/jobset/${project}/${jobset}"
    curl = "${pkgs.curl}/bin/curl"
    jq = "${pkgs.jq}/bin/jq"
    service = "hydra-jobset-distribution-test.service"
    grpc_service = "hydra-grpc-worker-test.service"
    workers = {"workerone": workerone, "workertwo": workertwo}
    stores = ${
      builtins.toJSON (
        builtins.listToAttrs (
          map (name: {
            inherit name;
            value = workerUri name;
          }) workerNames
        )
      )
    }

    def request(*args, accept="application/json"):
        return shlex.join([
            curl, "--fail-with-body", "--silent", "--show-error", "--max-time", "15",
            "--header", f"Accept: {accept}", *args, f"{web_url}{path}",
        ])

    def wait_for_run(condition):
        check = shlex.join([jq, "-e", condition])
        server.wait_until_succeeds(f"{request()} | {check}", timeout=timeout)
        return json.loads(server.succeed(request(), timeout=timeout))["latest"]

    def invalid_paths(node, paths):
        return node.succeed(shlex.join([
            "${nixStore}", "--store", "daemon", "--check-validity", "--print-invalid", "--", *paths,
        ]), timeout=timeout).splitlines()

    server.wait_for_unit("nix-daemon.socket", timeout=timeout)
    server.succeed(f"install -d -m 0700 {root}")
    server.succeed(f"mkfifo {evaluation_gate}")
    server.succeed(
        f"umask 077; ${nix} key generate-secret --key-name hydra-distribution-test > {root}/cache-key"
    )
    signing_key = server.succeed(f"${nix} key convert-secret-to-public < {root}/cache-key").strip()
    server.succeed(f"${nix} --store daemon store sign --recursive --key-file {root}/cache-key ${pkgs.bash}")
    server.succeed(f"unlink {root}/cache-key")
    # The gRPC endpoints are plaintext inside this disposable VM network.
    for name, node in workers.items():
        node.wait_for_unit("nix-daemon.socket", timeout=timeout)
        node.succeed(f"install -d -m 0755 {gates} && mkfifo -m 0666 {gates}/release")
        trust = shlex.quote("extra-trusted-public-keys = " + signing_key)
        node.succeed(f"printf '%s\n' {trust} > {root}/cache-trust.conf")
        node.succeed("systemctl restart nix-daemon.service")
        node.succeed(f"systemctl start {grpc_service}")
        node.wait_for_open_port(${toString grpcPort}, timeout=timeout)
        server.succeed(shlex.join(["${grpcNix}", "store", "info", "--store", stores[name]]), timeout=timeout)
    server.succeed(f"systemctl start {service}")
    server.wait_for_open_port(${toString gatewayPort}, addr="127.0.0.1", timeout=timeout)
    server.wait_for_open_port(${toString webPort}, addr="127.0.0.1", timeout=timeout)

    with subtest("Stage two derivations over gRPC while evaluation remains open"):
        redirect = server.succeed(request(
            "--header", f"Origin: {web_url}", "--referer", f"{web_url}{path}",
            "--data", "", "--output", "/dev/null", "--write-out", "%{http_code} %{redirect_url}",
            accept="text/html",
        ), timeout=timeout).strip()
        assert redirect == f"303 {web_url}{path}", redirect
        pending = wait_for_run(
            '.latest.evaluation.status == "running" and (.latest.builds | length == 2) '
            'and all(.latest.builds[]; .status == "running")'
        )
        derivations = [entry["derivationPath"] for entry in pending["builds"]]
        assert len(set(derivations)) == 2 and invalid_paths(server, derivations) == [], pending
        staged = {}
        for name, node in workers.items():
            query = shlex.join([
                "${nixStore}", "--store", "daemon", "--check-validity", "--print-invalid", "--", *derivations,
            ])
            node.wait_until_succeeds(f'test "$({query} | wc -l)" -eq 1', timeout=timeout)
            (missing,) = invalid_paths(node, derivations)
            (staged[name],) = set(derivations) - {missing}
        assert set(staged.values()) == set(derivations), staged

    with subtest("Observe each output only in the worker store identified by the web UI"):
        for node in workers.values():
            node.succeed(f"printf 'release\n' > {gates}/release", timeout=timeout)
        observed = wait_for_run(
            '.latest.evaluation.status == "running" and (.latest.builds | length == 2) '
            'and all(.latest.builds[]; .status != "running")'
        )
        builds = observed["builds"]
        assert all(row["status"] == "succeeded" for row in builds), builds
        assert {row["worker"] for row in builds} == set(workers), builds
        assert {(tuple(row["selection"]["name"]), row["selection"]["output"]) for row in builds} == {
            (("ci", "first"), "out"), (("ci", "second"), "debug"),
        }, builds
        for row in builds:
            chosen = row["worker"]
            node = workers[chosen]
            output = row["outputPath"]
            assert row["derivationPath"] == staged[chosen] and output.startswith("/nix/store/"), row
            assert invalid_paths(server, [output]) == [output], row
            for other, alternative in workers.items():
                assert invalid_paths(alternative, [output]) == ([] if other == chosen else [output]), row
            (artifact, dependency) = node.succeed(shlex.join([
                "${pkgs.coreutils}/bin/cat", "--", output,
            ]), timeout=timeout).splitlines()
            assert artifact == row["selection"]["name"][1], row
            assert invalid_paths(node, [dependency]) == [], row
            assert node.succeed(shlex.join([
                "${pkgs.coreutils}/bin/cat", "--", dependency,
            ]), timeout=timeout) == f"{artifact}-dependency\n", row
            rpc_log = node.succeed(f"journalctl -u {grpc_service} --no-pager -o cat")
            assert "event=rpc method=AddMultipleToStore" in rpc_log, rpc_log
            assert "event=rpc method=BuildDerivation" in rpc_log, rpc_log

        release = shlex.quote('"release"')
        server.succeed(f"printf '%s\n' {release} > {evaluation_gate}", timeout=timeout)
        finished = wait_for_run('.latest.status == "succeeded" and .latest.evaluation.status == "succeeded"')
        assert finished["id"] == observed["id"] and finished["builds"] == builds, finished
  '';
}
