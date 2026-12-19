{
  system,
  nixpkgs,
  iets,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  port = 50060;
  unit = "hydra-evaluator-start-test.service";
  state = "/var/lib/hydra-evaluator-start-test";
  runtime = "/run/hydra-evaluator-start-test";
  gate = "${runtime}/release.nix";
  activeConfig = "${runtime}/config.json";
  launches = "${state}/launches";
  jobset = ./iets-jobs.nix;

  evaluator = pkgs.writeShellScript "record-iets-launch" ''
    printf 'launched\n' >> ${launches}
    exec ${pkgs.lib.getExe iets} "$@"
  '';
  args = [
    "--impure"
    "--workers"
    "1"
    "--force-recurse"
    "--eval-store"
    "daemon"
    "--gc-roots-dir"
    "${state}/roots"
    "--option"
    "allow-import-from-derivation"
    "false"
    "--argstr"
    "system"
    system
    "--arg"
    "builder"
    ''builtins.storePath "${pkgs.bash}" + "/bin/bash"''
  ];
  profile = key: evaluationArgs: {
    inherit key evaluationArgs;
    source = "${jobset}";
  };
  gatedArgs = args ++ [
    "--argstr"
    "releaseGate"
    gate
  ];
  workerConfig =
    label: configuredArgs:
    pkgs.writeText "hydra-evaluator-start-${label}.json" (
      builtins.toJSON {
        iets = toString evaluator;
        sqlite = "${pkgs.sqlite}/bin/sqlite3";
        journal = "${state}/reports.sqlite";
        profiles = [
          (profile "gated" configuredArgs)
          (profile "other" args)
        ];
      }
    );
  originalConfig = workerConfig "original" gatedArgs;
  changedConfig = workerConfig "changed" (gatedArgs ++ [ "--meta" ]);

  python = pkgs.python3.withPackages (ps: [
    ps.grpcio
    ps.protobuf
  ]);
  generator = pkgs.python3.withPackages (ps: [ ps.grpcio-tools ]);
  controlWire = ../packages/compute/evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/jobset_control.proto;
  pagesWire = ../packages/compute/evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/report_pages.proto;
  client = pkgs.runCommand "hydra-evaluator-start-client" { nativeBuildInputs = [ generator ]; } ''
    mkdir -p "$out"
    cp ${controlWire} jobset_control.proto
    cp ${pagesWire} report_pages.proto
    python -m grpc_tools.protoc -I . --python_out="$out" --grpc_python_out="$out" \
      jobset_control.proto report_pages.proto
    cp ${./evaluator-start.py} "$out/fixture.py"
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-evaluator-start";

  nodes.evaluator = {
    virtualisation.memorySize = 2048;
    virtualisation.additionalPaths = [
      originalConfig
      changedConfig
    ];
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.settings.experimental-features = [ "nix-command" ];
    networking.firewall.allowedTCPPorts = [ port ];
    systemd.services.hydra-evaluator-start-test = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment = {
        IETS_CACHE = "false";
        IETS_NIX_FALLBACK = "never";
        TMPDIR = runtime;
      };
      serviceConfig = {
        ExecStart = "${pkgs.lib.getExe leanPrograms.hydra-lean-evaluator} ${activeConfig} 0.0.0.0:${toString port}";
        Type = "exec";
      };
    };
  };

  nodes.controller.virtualisation.memorySize = 1024;

  testScript =
    { nodes, ... }:
    ''
      import shlex
      from datetime import timedelta

      start_all()
      timeout = timedelta(seconds=45)
      worker = "${nodes.evaluator.networking.primaryIPAddress}:${toString port}"
      unit = "${unit}"
      def invoke(phase):
          return controller.succeed(shlex.join([
              "${python}/bin/python", "${client}/fixture.py", worker, phase, "${jobset}", "${evaluator}",
          ]), timeout=timeout).strip()

      def assert_launches(count):
          actual = evaluator.succeed("${pkgs.coreutils}/bin/cat ${launches}", timeout=timeout).splitlines()
          assert actual == ["launched"] * count, actual

      def worker_pid():
          pid = evaluator.succeed(f"systemctl show --property=MainPID --value {unit}", timeout=timeout).strip()
          assert int(pid) > 0, pid
          return pid

      evaluator.wait_for_unit("nix-daemon.socket", timeout=timeout)
      evaluator.succeed("install -d ${state}/roots ${runtime} && mkfifo ${gate}", timeout=timeout)
      evaluator.succeed("ln -s ${originalConfig} ${activeConfig}", timeout=timeout)
      evaluator.succeed(f"systemctl start {unit}", timeout=timeout)
      evaluator.wait_for_open_port(${toString port}, timeout=timeout)

      with subtest("Start and exact replay share one open attempt with an early report"):
          original_pid = worker_pid()
          invoke("active")
          assert_launches(1)

      with subtest("Producer termination seals the same report stream"):
          release = shlex.quote('"evaluator start fixture released"')
          evaluator.succeed(f"printf '%s\\n' {release} > ${gate}", timeout=timeout)
          sealed = invoke("terminal")
          assert sealed
          assert_launches(1)

      with subtest("A restarted worker recovers the exact attempt and binds a new attributed operation"):
          evaluator.succeed(f"systemctl restart {unit}", timeout=timeout)
          evaluator.wait_for_open_port(${toString port}, timeout=timeout)
          assert worker_pid() != original_pid
          assert invoke("replay") == sealed
          assert_launches(3)

      with subtest("Across restart, exact operation retries replay and changed profiles or tokens conflict"):
          evaluator.succeed(f"systemctl stop {unit}", timeout=timeout)
          evaluator.succeed("ln -sfn ${changedConfig} ${activeConfig}", timeout=timeout)
          evaluator.succeed(f"systemctl start {unit}", timeout=timeout)
          evaluator.wait_for_open_port(${toString port}, timeout=timeout)
          invoke("reconfigured")
          assert_launches(3)
    '';
}
