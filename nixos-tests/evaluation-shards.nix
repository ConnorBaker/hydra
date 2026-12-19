{
  system,
  nixpkgs,
  iets,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  name = "hydra-evaluation-shards";
  state = "/var/lib/${name}";
  activeConfig = "${state}/config.json";
  gate = "${state}/release.nix";
  port = 50060;
  evaluator = pkgs.lib.getExe leanPrograms.hydra-lean-evaluator;
  ietsBin = pkgs.lib.getExe iets;
  nix = "${pkgs.nix}/bin/nix";
  nixStore = "${pkgs.nix}/bin/nix-store";
  jobs = pkgs.writeText "hydra-evaluation-shards.nix" ''
    { system, builder, releaseGate }:
    let
      job = label: derivation {
        name = "hydra-evaluation-shard-" + label;
        inherit system builder label;
        outputs = [ "out" "debug" ];
        allowSubstitutes = false;
        args = [ "-c" "printf '%s\\n' \"$label\" > \"$out\"; printf '%s\\n' \"debug:$label\" > \"$debug\"" ];
      };
    in {
      left = {
        job = job "left";
        rejected = throw "intentional evaluation shard diagnostic";
      };
      right = {
        job = job "right";
        zzWait = assert import releaseGate == "release"; { };
      };
    }
  '';
  nativeJobs = pkgs.writeText "hydra-native-evaluation-shards.nix" ''
    let
      job = label: derivation {
        name = "hydra-native-evaluation-shard-" + label;
        system = "${system}";
        builder = "/bin/sh";
        outputs = [ "out" "debug" ];
      };
    in
    assert builtins.getEnv "HYDRA_SHARD_FIXTURE_IMPURE" == "";
    {
      left.job = job "left";
      right.job = job "right";
    }
  '';
  nativeDriver = pkgs.writeText "hydra-evaluation-shard-driver.lean" (
    builtins.readFile ./EvaluationShardDriver.lean
  );

  evaluationArgs = [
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
    "--argstr"
    "releaseGate"
    gate
  ];
  profile = key: extra: {
    inherit key;
    source = toString jobs;
    evaluationArgs = evaluationArgs ++ extra;
  };
  chunk = index: [
    "--chunks"
    "2"
    "--chunk"
    index
    "--chunk-depth"
    "1"
  ];
  profiles = {
    left = profile "left" (chunk "0");
    right = profile "right" (chunk "1");
    whole = profile "whole" [ ];
  };
  config =
    side: configuredProfiles:
    pkgs.writeText "${name}-${side}.json" (
      builtins.toJSON {
        iets = ietsBin;
        sqlite = "${pkgs.sqlite}/bin/sqlite3";
        journal = "${state}/reports.sqlite";
        profiles = configuredProfiles;
      }
    );

  leftConfig = config "left" [
    profiles.left
    profiles.whole
  ];
  rightConfig = config "right" [ profiles.right ];

  python = pkgs.python3.withPackages (ps: [
    ps.grpcio
    ps.protobuf
  ]);
  generator = pkgs.python3.withPackages (ps: [ ps.grpcio-tools ]);
  clientSource = pkgs.writeText "evaluation-shards-client.py" ''
    import json
    import sys
    import time

    import grpc

    import jobset_control_pb2 as start_wire
    import report_pages_pb2 as page_wire
    from jobset_control_pb2_grpc import JobsetEvaluationStub
    from report_pages_pb2_grpc import ReportPagesStub

    PROFILES = ${builtins.toJSON profiles}
    INVOCATION = "42"
    TIMEOUT = 5
    LEFT_JOB = ("left", "job")
    LEFT_ERROR = ("left", "rejected")
    RIGHT_JOB = ("right", "job")

    def binding(profile):
        config = PROFILES[profile]
        return {
            "profile": profile,
            "source": config["source"],
            "evaluationArgs": config["evaluationArgs"],
            "executable": "${ietsBin}",
        }

    def start(channel, number, profile, code):
        expected = json.dumps(binding(profile), sort_keys=True, separators=(",", ":")).encode()
        reply = JobsetEvaluationStub(channel).Start(start_wire.StartRequest(
            invocation=INVOCATION, attempt=number, profile=profile, expected_binding=expected,
        ), timeout=TIMEOUT)
        assert (reply.invocation, reply.attempt, reply.profile, reply.admission) == (
            INVOCATION, number, profile, code,
        ), reply

    def read(channel, number, profile):
        reply = ReportPagesStub(channel).ReadPage(page_wire.PageRequest(
            invocation=INVOCATION, attempt=number, start="0", limit=16,
        ), timeout=TIMEOUT)
        assert (reply.invocation, reply.attempt, reply.start, reply.disposition) == (
            INVOCATION, number, "0", page_wire.PAGE,
        ), reply
        assert json.loads(reply.source) == binding(profile), reply
        entries = list(reply.reports.entries)
        assert [entry.ordinal for entry in entries] == [str(i) for i in range(len(entries))], reply
        return reply, [json.loads(entry.payload) for entry in entries]

    def await_reports(channel, number, profile, *, sealed):
        deadline = time.monotonic() + 20
        observed = None
        while time.monotonic() < deadline:
            observed, reports = read(channel, number, profile)
            if observed.HasField("terminal"):
                assert sealed and json.loads(observed.terminal.outcome) == "completed", observed
                assert int(observed.terminal.report_count) == len(reports), observed
                return observed, reports
            if reports and not sealed:
                return observed, reports
            time.sleep(0.1)
        raise AssertionError(f"expected {profile} reports: {observed}")

    def by_name(reports):
        named = {}
        for report in reports:
            name = tuple(report["attrPath"])
            assert name not in named, report
            stats = report["stats"]
            for measure in ("wallMs", "allocBytes"):
                assert type(stats[measure]) is int and stats[measure] >= 0, report
            if "error" in report:
                assert name == LEFT_ERROR and report["fatal"] is False, report
                assert "intentional evaluation shard diagnostic" in report["error"], report
                named[name] = {"error": "intentional evaluation shard diagnostic", "fatal": False}
            else:
                assert report["system"] == "${system}", report
                assert report["drvPath"].startswith("/nix/store/") and report["drvPath"].endswith(".drv"), report
                assert set(report["outputs"]) == {"out", "debug"}, report
                assert all(path.startswith("/nix/store/") for path in report["outputs"].values()), report
                named[name] = {key: report[key] for key in ("drvPath", "outputs", "system")}
        return named

    def main():
        phase, left_endpoint, right_endpoint = sys.argv[1:]
        with grpc.insecure_channel(left_endpoint) as left, grpc.insecure_channel(right_endpoint) as right:
            for channel in (left, right):
                grpc.channel_ready_future(channel).result(timeout=TIMEOUT)
            if phase == "start":
                start(right, "2", "right", start_wire.ADMITTED)
                start(left, "1", "left", start_wire.ADMITTED)
                _, left_reports = await_reports(left, "1", "left", sealed=True)
                observed, right_reports = await_reports(right, "2", "right", sealed=False)
                left_named, right_named = by_name(left_reports), by_name(right_reports)
                assert set(left_named) == {LEFT_JOB, LEFT_ERROR}, left_named
                assert set(right_named) == {RIGHT_JOB}, right_named
                print(json.dumps({
                    "left": left_named[LEFT_JOB], "right": right_named[RIGHT_JOB],
                    "prefix": observed.SerializeToString(deterministic=True).hex(),
                }))
            elif phase == "replay":
                start(right, "2", "right", start_wire.EXISTING)
                observed, reports = read(right, "2", "right")
                assert not observed.HasField("terminal") and set(by_name(reports)) == {RIGHT_JOB}, observed
                print(observed.SerializeToString(deterministic=True).hex())
            elif phase == "compare":
                start(right, "3", "right", start_wire.ADMITTED)
                start(left, "4", "whole", start_wire.ADMITTED)
                _, left_reports = await_reports(left, "1", "left", sealed=True)
                _, right_reports = await_reports(right, "3", "right", sealed=True)
                _, whole_reports = await_reports(left, "4", "whole", sealed=True)
                assert set(by_name(left_reports)) == {LEFT_JOB, LEFT_ERROR}, left_reports
                assert set(by_name(right_reports)) == {RIGHT_JOB}, right_reports
                union = by_name(left_reports + right_reports)
                assert union == by_name(whole_reports), (union, whole_reports)
                abandoned, reports = read(right, "2", "right")
                assert not abandoned.HasField("terminal") and by_name(reports) == by_name(right_reports), abandoned
            elif phase in ("paired", "retained", "replace"):
                number = "8" if phase == "replace" else "6"
                if phase == "paired":
                    start(left, "5", "left", start_wire.ADMITTED)
                    start(left, "7", "whole", start_wire.ADMITTED)
                start(right, number, "right", start_wire.EXISTING if phase == "retained" else start_wire.ADMITTED)
                _, left_reports = await_reports(left, "5", "left", sealed=True)
                observed, right_reports = await_reports(right, number, "right", sealed=True)
                _, whole_reports = await_reports(left, "7", "whole", sealed=True)
                assert set(by_name(left_reports)) == {LEFT_JOB, LEFT_ERROR}, left_reports
                assert set(by_name(right_reports)) == {RIGHT_JOB}, right_reports
                union = by_name(left_reports + right_reports)
                assert union == by_name(whole_reports), (union, whole_reports)
                def encode(value):
                    return json.dumps(value, sort_keys=True, separators=(",", ":"))
                print(json.dumps({
                    "page": observed.SerializeToString(deterministic=True).hex(),
                    "evidence": {
                        "input": encode(binding("whole")),
                        "left": encode(union[LEFT_JOB]),
                        "leftOrdinal": next(i for i, row in enumerate(left_reports) if tuple(row["attrPath"]) == LEFT_JOB),
                        "diagnostic": encode(union[LEFT_ERROR]),
                        "right": encode(union[RIGHT_JOB]),
                    },
                }))
            elif phase == "lost":
                reply = ReportPagesStub(right).ReadPage(page_wire.PageRequest(
                    invocation=INVOCATION, attempt="6", start="0", limit=16,
                ), timeout=TIMEOUT)
                assert reply == page_wire.PageReply(
                    invocation=INVOCATION, attempt="6", start="0", disposition=page_wire.UNKNOWN,
                ), reply
                await_reports(left, "5", "left", sealed=True)
            else:
                raise AssertionError(f"unknown test phase: {phase}")

    main()
  '';
  controlWire = ../packages/compute/evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/jobset_control.proto;
  pagesWire = ../packages/compute/evaluation/implementations/grpc/HydraEvaluationRpc/Grpc/report_pages.proto;
  client = pkgs.runCommand "hydra-evaluation-shards-client" { nativeBuildInputs = [ generator ]; } ''
    mkdir -p "$out"
    cp ${controlWire} jobset_control.proto
    cp ${pagesWire} report_pages.proto
    python -m grpc_tools.protoc -I . --python_out="$out" --grpc_python_out="$out" \
      jobset_control.proto report_pages.proto
    cp ${clientSource} "$out/client.py"
  '';
  machine = configFile: {
    virtualisation = {
      memorySize = 2048;
      writableStore = true;
      additionalPaths = [
        jobs
        nativeJobs
        configFile
        pkgs.bash
      ];
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      substitute = false;
    };
    networking.firewall.allowedTCPPorts = [ port ];
    systemd.services.hydra-evaluation-shards = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment = {
        NIX_CONFIG = "pure-eval = false";
        HYDRA_SHARD_FIXTURE_IMPURE = "visible in impure mode";
        IETS_CACHE = "false";
        IETS_NIX_FALLBACK = "never";
        TMPDIR = state;
      };
      serviceConfig = {
        ExecStart = "${evaluator} ${activeConfig} 0.0.0.0:${toString port}";
        StateDirectory = name;
        Type = "exec";
      };
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;
  nodes.left = {
    imports = [ (machine leftConfig) ];
    virtualisation.additionalPaths = [
      python
      client
      leanPrograms.hydra-lean
      nativeDriver
    ];
  };
  nodes.right = machine rightConfig;

  testScript = { nodes, ... }: ''
    import json
    import shlex
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=45)
    unit = "${name}.service"
    port = ${toString port}
    left_host = "${nodes.left.networking.primaryIPAddress}"
    right_host = "${nodes.right.networking.primaryIPAddress}"
    gate = shlex.quote("${gate}")
    release = shlex.quote('"release"')

    def client(phase):
        return left.succeed(shlex.join([
            "${python}/bin/python", "${client}/client.py", phase, f"{left_host}:{port}", f"{right_host}:{port}",
        ]), timeout=timeout).strip()

    def check_origin(owner, peer, drv_path):
        verify = shlex.join(["${nixStore}", "--store", "daemon", "--check-validity", "--", drv_path])
        owner.succeed(verify, timeout=timeout)
        peer.fail(verify, timeout=timeout)

    def lean_driver(*args):
        cmd = [
            "env", "TMPDIR=${state}", "${pkgs.lib.getExe leanPrograms.hydra-lean}", "--run", "${nativeDriver}", *args,
        ]
        return json.loads(left.succeed(shlex.join(cmd), timeout=timeout))

    def native(phase, *args):
        return lean_driver(phase, "${nativeJobs}", "${ietsBin}", *args)

    def checkpoint(phase, evidence):
        assert lean_driver("checkpoint", phase, "${pkgs.sqlite}/bin/sqlite3", "${state}/authority.sqlite",
                      json.dumps(evidence)) is True

    left.succeed("install -d ${state}")
    native_profiles = native("profiles")
    for node, side, path in [(left, "left", "${leftConfig}"), (right, "right", "${rightConfig}")]:
        node.wait_for_unit("nix-daemon.socket", timeout=timeout)
        node.succeed("install -d ${state}/roots && mkfifo ${gate}")
        config = json.loads(node.succeed(shlex.join(["cat", path])))
        config["profiles"].append(native_profiles[side])
        config_json = shlex.quote(json.dumps(config))
        node.succeed(f"printf '%s\\n' {config_json} > ${activeConfig}")
        node.succeed("systemctl start " + unit)
        node.wait_for_open_port(port, timeout=timeout)

    with subtest("Independent stores retain disjoint discoveries while one shard remains open"):
        first = json.loads(client("start"))
        for owner, peer, report in [(left, right, first["left"]), (right, left, first["right"])]:
            check_origin(owner, peer, report["drvPath"])
        left_job = first["left"]
        left.succeed(shlex.join([
            "${nix}", "build", "--no-link", "--offline", left_job["drvPath"] + "^debug",
        ]), timeout=timeout)
        assert left.succeed(shlex.join(["cat", left_job["outputs"]["debug"]])).strip() == "debug:left"
        right.fail(shlex.join(["test", "-e", left_job["outputs"]["debug"]]))
        assert client("replay") == first["prefix"]

    with subtest("A lost evaluator preserves reports and exact retries leave the attempt incomplete"):
        right.succeed(f"systemctl kill --kill-whom=all --signal=SIGKILL {unit}")
        right.wait_until_succeeds(f"systemctl is-failed --quiet {unit}", timeout=timeout)
        right.succeed("systemctl start " + unit)
        right.wait_for_open_port(port, timeout=timeout)
        assert client("replay") == first["prefix"]

    with subtest("Fresh authorization completes the partition and matches the whole evaluation"):
        for node in [left, right]:
            node.succeed(f"rm {gate} && printf '%s\\n' {release} > {gate}")
        client("compare")

    # Keep the release file unchanged across this entire comparison.
    with subtest("Delegate the right subtree and retain both first citations before settlement"):
        paired = json.loads(client("paired"))
        checkpoint("seed", paired["evidence"])

    with subtest("Reboot with the producer disk retained and recover the exact sealed page"):
        boot_id = "cat /proc/sys/kernel/random/boot_id"
        before = right.succeed(boot_id)
        right.shutdown()
        right.start()
        right.wait_for_unit("nix-daemon.socket", timeout=timeout)
        assert right.succeed(boot_id) != before
        right.succeed("systemctl start " + unit)
        right.wait_for_open_port(port, timeout=timeout)
        assert json.loads(client("retained")) == paired
        checkpoint("pending", paired["evidence"])

    with subtest("Losing just the producer journal leaves the right obligation open"):
        right.succeed("systemctl stop " + unit)
        right.succeed("test -s ${state}/reports.sqlite && rm -f ${state}/reports.sqlite ${state}/reports.sqlite-*")
        right.succeed("systemctl start " + unit)
        right.wait_for_open_port(port, timeout=timeout)
        client("lost")
        checkpoint("pending", paired["evidence"])

    with subtest("A fresh right attempt agrees with the whole run and preserves the first citation"):
        replacement = json.loads(client("replace"))
        assert replacement["evidence"] == paired["evidence"]
        client("lost")
        checkpoint("finish", replacement["evidence"])
        checkpoint("recover", paired["evidence"])

    with subtest("The native Lean driver collects sealed shards and rejects changed attribution"):
        reports = native("drive", left_host, right_host, str(port))
        check_origin(left, right, reports["left"])
        check_origin(right, left, reports["right"])
  '';
}
