{
  system,
  nixpkgs,
  web,
  leanPrograms,
  iets,
  nixWithGrpc,
  nixGrpcDaemon,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  state = "/var/lib/hydra-remote-jobset-test";
  runtime = "/run/hydra-remote-jobset-test";
  gate = "${runtime}/release.nix";
  inputRevision = "${runtime}/input-revision";
  dropBuildReply = "${runtime}/drop-build-reply";
  recordBuild = "${runtime}/record-build";
  buildInvocations = "${runtime}/build-invocations";
  discardedResult = "${runtime}/discarded-build.json";
  gatewaySettings = "${runtime}/gateway.json";
  project = "lean-remote";
  jobset = "durable";
  profile = "gated";
  storePort = 50051;
  evaluatorPort = 50060;
  gatewayPort = 8089;
  independentGatewayPort = 8090;
  independentProject = "independent";
  webPort = 3000;
  workerName = "realizer";
  fixtureKey = "hydra-remote-jobset-test";
  artifact = "remote-selected-output";
  originUri = "grpc://evaluator:${toString storePort}?insecure=1";
  workerUri = "grpc://${workerName}:${toString storePort}?insecure=1";
  nix = "${pkgs.nix}/bin/nix";
  nixStore = "${pkgs.nix}/bin/nix-store";
  grpcNix = "${nixWithGrpc}/bin/nix";

  gatewayNix = pkgs.writeShellScript "hydra-remote-jobset-nix" ''
    if test -e ${dropBuildReply} || test -e ${recordBuild}; then
      for arg in "$@"; do
        if test "$arg" = build; then
          printf '%s\n' "$$" >> ${buildInvocations}
          if test -e ${dropBuildReply}; then
            ${grpcNix} "$@" > ${discardedResult}."$$" || exit $?
            printf '%s\n' 'injected loss of a successful realization reply' >&2
            exit 1
          fi
          break
        fi
      done
    fi
    exec ${grpcNix} "$@"
  '';

  jobs = pkgs.writeText "hydra-remote-jobset.nix" ''
    { system, builder, evaluationGate, inputRevision }:
    let
      dependency = derivation {
        name = "hydra-remote-jobset-dependency";
        inherit system builder;
        allowSubstitutes = false;
        args = [ "-c" "printf '%s\\n' remote-input > \"$out\"" ];
      };
    in {
      ci = {
        job = derivation {
          name = "hydra-remote-jobset-output";
          inherit system builder;
          revision = builtins.readFile inputRevision;
          input = dependency.out;
          outputs = [ "out" "debug" ];
          allowSubstitutes = false;
          args = [ "-c" "
            printf '%s\\n' unselected > \"$out\"
            printf '%s:' ${artifact} > \"$debug\"
            IFS= read -r contents < \"$input\"
            printf '%s\\n' \"$contents\" >> \"$debug\"
          " ];
        };
        zzWait = assert import evaluationGate == "release"; { };
      };
    }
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
    "--argstr"
    "evaluationGate"
    gate
    "--argstr"
    "inputRevision"
    inputRevision
  ];

  evaluator = pkgs.writeShellScript "remote-jobset-iets" ''
    printf 'launched\n' >> ${state}/launches
    exec ${pkgs.lib.getExe iets} "$@"
  '';

  evaluatorConfig = pkgs.writeText "remote-jobset-evaluator.json" (
    builtins.toJSON {
      iets = toString evaluator;
      sqlite = "${pkgs.sqlite}/bin/sqlite3";
      journal = "${state}/reports.sqlite";
      profiles = [
        {
          key = profile;
          source = toString jobs;
          evaluationArgs = args;
        }
      ];
    }
  );

  webConfig =
    {
      evaluatorHost,
      projectName ? project,
      database ? "${state}/control.sqlite3",
    }:
    pkgs.writeText "hydra-remote-jobset-gateway.json" (
      builtins.toJSON {
        tools = {
          iets = pkgs.lib.getExe iets;
          nix = toString gatewayNix;
          nixStore = "${nixWithGrpc}/bin/nix-store";
          store = originUri;
          storeDir = "/nix/store";
        };
        workers = [
          {
            name = workerName;
            store = workerUri;
            systems = [ system ];
            slots = 2;
          }
        ];
        jobsets = [
          {
            project = projectName;
            name = jobset;
            source = toString jobs;
            evaluationArgs = args;
            selections = [
              {
                name = [
                  "ci"
                  "job"
                ];
                output = "debug";
              }
            ];
          }
        ];
        remote = {
          evaluator = {
            authority = "evaluator-fixture";
            host = evaluatorHost;
            port = evaluatorPort;
            iets = toString evaluator;
          };
          profiles = [
            {
              project = projectName;
              inherit jobset profile;
            }
          ];
          registry = {
            backend = "sqlite";
            inherit database;
            executable = "${pkgs.sqlite}/bin/sqlite3";
          };
          reservations = {
            pool = "gateway-realization";
            slots = 2;
          };
        };
      }
    );

  machine = {
    virtualisation = {
      memorySize = 2048;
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

  grpcStore = { config, ... }: {
    networking.firewall.allowedTCPPorts = [ storePort ];
    users.groups.hydra-grpc-fixture = { };
    users.users.hydra-grpc-fixture = {
      isSystemUser = true;
      group = "hydra-grpc-fixture";
    };
    systemd.services.hydra-test-grpc-store = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment.TMPDIR = "/var/cache/hydra-test-grpc-store";
      serviceConfig = {
        Type = "exec";
        User = "hydra-grpc-fixture";
        Group = "hydra-grpc-fixture";
        CacheDirectory = "hydra-test-grpc-store";
        ExecStart = "${pkgs.lib.getExe nixGrpcDaemon} --listen 0.0.0.0:${toString storePort} --advertise ${config.networking.hostName}:${toString storePort} --max-jobs 1";
      };
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-remote-jobset-gateway";

  nodes.evaluator = {
    imports = [
      machine
      grpcStore
    ];
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    networking.firewall.allowedTCPPorts = [ evaluatorPort ];
    systemd.services.hydra-test-evaluator = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment = {
        IETS_CACHE = "false";
        TMPDIR = runtime;
      };
      serviceConfig = {
        Type = "exec";
        ExecStart = "${pkgs.lib.getExe leanPrograms.hydra-lean-evaluator} ${evaluatorConfig} 0.0.0.0:${toString evaluatorPort}";
      };
    };
  };

  nodes.${workerName} = {
    imports = [
      machine
      grpcStore
    ];
    nix.extraOptions = "!include ${runtime}/store-trust.conf";
  };

  nodes.server = { nodes, ... }: {
    imports = [ machine ];
    systemd.services.hydra-test-web = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      preStart = ''
        if ! test -e ${gatewaySettings}; then
          install -m 0600 ${
            webConfig { evaluatorHost = nodes.evaluator.networking.primaryIPAddress; }
          } ${gatewaySettings}
        fi
      '';
      environment = {
        HYDRA_WEB_STATE_DIR = state;
        TMPDIR = runtime;
      };
      serviceConfig = {
        Type = "exec";
        ExecStart = "${web}/bin/hydra-web ${gatewaySettings} ${toString webPort} ${toString gatewayPort}";
      };
    };
    systemd.services.hydra-independent-gateway = {
      environment.TMPDIR = runtime;
      serviceConfig = {
        Type = "exec";
        ExecStart = "${pkgs.lib.getExe leanPrograms.hydra-web-gateway} ${
          webConfig {
            evaluatorHost = nodes.evaluator.networking.primaryIPAddress;
            projectName = independentProject;
            database = "${state}/independent.sqlite3";
          }
        } ${toString independentGatewayPort}";
      };
    };
  };

  testScript = ''
    import json
    import re
    import shlex
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=60)
    web = "http://127.0.0.1:${toString webPort}"
    gateway = "http://127.0.0.1:${toString gatewayPort}"
    independent_url = "http://127.0.0.1:${toString independentGatewayPort}/api/v1/jobsets/${independentProject}/${jobset}"
    route = "/jobset/${project}/${jobset}"
    curl = "${pkgs.curl}/bin/curl"
    jq = "${pkgs.jq}/bin/jq"
    web_service = "hydra-test-web.service"
    worker = ${workerName}

    def request(url, *args, accept="application/json"):
        return shlex.join([
            curl, "--fail-with-body", "--silent", "--show-error", "--max-time", "15",
            "--header", f"Accept: {accept}", *args, url,
        ])

    def browser_trigger(token):
        reply = server.succeed(request(
            web + route, "--header", f"Origin: {web}", "--referer", web + route,
            "--data-urlencode", f"triggerId={token}", "--output", "/dev/null",
            "--write-out", "%{http_code} %{redirect_url}", accept="text/html",
        ), timeout=timeout).strip()
        assert reply == f"303 {web}{route}", reply

    def gateway_trigger(token):
        return json.loads(server.succeed(request(
            gateway + "/api/v1/jobsets/${project}/${jobset}/trigger",
            "--header", "Content-Type: application/json",
            "--data", json.dumps({"force": False, "triggerId": token}),
        ), timeout=timeout))

    def send_trigger_without_reply(token):
        sender = """
    import http.client
    import sys
    from urllib.parse import urlencode

    token, web, route = sys.argv[1:]
    channel = http.client.HTTPConnection("127.0.0.1", ${toString webPort}, timeout=10)
    channel.request("POST", route, urlencode({"triggerId": token}), {
        "Content-Type": "application/x-www-form-urlencoded",
        "Accept": "text/html",
        "Origin": web,
        "Referer": web + route,
    })
    channel.close()
    """
        server.succeed(shlex.join(["${pkgs.python3}/bin/python3", "-c", sender, token, web, route]),
                       timeout=timeout)

    def detail():
        row = json.loads(server.succeed(request(web + route), timeout=timeout))
        assert (row["project"], row["name"]) == ("${project}", "${jobset}"), row
        return row["latest"]

    def wait_run(condition):
        server.wait_until_succeeds(
            request(web + route) + " | " + shlex.join([jq, "-e", condition]),
            timeout=timeout,
        )
        return detail()

    def invalid_paths(node, *paths):
        return node.succeed(shlex.join([
            "${nixStore}", "--store", "daemon", "--check-validity", "--print-invalid", "--", *paths,
        ]), timeout=timeout).splitlines()

    def start_web(command="start"):
        server.succeed(f"systemctl {command} {web_service}", timeout=timeout)
        server.wait_for_open_port(${toString gatewayPort}, addr="127.0.0.1", timeout=timeout)
        server.wait_for_open_port(${toString webPort}, addr="127.0.0.1", timeout=timeout)

    held_realizations_query = shlex.join([
        "${pkgs.sqlite.bin}/bin/sqlite3", "-batch", "-noheader", "-cmd", ".timeout 5000",
        "${state}/control.sqlite3", "SELECT count(*) FROM hydra_reserved_evidenced_grants WHERE slot_held = 1;",
    ])

    def held_realizations():
        return int(server.succeed(held_realizations_query, timeout=timeout).strip())

    for node in (evaluator, server, worker):
        node.wait_for_unit("nix-daemon.socket", timeout=timeout)
        node.succeed("install -d -m 0700 ${runtime} ${state}", timeout=timeout)

    evaluator.succeed("install -d -m 0700 ${state}/roots && mkfifo ${gate}", timeout=timeout)
    evaluator.succeed("printf first > ${inputRevision}", timeout=timeout)
    evaluator.succeed(
        "umask 077; ${nix} key generate-secret --key-name ${fixtureKey} > ${runtime}/signing-key",
        timeout=timeout,
    )
    public_key = evaluator.succeed(
        "${nix} key convert-secret-to-public < ${runtime}/signing-key", timeout=timeout,
    ).strip()
    evaluator.succeed(
        "${nix} --store daemon store sign --recursive --key-file ${runtime}/signing-key ${pkgs.bash}",
        timeout=timeout,
    )
    evaluator.succeed("unlink ${runtime}/signing-key", timeout=timeout)
    trust = shlex.quote("extra-trusted-public-keys = " + public_key)
    worker.succeed(
        f"printf '%s\\n' {trust} > ${runtime}/store-trust.conf && systemctl restart nix-daemon.service",
        timeout=timeout,
    )

    # The test network isolates the plaintext gRPC endpoints.
    for node, uri in ((evaluator, "${originUri}"), (worker, "${workerUri}")):
        node.succeed("systemctl start hydra-test-grpc-store.service", timeout=timeout)
        node.wait_for_open_port(${toString storePort}, timeout=timeout)
        server.succeed(shlex.join(["${grpcNix}", "store", "info", "--store", uri]), timeout=timeout)
    evaluator.succeed("systemctl start hydra-test-evaluator.service", timeout=timeout)
    evaluator.wait_for_open_port(${toString evaluatorPort}, timeout=timeout)
    start_web()

    with subtest("A trigger whose reply was lost realizes the selected output before remote discovery closes"):
        assert detail() is None
        html = server.succeed(request(web + route, accept="text/html"), timeout=timeout)
        field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', html)
        assert field is not None, html
        token = field[1]
        send_trigger_without_reply(token)
        observed = wait_run(
            '.latest.evaluation.status == "pending" and .latest.builds[0].status == "succeeded" '
            'and (.latest.builds[0].outputPath | type == "string")'
        )
        (build,) = observed["builds"]
        server.wait_until_succeeds(f'test "$({held_realizations_query})" = 0', timeout=timeout)
        assert build["selection"] == {"name": ["ci", "job"], "output": "debug"}, build
        assert build["worker"] == "${workerName}", build
        drv, output = build["derivationPath"], build["outputPath"]
        assert drv.endswith(".drv") and output.startswith("/nix/store/"), build
        assert invalid_paths(evaluator, drv, output) == [output]
        assert set(invalid_paths(server, drv, output)) == {drv, output}
        assert invalid_paths(worker, drv, output) == []
        contents = worker.succeed(shlex.join(["${pkgs.coreutils}/bin/cat", output]), timeout=timeout)
        assert contents == "${artifact}:remote-input\n", contents

    with subtest("Restart and replay the browser operation through the durable registry"):
        start_web("restart")
        pending = detail()
        assert pending["id"] == observed["id"], pending
        assert pending["evaluation"]["status"] == "pending", pending
        (recovered_build,) = pending["builds"]
        assert recovered_build["status"] == "succeeded", pending
        assert recovered_build["outputPath"] == output and recovered_build["worker"] == "${workerName}", pending
        assert recovered_build["publication"] is None, pending
        browser_trigger(token)
        status = gateway_trigger(token)
        assert isinstance(status.get("epoch"), str) and status["epoch"], status
        assert {k: v for k, v in status.items() if k != "epoch"} == {
            "accepted": True, "durable": True, "runId": observed["id"], "replayed": True,
        }, status
        release = shlex.quote('"release"')
        evaluator.succeed(f"printf '%s\\n' {release} > ${gate}", timeout=timeout)
        completed = wait_run('.latest.status == "succeeded"')
        assert completed["id"] == observed["id"], completed
        assert completed["evaluation"]["status"] == "succeeded", completed
        assert completed["builds"][0]["derivationPath"] == drv, completed
        launches = evaluator.succeed("${pkgs.coreutils}/bin/cat ${state}/launches", timeout=timeout)
        assert launches == "launched\n", launches

    with subtest("An independent registration with a colliding attempt cannot read the first operation"):
        server.succeed("systemctl start hydra-independent-gateway.service", timeout=timeout)
        server.wait_for_open_port(${toString independentGatewayPort}, addr="127.0.0.1", timeout=timeout)
        reply = json.loads(server.succeed(request(
            independent_url + "/trigger",
            "--header", "Content-Type: application/json",
            "--data", json.dumps({"force": False, "triggerId": token}),
        ), timeout=timeout))
        assert isinstance(reply.get("epoch"), str) and reply["epoch"], reply
        assert {k: v for k, v in reply.items() if k != "epoch"} == {
            "accepted": True, "durable": True, "runId": observed["id"], "replayed": False,
        }, reply
        collision = json.loads(server.succeed(request(independent_url), timeout=timeout))["jobset"]["latest"]
        assert collision["status"] == collision["evaluation"]["status"] == "pending", collision
        assert "wrongSource" in collision["evaluation"]["message"] and collision["builds"] == [], collision
        launches = evaluator.succeed("${pkgs.coreutils}/bin/cat ${state}/launches", timeout=timeout)
        assert launches == "launched\n", launches
        server.succeed("systemctl stop hydra-independent-gateway.service", timeout=timeout)

    with subtest("A lost successful realization reply leaves the durable assignment unsettled"):
        evaluator.succeed("printf second > ${inputRevision}", timeout=timeout)
        server.succeed("touch ${dropBuildReply}", timeout=timeout)
        html = server.succeed(request(web + route, accept="text/html"), timeout=timeout)
        field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', html)
        assert field is not None and field[1] != token, html
        second_token = field[1]
        browser_trigger(second_token)
        unresolved = wait_run(
            '.latest.builds[0].status == "pending" '
            'and (.latest.builds[0].message | contains("injected loss of a successful realization reply"))'
        )
        assert unresolved["id"] != completed["id"], unresolved
        (build,) = unresolved["builds"]
        assert build["derivationPath"] != drv, build
        read_invocations = "${pkgs.coreutils}/bin/cat ${buildInvocations}"
        (invocation,) = server.succeed(read_invocations, timeout=timeout).splitlines()
        read_result = shlex.join(["${pkgs.coreutils}/bin/cat", f"${discardedResult}.{invocation}"])
        recorded_result = json.loads(server.succeed(
            read_result, timeout=timeout,
        ))
        (recorded_build,) = recorded_result
        assert recorded_build["drvPath"] == build["derivationPath"], recorded_build
        second_output = recorded_build["outputs"]["debug"]
        assert second_output != output, recorded_build
        assert invalid_paths(worker, build["derivationPath"], second_output) == []

        evaluator.succeed(f"printf '%s\\n' {release} > ${gate}", timeout=timeout)
        wait_run('.latest.evaluation.status == "succeeded" and .latest.status == "pending"')
        start_web("restart")
        status = gateway_trigger(second_token)
        assert isinstance(status.get("epoch"), str) and status["epoch"], status
        assert {k: v for k, v in status.items() if k != "epoch"} == {
            "accepted": True, "durable": True, "runId": unresolved["id"], "replayed": True,
        }, status
        # A clear run diagnostic follows accounting for the sealed evaluation in the replacement.
        replay = wait_run(
            '.latest.evaluation.status == "succeeded" and .latest.status == "pending" '
            'and .latest.message == null and .latest.builds[0].status == "pending"'
        )
        assert replay["id"] == unresolved["id"], replay
        assert json.loads(server.succeed(read_result, timeout=timeout)) == recorded_result
        invocations = server.succeed(read_invocations, timeout=timeout).splitlines()
        assert invocations == [invocation], invocations
        assert held_realizations() == 1

    with subtest("A retained trigger resumes automatically when its evaluator returns"):
        server.succeed("unlink ${dropBuildReply}", timeout=timeout)
        # Put the stranded trigger beyond the first page of retained history.
        additional_runs = 6
        for index in range(additional_runs):
            history = gateway_trigger(f"history-{index}")
            assert history["durable"] and not history["replayed"], history
            wait_run(f'.latest.id == {history["runId"]} and .latest.builds[0].status == "succeeded"')
            evaluator.succeed(f"printf '%s\\n' {release} > ${gate}", timeout=timeout)
            wait_run(f'.latest.id == {history["runId"]} and .latest.status == "succeeded"')

        evaluator.succeed(
            "systemctl stop hydra-test-evaluator.service && printf third > ${inputRevision}", timeout=timeout,
        )
        reply = gateway_trigger("registered-during-outage")
        stranded_id = reply["runId"]
        assert isinstance(reply.get("epoch"), str) and reply["epoch"], reply
        assert {k: v for k, v in reply.items() if k != "epoch"} == {
            "accepted": True, "durable": True, "runId": stranded_id, "replayed": False,
        }, reply
        assert stranded_id > unresolved["id"] > completed["id"], reply
        stranded = f'.latest.id == {stranded_id} and .latest.evaluation.status == "pending" '
        waiting = stranded + 'and .latest.status == "pending" and (.latest.message | type == "string")'
        assert wait_run(waiting)["builds"] == []

        # Future registrations can use a different profile. The evaluator still offers the original one.
        replace = shlex.join([jq, '.remote.profiles[0].profile = "changed-profile"', "${gatewaySettings}"])
        server.succeed(f"{replace} > ${gatewaySettings}.new && mv ${gatewaySettings}.new ${gatewaySettings}",
                       timeout=timeout)
        start_web("restart")
        assert wait_run(waiting)["builds"] == []
        evaluator.succeed("systemctl start hydra-test-evaluator.service", timeout=timeout)
        evaluator.wait_for_open_port(${toString evaluatorPort}, timeout=timeout)

        early = wait_run(stranded + 'and .latest.builds[0].status == "succeeded"')
        (recovered_build,) = early["builds"]
        assert recovered_build["derivationPath"] not in (drv, build["derivationPath"]), recovered_build
        evaluator.succeed(f"printf '%s\\n' {release} > ${gate}", timeout=timeout)
        assert wait_run('.latest.status == "succeeded"')["id"] == stranded_id
        launches = evaluator.succeed("${pkgs.coreutils}/bin/cat ${state}/launches", timeout=timeout)
        assert launches.splitlines() == ["launched"] * (additional_runs + 3), launches

    with subtest("A contradiction in the first page preserves its earlier confirmed dispatch"):
        evaluator.succeed("systemctl stop hydra-test-evaluator.service", timeout=timeout)
        restore = shlex.join([jq, '.remote.profiles[0].profile = "${profile}"', "${gatewaySettings}"])
        server.succeed(f"{restore} > ${gatewaySettings}.new && mv ${gatewaySettings}.new ${gatewaySettings}",
                       timeout=timeout)
        start_web("restart")
        server.succeed("touch ${recordBuild}", timeout=timeout)
        invocations_before = server.succeed(read_invocations, timeout=timeout).splitlines()
        contradiction_token = "contradictory-first-page"
        registration = gateway_trigger(contradiction_token)
        run = registration["runId"]
        assert registration["durable"] and not registration["replayed"], registration

        # Reuse the earlier genuine Iets derivation, and seed both reports before the evaluator can serve this run.
        sqlite = "${pkgs.sqlite.bin}/bin/sqlite3"
        binding = server.succeed(shlex.join([
            sqlite, "-batch", "-noheader", "-cmd", ".timeout 5000", "${state}/control.sqlite3",
            f"SELECT CAST(binding AS TEXT) FROM hydra_jobset_runs WHERE invocation = {run};",
        ]), timeout=timeout).strip()
        positive = evaluator.succeed(shlex.join([
            sqlite, "-batch", "-noheader", "${state}/reports.sqlite",
            f"SELECT CAST(report AS TEXT) FROM hydra_eval_reports WHERE invocation = '{observed['id']}' AND ordinal = '0';",
        ]), timeout=timeout).strip()
        assert json.loads(positive)["drvPath"] == drv, positive
        evaluator.succeed(shlex.join([
            "${pkgs.lib.getExe leanPrograms.hydra-check-suite}", "evaluator-journal", "seed-contradiction", sqlite,
            "${state}/reports.sqlite", str(run), binding, positive,
        ]), timeout=timeout)
        evaluator.succeed("systemctl start hydra-test-evaluator.service", timeout=timeout)
        evaluator.wait_for_open_port(${toString evaluatorPort}, timeout=timeout)

        rejected = (
            f'.latest.id == {run} and .latest.evaluation.status == "succeeded" and .latest.status == "failed" '
            'and (.latest.message | contains("Conflicting evaluation report at ordinal 1")) '
            'and (.latest.builds | length) == 1 and .latest.builds[0].status == "succeeded"'
        )
        completed_prefix = wait_run(rejected)
        assert completed_prefix["builds"][0]["derivationPath"] == drv, completed_prefix
        assert completed_prefix["builds"][0]["outputPath"] == output, completed_prefix
        invocations_after = server.succeed(read_invocations, timeout=timeout).splitlines()
        assert invocations_after[:-1] == invocations_before, invocations_after
        assert len(invocations_after) == len(invocations_before) + 1, invocations_after
        start_web("restart")
        assert gateway_trigger(contradiction_token)["replayed"]
        wait_run(rejected)
        assert server.succeed(read_invocations, timeout=timeout).splitlines() == invocations_after
  '';
}
