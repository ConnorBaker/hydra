{
  system,
  nixpkgs,
  web,
  leanRuntime,
  iets,
  nixWithGrpc,
  nixGrpcDaemon,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  state = "/var/lib/hydra-remote-jobset-test";
  runtime = "/run/hydra-remote-jobset-test";
  gate = "${runtime}/release.nix";
  project = "lean-remote";
  jobset = "durable";
  profile = "gated";
  storePort = 50051;
  evaluatorPort = 50060;
  gatewayPort = 8089;
  webPort = 3000;
  workerName = "realizer";
  fixtureKey = "hydra-remote-jobset-test";
  artifact = "remote-selected-output";
  originUri = "grpc://evaluator:${toString storePort}?insecure=1";
  workerUri = "grpc://${workerName}:${toString storePort}?insecure=1";
  nix = "${pkgs.nix}/bin/nix";
  nixStore = "${pkgs.nix}/bin/nix-store";
  grpcNix = "${nixWithGrpc}/bin/nix";

  jobs = pkgs.writeText "hydra-remote-jobset.nix" ''
    { system, builder, evaluationGate }:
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
    evaluatorHost:
    pkgs.writeText "hydra-remote-jobset-gateway.json" (
      builtins.toJSON {
        tools = {
          iets = pkgs.lib.getExe iets;
          nix = grpcNix;
          nixStore = "${nixWithGrpc}/bin/nix-store";
          store = originUri;
          storeDir = "/nix/store";
        };
        workers = [
          {
            name = workerName;
            store = workerUri;
            systems = [ system ];
            slots = 1;
          }
        ];
        jobsets = [
          {
            inherit project;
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
          profiles = [ { inherit project jobset profile; } ];
          registry = {
            backend = "sqlite";
            database = "${state}/control.sqlite3";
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
        ExecStart = "${leanRuntime}/bin/hydra-evaluator ${evaluatorConfig} 0.0.0.0:${toString evaluatorPort}";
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
      environment = {
        HYDRA_WEB_STATE_DIR = state;
        TMPDIR = runtime;
      };
      serviceConfig = {
        Type = "exec";
        ExecStart = "${web}/bin/hydra-web ${webConfig nodes.evaluator.networking.primaryIPAddress} ${toString webPort} ${toString gatewayPort}";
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

    for node in (evaluator, server, worker):
        node.wait_for_unit("nix-daemon.socket", timeout=timeout)
        node.succeed("install -d -m 0700 ${runtime} ${state}", timeout=timeout)

    evaluator.succeed("install -d -m 0700 ${state}/roots && mkfifo ${gate}", timeout=timeout)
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
        assert pending["builds"][0]["status"] == "succeeded", pending
        browser_trigger(token)
        status = json.loads(server.succeed(request(
            gateway + "/api/v1/jobsets/${project}/${jobset}/trigger",
            "--header", "Content-Type: application/json",
            "--data", json.dumps({"force": False, "triggerId": token}),
        ), timeout=timeout))
        assert status == {"accepted": True, "durable": True, "runId": observed["id"], "replayed": True}, status
        release = shlex.quote('"release"')
        evaluator.succeed(f"printf '%s\\n' {release} > ${gate}", timeout=timeout)
        completed = wait_run('.latest.status == "succeeded"')
        assert completed["id"] == observed["id"], completed
        assert completed["evaluation"]["status"] == "succeeded", completed
        assert completed["builds"][0]["derivationPath"] == drv, completed
        launches = evaluator.succeed("${pkgs.coreutils}/bin/cat ${state}/launches", timeout=timeout)
        assert launches == "launched\n", launches
  '';
}
