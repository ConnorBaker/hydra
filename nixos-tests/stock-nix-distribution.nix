{
  system,
  nixpkgs,
  web,
  localHydra,
  evaluator,
  worker,
  delivery ? null,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  postgres = pkgs.postgresql;
  name = if delivery == null then "hydra-stock-nix-distribution" else "hydra-stock-nix-delivery";
  state = "/var/lib/${name}";
  database = "hydra_stock_distribution";
  cacheKeyName = "hydra-stock-distribution-fixture";
  evaluatorPort = 25060;
  workerPort = 25070;
  cachePort = 25080;
  relayPort = 25081;
  pgService = pkgs.writeText "hydra-stock-distribution.pg_service.conf" ''
    [${database}]
    host=controller
    dbname=${database}
    user=${database}
  '';
  jobs = pkgs.writeText "hydra-stock-distribution-jobs.nix" ''
    let input = builtins.toFile "hydra-stock-cache-input" "stock HTTP cache dependency\n";
    in {
      ci.job = derivation {
        name = "hydra-stock-http-artifact";
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        inherit input;
        allowSubstitutes = false;
        args = [ "-c" "IFS= read -r value < \"$input\"; printf '%s\\n' \"$value\" > \"$out\"" ];
      };
    }
  '';
  ordinaryClosure = pkgs.closureInfo {
    rootPaths = [
      localHydra
      web
      evaluator
      worker
    ];
  };
  cacheService.serviceConfig = {
    Type = "exec";
    ExecStart = "${lib.getExe pkgs.python3} -m http.server --bind 0.0.0.0 --directory ${state}/cache ${toString cachePort}";
  };
  stockNix = {
    virtualisation = {
      writableStore = true;
      memorySize = 2048;
      additionalPaths = [ pkgs.bash ];
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      require-sigs = true;
      sandbox = true;
      sandbox-build-dir = "/build";
      substitute = false;
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;

  nodes = {
    controller = {
      imports = [ stockNix ];
      networking.firewall.allowedTCPPorts = [ 5432 ];
      services.postgresql = {
        enable = true;
        enableTCPIP = true;
        package = postgres;
        ensureDatabases = [ database ];
        ensureUsers = [
          {
            name = database;
            ensureDBOwnership = true;
          }
        ];
        authentication = lib.mkForce ''
          local all all peer
          host ${database} ${database} samenet trust
        '';
      };
      systemd.services.hydra-stock-controller = {
        after = [
          "nix-daemon.socket"
          "postgresql-setup.service"
        ];
        serviceConfig = {
          Type = "exec";
          ExecStart = "${lib.getExe localHydra} ${state}/deployment.json";
        };
      };
    };
    evaluator = {
      imports = [ stockNix ];
      networking.firewall.allowedTCPPorts = [
        evaluatorPort
        cachePort
      ];
      systemd.services.hydra-stock-evaluator = {
        after = [ "nix-daemon.socket" ];
        environment.IETS_CACHE = "false";
        serviceConfig = {
          Type = "exec";
          ExecStart = "${lib.getExe evaluator} ${state}/evaluator.json 0.0.0.0:${toString evaluatorPort}";
        };
      };
      systemd.services.hydra-stock-cache = cacheService;
    };
    worker = {
      imports = [ stockNix ];
      networking.firewall.allowedTCPPorts = [
        workerPort
        cachePort
      ]
      ++ lib.optional (delivery != null) relayPort;
      systemd.services.hydra-stock-cache =
        if delivery == null then
          cacheService
        else
          {
            serviceConfig = {
              Type = "exec";
              ExecStart = "${lib.getExe pkgs.python3} ${./stock-nix-delivery.py} cache ${state} ${toString cachePort}";
            };
          };
      systemd.services.hydra-stock-worker = {
        after = [ "nix-daemon.socket" ];
        serviceConfig = {
          Type = "exec";
          ExecStart = "${lib.getExe worker} ${state}/worker.json 0.0.0.0:${toString workerPort}";
        };
      };
    };
  };

  testScript = ''
    import ipaddress
    import json
    import re
    import shlex
    from datetime import timedelta

    timeout = timedelta(seconds=90)
    state = "${state}"
    nix = "${pkgs.nix}/bin/nix"
    nix_store = "${pkgs.nix}/bin/nix-store"
    target = {"service": "${database}", "serviceFile": "${pgService}"}
    quota = {"pool": "stock-realization", "slots": 1}
    producer_args = ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]

    def protected_file(machine, name, value):
        machine.succeed(
            "umask 077; " + shlex.join(["${lib.getExe' pkgs.coreutils "printf"}", "%s", json.dumps(value)])
            + f" > {state}/{name}",
        )

    def store_invalid(machine, *paths):
        return set(machine.succeed(shlex.join([
            nix_store, "--store", "local", "--check-validity", "--print-invalid", "--", *paths,
        ])).splitlines())

    def serve_cache(machine, host, path, *options):
        private_key = f"{state}/cache.key"
        machine.succeed(f"umask 077; {nix} key generate-secret --key-name {host}-${cacheKeyName} > {private_key}")
        public_key = machine.succeed(f"{nix} key convert-secret-to-public < {private_key}").strip()
        machine.succeed(shlex.join([
            nix, "copy", *options, "--from", "daemon",
            "--to", f"file://{state}/cache?secret-key={private_key}", path,
        ]))
        machine.succeed(f"grep -q '^Sig: {host}-${cacheKeyName}:' {state}/cache/*.narinfo")
        machine.succeed("systemctl start hydra-stock-cache.service")
        return f"http://{host}:${toString cachePort}", public_key

    def wait_for_cache(machine, cache):
        machine.wait_until_succeeds(shlex.join([
            "${lib.getExe pkgs.curl}", "--fail", "--silent", f"{cache}/nix-cache-info",
        ]), timeout=timeout)

    def address(host):
        result = controller.succeed(shlex.join(["getent", "ahostsv4", host])).split()[0]
        return str(ipaddress.IPv4Address(result))

    def probe(host, port):
        controller.wait_until_succeeds(shlex.join([
            "${lib.getExe pkgs.grpc-health-probe}", f"-addr={host}:{port}",
        ]), timeout=timeout)

    start_all()
    for node in (controller, evaluator, worker):
        node.wait_for_unit("nix-daemon.socket", timeout=timeout)
        node.succeed(f"install -d -m 0700 {state}")
    controller.wait_for_unit("postgresql-setup.service", timeout=timeout)

    with subtest("ordinary web, evaluator, worker, and bundle closures use stock Nix"):
        closure = controller.succeed("cat ${ordinaryClosure}/store-paths")
        assert "${pkgs.nix}" in closure.splitlines()
        assert not re.search(r"-(?:nix-grpc-store|nix-with-grpc-store)(?:-|$)", closure, re.MULTILINE), closure

    with subtest("stock Nix stages a signed dependency closure into the initially cold worker"):
        drv = evaluator.succeed(
            "${pkgs.nix}/bin/nix-instantiate --store daemon ${jobs} -A ci.job",
        ).strip()
        (output,) = evaluator.succeed(shlex.join([
            nix_store, "--store", "local", "--query", "--outputs", drv,
        ])).splitlines()
        refs = evaluator.succeed(shlex.join([
            nix_store, "--store", "local", "--query", "--references", drv,
        ])).splitlines()
        (dependency,) = [path for path in refs if path.endswith("-hydra-stock-cache-input")]
        assert store_invalid(evaluator, drv, dependency, output) == {output}
        assert store_invalid(worker, drv, dependency, output) == {drv, dependency, output}
        assert store_invalid(controller, drv, dependency, output) == {drv, dependency, output}

        cache, public_key = serve_cache(evaluator, "evaluator", drv, "--derivation")
        wait_for_cache(worker, cache)
        worker.succeed(shlex.join([
            nix, "copy", "--derivation", "--from", cache, "--to", "local",
            "--option", "extra-trusted-public-keys", public_key, drv,
        ]))
        assert store_invalid(worker, drv, dependency, output) == {output}

    with subtest("a browser trigger uses the separate native evaluator and realization worker"):
        evaluator_address = address("evaluator")
        worker_address = address("worker")
        assert evaluator_address != worker_address
        profile = {
            "key": "stock-cache-artifact", "derivationPath": drv, "outputName": "out",
            "outputPath": output, "originStore": "local", "targetStore": "local",
        }
        protected_file(evaluator, "evaluator.json", {
            "journal": f"{state}/evaluator.sqlite",
            "profiles": [{"key": "stock-cache-jobset", "source": "${jobs}", "evaluationArgs": producer_args}],
        })
        protected_file(worker, "worker.json", {
            "ledger": quota | {"backend": "postgres", "postgres": target, "durableLaunches": True},
            "managedNix": {"directory": f"{state}/execution"}, "profiles": [profile],
        })
        protected_file(controller, "gateway.json", {
            "tools": {"store": "local"},
            "jobsets": [{
                "project": "stock", "name": "fixture", "source": "${jobs}",
                "evaluationArgs": producer_args, "selections": [{"name": ["ci", "job"], "output": "out"}],
            }],
            "remote": {
                "evaluator": {"authority": "stock-evaluator", "host": evaluator_address, "port": ${toString evaluatorPort}},
                "profiles": [{"project": "stock", "jobset": "fixture", "profile": "stock-cache-jobset"}],
                "registry": {"backend": "postgres", "postgres": target},
                "reservations": quota,
                "realizationWorker": {"name": "stock-worker", "host": worker_address, "port": ${toString workerPort},
                                      "profiles": [profile]},
            },
        })
        protected_file(controller, "deployment.json", {
            "stateDirectory": ".", "gateway": "gateway.json",
        })
        worker.succeed(shlex.join(["${lib.getExe worker}", "--init-managed-nix", f"{state}/execution"]))
        evaluator.succeed("systemctl start hydra-stock-evaluator.service")
        worker.succeed("systemctl start hydra-stock-worker.service")
        probe(evaluator_address, ${toString evaluatorPort})
        probe(worker_address, ${toString workerPort})
        controller.succeed("systemctl start hydra-stock-controller.service")
        curl = ["${lib.getExe pkgs.curl}", "--fail-with-body", "--silent", "--show-error", "--max-time", "5"]
        url = "http://127.0.0.1:3000/jobset/stock/fixture"
        detail = shlex.join(curl + ["--header", "Accept: application/json", url])
        controller.wait_until_succeeds(detail, timeout=timeout)
        assert json.loads(controller.succeed(detail))["latest"] is None
        html = controller.succeed(shlex.join(curl + ["--header", "Accept: text/html", url]))
        field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', html)
        assert field is not None, html
        trigger = shlex.join(curl + [
            "--header", "Origin: http://127.0.0.1:3000", "--referer", url,
            "--data-urlencode", f"triggerId={field[1]}", "--output", "/dev/null",
            "--write-out", "%{http_code}", url,
        ])
        assert controller.succeed(trigger).strip() == "303"
        controller.wait_until_succeeds(
            detail + " | ${lib.getExe pkgs.jq} -e '.latest.status == \"succeeded\"'", timeout=timeout,
        )
        run = json.loads(controller.succeed(detail))["latest"]
        (build,) = run["builds"]
        assert build["worker"] == "stock-worker" and build["outputPath"] == output, run
        assert worker.succeed(shlex.join(["cat", output])) == "stock HTTP cache dependency\n"
        assert store_invalid(worker, drv, dependency, output) == set()
        assert store_invalid(evaluator, drv, dependency, output) == {output}
        assert store_invalid(controller, drv, dependency, output) == {drv, dependency, output}
        attempts = evaluator.succeed(shlex.join([
            "${lib.getExe pkgs.sqlite}", f"{state}/evaluator.sqlite",
            "SELECT count(*) FROM hydra_eval_attempts",
        ])).strip()
        assert attempts == "1", attempts

    with subtest("stock Nix imports the output only after trusting the worker's cache key"):
        cache, public_key = serve_cache(worker, "worker", output)
        wait_for_cache(controller, cache)
        copy = [nix, "copy", "--from", cache, "--to", "local", output]
        refused = controller.fail(shlex.join(copy) + " 2>&1")
        assert "lacks a signature by a trusted key" in refused, refused
        assert store_invalid(controller, output) == {output}
        controller.succeed(shlex.join(copy + ["--option", "extra-trusted-public-keys", public_key]))
        assert store_invalid(controller, output) == set()
        assert controller.succeed(shlex.join(["cat", output])) == "stock HTTP cache dependency\n"
  ''
  + lib.optionalString (delivery != null) ''
    # These tools belong only to the test. Neither application closure nor
    # the worker's production listeners gain a direct daemon transport.
    def transfer(*args):
        return shlex.join([
            "${lib.getExe pkgs.python3}", "${./stock-nix-delivery.py}", state, nix, nix_store,
            "${delivery}/bin/hydra-lean", "${../lean-tests/control/NamedDelivery.lean}", output, *args,
        ])

    with subtest("the same worker output is held across both interrupted deliveries"):
        receipt = json.loads(worker.succeed(transfer("publish"), timeout=timeout))
        protected_file(controller, "delivery.json", receipt | {"key": public_key, "cache": cache})

        # Lose the suffix first at the worker and then inside the controller.
        phases = ("untrusted", "source", "cut", "retry")
        for phase in phases:
            unit = f"direct-{phase}"
            worker.succeed(f"systemd-run --unit={unit} --property=RuntimeMaxSec=120 " +
                           transfer("push", phase, "${toString relayPort}"))
            try:
                worker.wait_until_succeeds(f"test -f {state}/{phase}.ready", timeout=timeout)
                print(controller.succeed(transfer("direct", phase, "${toString relayPort}"), timeout=timeout))
                worker.wait_until_succeeds(f"test -f {state}/{phase}.done", timeout=timeout)
            finally:
                print(worker.succeed(f"journalctl -u {unit} --no-pager"))

        for phase in phases:
            if phase == "source":
                worker.succeed(f"touch {state}/interrupt")
            print(controller.succeed(transfer("http", phase), timeout=timeout))
            if phase == "source":
                sent = worker.succeed(f"rm {state}/interrupt && cat {state}/sent")
                assert sent.splitlines() == [f"{receipt['archive']} {receipt['size'] // 2}"], sent
            worker.succeed(transfer("held"))

    with subtest("both independent receipts remain usable without the worker"):
        worker.shutdown()
        print(controller.succeed(transfer("offline"), timeout=timedelta(seconds=240)))
  '';
}
