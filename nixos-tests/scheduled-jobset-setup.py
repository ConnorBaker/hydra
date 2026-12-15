live_builder = str(tools["liveBuilder"])
gate = f"{state}/release.nix"
inputs = {
    "source": tools["jobs"],
    "evaluationArgs": ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]
                      + (["--max-memory-size", "768"] if live_builder else []),
}
route = {"host": tools["producer"], "port": tools["evaluatorPort"], "authority": "managed-journal"}
selection = {"name": ["hello", tools["system"]] if release_pin else ["ci", "job"], "output": "out"}
jobset_scope = '["demo","scheduled"]'


def cache_requests(path):
    return (f"journalctl -u scheduled-cache --no-pager | grep -F {tools['controller']} | grep -F "
            + shlex.quote("GET /" + narinfo(path) + " "))


def read(database, sql):
    return controller.succeed(query(database, sql), timeout=timeout).strip()


def once(command):
    controller.succeed(scheduler(command), timeout=timeout)


def active_evaluation():
    # The API daemon can restart independently of these two systemd units.
    units = producer.succeed("systemctl show 'hydra-iets-*.service' -p Id -p InvocationID -p MainPID")
    active = {}
    for block in units.strip().split("\n\n"):
        props = dict(line.split("=", 1) for line in block.splitlines())
        if int(props["MainPID"]):
            assert props["InvocationID"]
            active[props["Id"]] = (props["InvocationID"], props["MainPID"])
    assert len(active) == 2, active
    for prefix in ("hydra-iets-capture-", "hydra-iets-"):
        assert any(re.fullmatch(prefix + r"[0-9a-f]{32}\.service", unit) for unit in active), active
    return active


url = f"{origin}/jobset/demo/scheduled"
curl = [str(tools["curl"]), "-fsS", "--max-time", "10", url]
detail = shlex.join(curl + ["-H", "Accept: application/json"])


def latest():
    return json.loads(controller.succeed(detail))["latest"]


def submit(token):
    post = shlex.join(curl + [
        "-H", "Accept: text/html", "-H", f"Origin: {origin}", "--referer", url,
        "--data-urlencode", f"triggerId={token}", "-o", "/dev/null", "-w", "%{http_code} %{redirect_url}",
    ])
    assert controller.succeed(post).strip() == f"303 {url}"


def release_oracle():
    # Oracle bypasses the fixture expression and does not instantiate.
    oracle = """
      { manifest, system }:
      let
        pin = builtins.fromJSON manifest;
        jobs = import (pin.source + "/pkgs/top-level/release.nix") {
          inherit system;
          supportedSystems = [ system ];
          nixpkgs = {
            inherit (pin) rev shortRev;
            revCount = 1;
            revision = pin.rev;
            outPath = builtins.storePath pin.source;
          };
        };
        job = builtins.getAttr system jobs.hello;
      in [ job.drvPath job.out.outPath ]
    """
    stock = ["nix-instantiate", "--eval", "--json", "--strict",
             "--expr", oracle, "--argstr", "manifest", json.dumps(release_pin),
             "--argstr", "system", tools["system"]]
    return json.loads(producer.succeed(shlex.join(stock), timeout=timeout))


start_all()
setup_cache(controller, producer, delayed=not repair and not live_builder)
if not live_builder:
    producer.succeed(f"mkfifo -m 0600 {gate}")
cache = f"http://{route['host']}:{tools['cachePort']}"
evaluator_settings = {
    "journal": journal, "iets": tools["iets"], "sqlite": sqlite,
    "managedIets": {"directory": f"{state}/managed", "systemdRun": builder["systemdRun"]},
    "derivationPublication": publication("jobs", [selection]),
    "profiles": [inputs | {"key": "jobs", "bindingDescriptor": {"managedExecution": "systemd-cgroup-v2"}}],
}
configure(producer, evaluator_config, evaluator_settings)
if repair:
    authority = producer.succeed(shlex.join([tools["evaluator"], "--provision-journal", evaluator_config])).strip()
    assert re.fullmatch("hydra-journal-v1:[0-9a-f]{64}", authority), authority
    route["authority"] = authority
    configure(producer, evaluator_config, evaluator_settings | {"prelaunchAuthority": authority})

queue = pool | {
    **({"interval": 50} if live_builder else {}),
    "sqlite": sqlite, "ledger": ledger, "registrations": registry,
    "evaluationScopes": [jobset_scope],
    "evaluators": [route | {"claimant": evaluation["claimant"], "enablePrelaunch": repair}],
    "materialization": {"reportPage": 32 if live_builder else 1, "selections": [selection | {
        "authority": route["authority"], "profile": "jobs", "originStore": "local",
        "storeDir": "/nix/store", "placements": [placement],
    }]},
    "realizationWorkers": [{"host": "127.0.0.1", "port": builder["port"], "claimant": placement["claimant"],
                            "timeoutMs": 60000}],
}
gateway_remote = {
    "evaluator": route | {"iets": tools["iets"]},
    "profiles": [{"project": "demo", "jobset": "scheduled", "profile": "jobs", "managedExecution": True}],
    "registry": {"backend": "sqlite", "database": registry, "executable": sqlite},
    "namedQueue": pool | {"ledger": ledger, "evaluationPlacement": evaluation},
}
gateway_config = {
    "jobsets": [inputs | {"project": "demo", "name": "scheduled", "selections": [selection]}],
    "remote": gateway_remote,
}
configure(controller, f"{state}/gateway.json", gateway_config)
if not shared_slot and not repair and not live_builder:
    with subtest("The scheduled gateway needs the remote profile binding and no local execution tools"):
        isolated = ["env", "-u", "HYDRA_WEB_IETS", "-u", "HYDRA_WEB_NIX", "-u", "HYDRA_WEB_NIX_STORE",
                    tools["gateway"]]
        missing = gateway_config | {"remote": gateway_remote | {"evaluator": route}}
        configure(controller, f"{state}/missing.json", missing)
        error = controller.fail(shlex.join(isolated + [f"{state}/missing.json", "8089"]) + " 2>&1", timeout=timeout)
        assert "supply the remote evaluator's Iets executable" in error, error
        controller.succeed(shlex.join(["systemd-run", "--unit=scheduled-observer"] + isolated +
                                      [f"{state}/gateway.json", "8089"]))
        lookup = "http://127.0.0.1:8089/api/v1/jobsets/demo/scheduled"
        controller.wait_until_succeeds(shlex.join([tools["curl"], "-fsS", "--max-time", "5", lookup]), timeout=timeout)
        controller.succeed("systemctl stop scheduled-observer")
configure(controller, f"{state}/queue.json", queue)
if live_builder:
    controller.succeed(f"install -d -m 0700 {boundary} && touch {state}/builds")
    configure_worker(controller, cache, live_builder, protect_output=True)
else:
    controller.succeed(f"install -d -m 0700 {boundary} && mkfifo -m 0600 {boundary}/descendant-release")
    configure_worker(controller, cache, builder["scopedNix"])
producer.succeed("systemctl start scheduled-evaluator")
producer.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)
controller.succeed("systemctl start scheduled-web")
controller.wait_until_succeeds(detail, timeout=timeout)
controller.succeed(f"systemctl start {builder['unit']}")
controller.wait_for_open_port(builder["port"], addr="127.0.0.1", timeout=timeout)
