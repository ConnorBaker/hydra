gate = f"{state}/release.nix"
inputs = {
    "source": tools["jobs"],
    "evaluationArgs": ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"],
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


start_all()
setup_cache(controller, producer, delayed=not repair)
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
    "sqlite": sqlite, "ledger": ledger, "registrations": registry,
    "evaluationScopes": [jobset_scope],
    "evaluators": [route | {"claimant": evaluation["claimant"], "enablePrelaunch": repair}],
    "materialization": {"reportPage": 1, "selections": [selection | {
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
if not shared_slot and not repair:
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
controller.succeed(f"install -d -m 0700 {boundary} && mkfifo -m 0600 {boundary}/descendant-release")
configure_worker(controller, cache, builder["scopedNix"])
producer.succeed("systemctl start scheduled-evaluator")
producer.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)
controller.succeed("systemctl start scheduled-web")
controller.wait_until_succeeds(detail, timeout=timeout)
controller.succeed(f"systemctl start {builder['unit']}")
controller.wait_for_open_port(builder["port"], addr="127.0.0.1", timeout=timeout)

with subtest("Only the browser enrolls the invocation, only the queue starts the remote producer"):
    assert latest() is None
    if repair:
        producer.succeed(f"mv {key} {key}.offline")
    producer.succeed(f"test -z \"$(find {published} -name '*.narinfo' -print -quit)\"")
    page = controller.succeed(shlex.join(curl + ["-H", "Accept: text/html"]))
    form = re.search(r'<form method="post"\s+action="([^"]+)">', page)
    assert form is not None and form[1] == url, page
    field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', page)
    assert field is not None and "Evaluate jobset" in page
    token = field[1]
    submit(token)
    submit(token)
    receipt = "SELECT invocation, CAST(trigger AS TEXT), CAST(scope AS TEXT) FROM hydra_jobset_runs"
    assert read(registry, receipt) == f"1|{token}|" + jobset_scope
    assert latest()["id"] == 1
    assert producer.succeed(query(journal, "SELECT count(*) FROM hydra_eval_attempts")).strip() == "0"
    assert read(ledger, "SELECT count(*) FROM hydra_resource_reserved_grants") == "0"
    once("reconcile")
    claims = "SELECT operation, slot_held FROM hydra_resource_reserved_grants ORDER BY operation"
    assert read(ledger, claims) == "17|1"
    once("execute-evaluations")
    attempt = query(journal, "SELECT invocation, number, next_ordinal, outcome IS NULL FROM hydra_eval_attempts")
    producer.wait_until_succeeds(attempt + " | grep -Fx '1|0|1|1'", timeout=timeout)
    once("execute-evaluations")
    row = "SELECT CAST(evidence AS TEXT) FROM hydra_realization_intents"
    intent = json.loads(read(registry, row))
    citation = intent["headlessReport"]
    assert (citation["authority"], citation["invocation"], citation["attempt"], citation["ordinal"]) == (
        route["authority"], "1", "0", "0")
    assert citation["name"] == selection["name"] and citation["output"] == "out"
    assert (citation["operation"], citation["assignment"]) == ("17", "0")
    (offer,) = intent["placements"]
    descriptor = json.loads(offer["descriptor"].removeprefix("hydra-realization:1:"))
    drv = descriptor["derivationPath"]
    output = descriptor["outputPath"]
    assert drv == citation["derivation"] and citation["outputs"] == [["out", output]]
    source = producer.succeed(query(journal, "SELECT lower(hex(source)) FROM hydra_eval_attempts")).strip()
    assert source == citation["binding"]
    first = json.loads(producer.succeed(query(
        journal, "SELECT CAST(report AS TEXT) FROM hydra_eval_reports WHERE ordinal='0'")))
    assert first["drvPath"] == drv and first["attrPath"] == selection["name"] and first["outputs"] == {"out": output}
    if release_pin:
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
        assert json.loads(producer.succeed(shlex.join(stock), timeout=timeout)) == [drv, output]
        assert first["system"] == tools["system"]
    early = latest()
    assert early["builds"][0]["derivationPath"] == drv and early["evaluation"]["status"] == "pending", early


def finish_producer():
    producer.succeed(f"printf '%s\\n' '\"release\"' > {gate}", timeout=timeout)
    producer.wait_until_succeeds(attempt + " | grep -Fx '1|0|1|0'", timeout=timeout)
    terminal = json.loads(producer.succeed(query(journal, "SELECT CAST(outcome AS TEXT) FROM hydra_eval_attempts")))
    assert terminal["managedIets"] == 1 and terminal["invocation"] == "1"
    if repair:
        assert terminal["unit"] in original_units
        assert len(producer.succeed(f"ls -1 {state}/managed/*.exit.json").splitlines()) == 1
    once("execute-evaluations")


once("reconcile")
no_launch = "SELECT count(*) FROM hydra_resource_worker_launches"
build_grant = ("SELECT request_id, generation, assignment, claimant, CAST(descriptor AS TEXT) "
               "FROM hydra_resource_reserved_grants WHERE operation='29'")
charge_rows = ("SELECT request_id, CAST(resource AS TEXT), units "
               "FROM hydra_resource_reserved_charges ORDER BY operation")
capture = "journalctl -u 'hydra-iets-capture-*.service' --no-pager -o cat"
verified = "verified derivation publication for 1/0 report 0"
if repair:
    with subtest("The original report survives a missing signer and evaluator API restart"):
        failure = "unconfirmed derivation publication for 1/0 report 0"
        producer.wait_until_succeeds(capture + " | grep -F " + shlex.quote(failure), timeout=timeout)
        diagnostic = producer.succeed(capture)
        assert key in diagnostic and verified not in diagnostic, diagnostic
        empty_cache = f"test -z \"$(find {published} -name '*.narinfo' -print -quit)\""
        producer.succeed(empty_cache)
        original_units = active_evaluation()
        journal_rows = query(journal, ".dump")
        history = producer.succeed(journal_rows)
        assert source in history.lower() and "hydra_eval_reports" in history
        grants = ("SELECT operation, request_id, generation, assignment, claimant, hex(descriptor), slot_held "
                  "FROM hydra_resource_reserved_grants ORDER BY operation")
        before_restart = read(ledger, grants)
        assert read(ledger, claims) == "17|1\n29|1"
        held = read(ledger, charge_rows)
        assert held == f"1|eval|1\n{2**63}|build|1", held
        daemon = "systemctl show scheduled-evaluator -p InvocationID --value"
        previous = producer.succeed(daemon).strip()
        producer.succeed("systemctl restart scheduled-evaluator")
        producer.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)
        current = producer.succeed(daemon).strip()
        assert current and previous and current != previous
        assert active_evaluation() == original_units
        assert read(ledger, grants) == before_restart
        assert latest()["evaluation"]["status"] == "pending"

if not shared_slot:
    with subtest("The charged grant survives a cache miss without consuming launch permission"):
        original = read(ledger, build_grant)
        assert read(ledger, claims) == "17|1\n29|1"
        controller.fail(scheduler("execute-realizations"), timeout=timeout)
        assert read(ledger, claims) == "17|1\n29|1" and read(ledger, no_launch) == "0"
        controller.fail(f"test -e {boundary}/build-invocations")
        producer.wait_until_succeeds(cache_requests(drv) + " | grep -F ' 404 '", timeout=timeout)

if repair:
    with subtest("Manual repair rejects changed citations before any copy"):
        producer.succeed(f"mv {key}.offline {key}")
        request = {field: citation[field] for field in (
            "authority", "invocation", "attempt", "ordinal", "binding", "name", "output", "derivation", "outputs",
        )}
        request_file = f"{state}/citation.json"
        command = shlex.join([tools["evaluator"], "--repair-publication", evaluator_config, request_file])
        # Keep the profile and ordinal valid while changing just the
        # operation token in the journal binding.
        changed = bytearray.fromhex(source)
        prefix = b"\0hydra.jobset-operation.v1"
        assert changed.startswith(prefix)
        changed[len(prefix)] ^= 1
        other = authority[:-1] + ("0" if authority[-1] != "0" else "1")
        for mismatch in ({"authority": other}, {"ordinal": "1"}, {"binding": changed.hex()}):
            configure(producer, request_file, request | mismatch)
            producer.fail(command, timeout=timeout)
            producer.succeed(empty_cache)
        configure(producer, request_file, request)
        ordinary = f"{state}/ordinary.json"
        configure(producer, ordinary, evaluator_settings)
        producer.fail(shlex.join([tools["evaluator"], "--repair-publication", ordinary, request_file]), timeout=timeout)
        producer.succeed(empty_cache)
    with subtest("Startup discovers the original report and repairs the cold cache without reevaluation"):
        configure(producer, evaluator_config, evaluator_settings | {
            "prelaunchAuthority": authority, "repairPublicationOnStartup": True,
        })
        producer.succeed("systemctl restart scheduled-evaluator")
        producer.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)
        restarted = producer.succeed(daemon).strip()
        assert restarted and restarted != current
        service_log = f"journalctl _SYSTEMD_INVOCATION_ID={restarted} --no-pager -o cat"
        producer.wait_until_succeeds(service_log + " | grep -Fx " + shlex.quote(verified), timeout=timeout)
        producer.succeed(f"grep -Fx {shlex.quote('StorePath: ' + drv)} {published}/{narinfo(drv)}")
        assert producer.succeed(journal_rows) == history and active_evaluation() == original_units
        assert read(ledger, charge_rows) == held and read(ledger, grants) == before_restart
        assert read(ledger, claims) == "17|1\n29|1" and read(ledger, no_launch) == "0"
        assert json.loads(read(registry, row)) == intent
    with subtest("Manual retry can reverify the warm cache without reevaluation"):
        for _ in range(2):
            confirmation = producer.succeed(command, timeout=timeout).strip()
            assert confirmation == verified, confirmation
            producer.succeed(f"grep -Fx {shlex.quote('StorePath: ' + drv)} {published}/{narinfo(drv)}")
        assert producer.succeed(journal_rows) == history and active_evaluation() == original_units
        assert read(ledger, charge_rows) == held and read(ledger, grants) == before_restart
        assert read(ledger, claims) == "17|1\n29|1" and read(ledger, no_launch) == "0"
        assert json.loads(read(registry, row)) == intent

with subtest("The evaluator signs the cited closure before its journal seals"):
    assert _worker_invalid(controller, builder, drv, output) == {drv, output}
    assert _worker_invalid(producer, builder, drv, output) == {output}
    # A successful copy alone would miss an error during the producer's
    # post-copy verification. The journal may seal despite such an error.
    if not repair:
        producer.wait_until_succeeds(capture + " | grep -F 'derivation publication for 1/0 report 0'", timeout=timeout)
        diagnostic = producer.succeed(capture)
        assert verified in diagnostic.splitlines(), diagnostic
        assert "unconfirmed derivation publication" not in diagnostic, diagnostic
    refs = producer.succeed(shlex.join([nix_store, "--store", "local", "-qR", drv])).splitlines()
    assert drv in refs
    if release_pin:
        # Check all paths in the guest. The release has hundreds of requisites.
        producer.succeed(f"""
            set -eo pipefail
            {nix_store} --store local -qR {shlex.quote(drv)} | while read -r path; do
                file={published}/${{path:11:32}}.narinfo
                grep -Fxq "StorePath: $path" "$file"
                grep -q '^Sig: scheduled:' "$file"
            done
        """, timeout=timeout)
    else:
        assert any(path.endswith("-hydra-scheduled-input") for path in refs), refs
        for path in refs:
            info = shlex.quote(f"{published}/{narinfo(path)}")
            producer.wait_until_succeeds(
                f"grep -Fx {shlex.quote('StorePath: ' + path)} {info} && grep -q '^Sig: scheduled:' {info}",
                timeout=timeout,
            )
    producer.fail(f"test -e {shlex.quote(published + '/' + narinfo(output))}")
    assert producer.succeed(attempt).strip() == "1|0|1|1"
    if not repair:
        producer.succeed(f"ln -s {published} {state}/next && mv -Tf {state}/next {state}/served-cache")
    assert _worker_invalid(controller, builder, drv, output) == {drv, output}

if shared_slot:
    with subtest("The published build must wait when discovery holds the only eligible slot"):
        once("reconcile")
        once("execute-realizations")
        assert read(ledger, claims) == "17|1" and read(ledger, no_launch) == "0"
        assert producer.succeed(attempt).strip() == "1|0|1|1"
        controller.fail(f"test -e {boundary}/build-invocations")
        assert _worker_invalid(controller, builder, drv, output) == {drv, output}
        producer.fail(cache_requests(drv))
        finish_producer()
        once("reconcile")

producer_held = 0 if shared_slot else 1
with subtest("A live descendant holds the exact build grant through scheduler replay"):
    assert read(ledger, claims) == f"17|{producer_held}\n29|1"
    grant = read(ledger, build_grant)
    request_id, generation, assignment, claimant, raw = grant.split("|", 4)
    assert (request_id, generation, assignment, claimant) == (str(2**63), "0", "0", "19")
    if not shared_slot:
        assert grant == original
    assert json.loads(raw) == {"work": offer["descriptor"], "demand": placement["demand"]}
    charges = read(ledger, charge_rows)
    assert charges == f"1|eval|1\n{request_id}|{build_resource}|1", charges
    occurrence = f"{request_id}-{generation}-{assignment}"
    once("execute-realizations")
    scope = wait_builder_gate(controller, builder, occurrence, timeout)
    assert not _worker_invalid(controller, builder, drv, output)
    producer.wait_until_succeeds(cache_requests(drv) + " | grep -F ' 200 '", timeout=timeout)
    staged = controller.succeed(shlex.join([nix_store, "--store", "local", "-qR", drv])).splitlines()
    assert set(staged) == set(refs), staged
    if release_pin:
        controller.succeed(f"set -o pipefail; {nix_store} --store local -qR {shlex.quote(drv)} | "
                           f"xargs {nix_store} --store local --verify-path", timeout=timeout)
        assert controller.succeed(shlex.quote(output + "/bin/hello")) == "Hello, world!\n"
    else:
        controller.succeed(shlex.join([nix_store, "--store", "local", "--verify-path", *refs]))
        assert controller.succeed(shlex.join(["cat", output])) == "from the evaluator\n"
    once("execute-realizations")
    assert read(ledger, claims) == f"17|{producer_held}\n29|1"
    launch = ("SELECT l.state, CAST(e.boundary AS TEXT), CAST(e.occurrence AS TEXT), CAST(e.quiet_evidence AS TEXT) "
              "FROM hydra_resource_worker_launches l JOIN hydra_resource_worker_executions e "
              "USING (request_id,generation,assignment)")
    assert read(ledger, launch) == f"claimed|{scope}|{occurrence}|"
    assert producer.succeed(attempt).strip() == f"1|0|1|{producer_held}"
    pending = latest()
    assert pending["status"] == "pending" and "claimed launch permission" in pending["builds"][0]["message"], pending

with subtest("The managed build result matches its original report and grant"):
    release_builder(controller, builder, timeout)
    succeeded = query(ledger, "SELECT state FROM hydra_resource_reserved_requests WHERE request_id='" + request_id + "'")
    controller.wait_until_succeeds(
        scheduler("execute-realizations") + " && " + succeeded + " | grep -Fx succeeded", timeout=timeout,
    )
    admission, transcript = builder_join(controller, builder, occurrence)
    assert admission["descriptor"] == raw and admission["operation"] == "29" and admission["claimant"] == claimant
    (report,) = json.loads(json.loads(transcript)["report"])
    assert report["drvPath"] == drv and report["outputs"] == {"out": output}
    assert read(ledger, launch) == f"retired-claimed|{scope}|{occurrence}|whole-action-joined"
    assert read(ledger, claims) == f"17|{producer_held}\n29|0"
    assert producer.succeed(attempt).strip() == f"1|0|1|{producer_held}"
    observed = latest()
    assert observed["builds"][0]["status"] == "succeeded", observed
    if not shared_slot:
        assert observed["status"] == observed["evaluation"]["status"] == "pending", observed
    assert _worker_invalid(producer, builder, output) == {output}
    controller.succeed(shlex.join([nix_store, "--store", "local", "--verify-path", output]))

with subtest("The producer joins and a retried form keeps one terminal run"):
    if not shared_slot:
        finish_producer()
    once("reconcile")
    submit(token)
    once("execute-realizations")
    deadline = time.monotonic() + timeout.total_seconds()
    final = latest()
    while final["status"] == "pending" and time.monotonic() < deadline:
        time.sleep(0.2)
        final = latest()
    assert final["id"] == 1 and final["status"] == "succeeded", final
    assert read(ledger, claims) == "17|0\n29|0"
    assert json.loads(read(registry, row)) == intent
    assert len(controller.succeed(f"cat {boundary}/build-invocations").splitlines()) == 1
