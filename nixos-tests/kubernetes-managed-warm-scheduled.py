"""One saved trigger, two independently supervised queue roles and a cold gateway."""

import secrets

start_kubernetes()
timeout = timedelta(seconds=180)
settings = "/run/hydra"
state = "/var/lib/scheduled"
endpoint = tools["endpoint"]
worker_ip = endpoint["address"]
evaluation_host = transfer.guest if transfer is not None else kube1
evaluation_ip = tools["origin"] if transfer is not None else worker_ip
unit = tools["unit"]
dbs = ("source", "ledger", "managed")
postgres_evaluator = "journalPort" in tools
gateway = "hydra-managed-warm-gateway"
token_file = state + "/trigger.json"


def write(guest, path, value):
    data = value if isinstance(value, str) else json.dumps(value)
    guest.succeed("umask 077 && " + shlex.join(["printf", "%s", data]) + " > " + quote(path))


def admin(database, query):
    if replication is not None:
        return replication.admin(database, query)
    return kube2.succeed("cd / && " + shlex.join([tools["runuser"], "-u", "postgres", "--", tools["psql"],
                                     "-XqAtw", "-v", "ON_ERROR_STOP=1", "-d", database, "-c", query])).strip()


def kubectl(*args):
    return kube2.succeed(shlex.join(["k3s", "kubectl", "-n", "hydra", *args]), timeout=timeout)


def get(*args):
    return json.loads(kubectl("get", *args, "-o", "json"))


def service(name):
    return {"service": name, "serviceFile": tools["profile"]}


def bootstrap(*args):
    return kube2.succeed(shlex.join([*tools["install"], tools["psql"], tools["profile"], *args]), timeout=timeout)


def pg_profile(*names):
    lines = []
    for name in names:
        db = name.removesuffix("_ro")
        user = "web_reader" if name.endswith("_ro") else db
        lines.extend([f"[{name}]", "host=" + pg_host, "dbname=" + db, "user=" + user,
                      "password=" + passwords[user], "connect_timeout=5", "target_session_attrs=primary"])
    return "\n".join(lines) + "\n"


if postgres_evaluator:
    attempt = "SELECT invocation,number,next_ordinal,(outcome IS NULL)::int FROM hydra_evaluation_journal.attempts"
    report_query = "SELECT convert_from(report,'UTF8') FROM hydra_evaluation_journal.reports"
    source_query = "SELECT encode(source,'hex') FROM hydra_evaluation_journal.attempts"
    outcome_query = "SELECT convert_from(outcome,'UTF8') FROM hydra_evaluation_journal.attempts"
else:
    attempt = "SELECT invocation,number,next_ordinal,outcome IS NULL FROM hydra_eval_attempts"
    report_query = "SELECT CAST(report AS TEXT) FROM hydra_eval_reports"
    source_query = "SELECT lower(hex(source)) FROM hydra_eval_attempts"
    outcome_query = "SELECT CAST(outcome AS TEXT) FROM hydra_eval_attempts"


def journal(query):
    if postgres_evaluator:
        return admin("evaluator", query)
    return evaluation_host.succeed(shlex.join([tools["sqlite"], "-readonly", "-cmd", ".timeout 5000",
                                    state + "/reports.sqlite", query])).strip()


with subtest("Install the host worker Service and pin three empty PostgreSQL databases"):
    install_backend(kube2, timeout)
    route = get("service/" + endpoint["name"])["spec"]["clusterIP"]
    assert route and route != worker_ip
    if replication is None:
        kube2.wait_for_unit("postgresql-setup.service", timeout=timeout)
        pg_host = tools["database"]
    else:
        pg_host = replication.install()
    passwords = {name: secrets.token_hex(24) for name in (*dbs, "web_reader")}
    admin("postgres", "CREATE ROLE web_reader LOGIN; ALTER ROLE web_reader SET default_transaction_read_only=on")
    for user, password in passwords.items():
        admin("postgres", f"ALTER ROLE {user} PASSWORD '{password}'")
    for db in dbs:
        admin(db, f"ALTER DEFAULT PRIVILEGES FOR ROLE {db} GRANT USAGE ON SCHEMAS TO web_reader; "
                  f"ALTER DEFAULT PRIVILEGES FOR ROLE {db} GRANT SELECT ON TABLES TO web_reader")
    for guest in (kube1, kube2):
        guest.succeed(f"install -d -m 0700 {settings} {state}")
    write(kube2, tools["profile"], pg_profile(*dbs, "source_ro"))
    write(kube1, tools["profile"], pg_profile("managed"))
    source = {"source": tools["jobs"],
              "evaluationArgs": ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]}
    producer = {"iets": tools["iets"], "profiles": [source | {"key": "consumer"}]}
    if transfer is not None:
        transfer.configure(producer)
        if replicas is not None:
            write(evaluation_host, state + "/revision", "managed scheduled result\n")
    if postgres_evaluator:
        assert replication is not None and "derivationPublication" in producer and "managedIets" in producer
        producer.update(replication.install_evaluator())
    else:
        producer.update({"journal": state + "/reports.sqlite", "sqlite": tools["sqlite"]})
    evaluator_file = state + "/evaluator.json"
    evaluation_host.succeed("mkfifo " + state + "/release.nix")
    write(evaluation_host, evaluator_file, producer)
    authority = evaluation_host.succeed(shlex.join([tools["evaluator"], "--provision-journal", evaluator_file])).strip()
    write(evaluation_host, evaluator_file, producer | {"prelaunchAuthority": authority})
    evaluation_host.succeed("systemctl start scheduled-evaluator")
    if postgres_evaluator:
        replication.check_evaluator()
    kube1.succeed("systemctl start " + tools["prepareUnit"])
    kube2.wait_for_open_port(20060, addr=evaluation_ip, timeout=timeout)
    if lifecycle is None:
        pins = json.loads(bootstrap("install", authority, evaluation_ip))
    else:
        pins = lifecycle.provision()
    evaluator, destination = pins["evaluator"], pins["destination"]
    assert evaluator["ledgerHistory"] != destination["ledgerHistory"]
    assert pins["rule"]["authority"] == authority


def owner():
    fields = kube1.succeed(f"systemctl show {unit} -p InvocationID -p MainPID -p ActiveState")
    data = dict(line.split("=", 1) for line in fields.splitlines())
    assert data["ActiveState"] == "active" and int(data["MainPID"]) > 0 and data["InvocationID"]
    line, = kube1.succeed(f"{tools['ss']} -H -4 -lntp 'sport = :20070'").splitlines()
    assert line.split()[3] == "0.0.0.0:20070" and f"pid={data['MainPID']}," in line
    return data["InvocationID"]


with subtest("Check the host supervisor through the Service before admitting its systemd identity"):
    fleet = {"postgres": service("managed"), "history": destination["ledgerHistory"], "scope": pins["scope"],
             "wireHistory": pins["wireHistory"], "pool": destination["pool"], "claimants": ["19"],
             "resourceLimits": destination["resourceLimits"]}
    worker = fleet | {"claimant": "19", "host": "0.0.0.0", "port": 20070,
                      "directory": tools["directory"] + "/execution",
                      "launchScopes": [{"key": "ci", "systems": [tools["system"]]}]}
    address = {"host": route, "port": 20070, "claimant": "19", "timeoutMs": 10000}
    if transfer is not None:
        transfer.configure_worker(worker, address)
    if lifecycle is not None:
        worker = lifecycle.role("worker", worker)
    write(kube1, tools["directory"] + "/worker.json", worker)
    probe = settings + "/probe.json"
    write(kube2, probe, address | {"history": fleet["wireHistory"], "scope": fleet["scope"]})
    schedule = settings + "/schedule.json"
    config_fields = fleet | {"registry": service("managed"), "worker": "builder", "route": address,
                             "evaluationOrigin": destination["evaluationOrigin"],
                             "realizationOrigin": destination["realizationOrigin"], "profile": "ci",
                             "admissionBatch": 1, "realizationBatch": 2, "interval": 500}
    if lifecycle is None:
        kube1.succeed("systemctl start " + unit)
        kube2.wait_until_succeeds(shlex.join([tools["worker"], "--check-route", probe]), timeout=timeout)
        actor = owner()
        bootstrap("admit", fleet["history"], fleet["wireHistory"], fleet["scope"], actor, route)
    else:
        config_fields["controlledIntake"] = True
        config_fields = lifecycle.role("scheduler", config_fields)
        actor = lifecycle.install()
    assert owner() == actor
    write(kube2, schedule, config_fields)


def history(read_only):
    suffix = "_ro" if read_only else ""
    return pins | {
        "evaluator": evaluator | {"registry": service("source_ro"), "ledger": service("ledger" + suffix)},
        "destination": destination | {"registry": service("managed" + suffix), "ledger": service("managed" + suffix)},
    }


def ready_gateway():
    kubectl("rollout", "status", "deployment/" + gateway, "--timeout=150s")
    ready = []

    def available(_):
        pods = get("pods", "-l", "app=" + gateway)["items"]
        if len(pods) != 1 or "deletionTimestamp" in pods[0]["metadata"]:
            return False
        pod = pods[0]
        statuses = pod["status"].get("containerStatuses", [])
        if len(statuses) != 2 or not all(c["ready"] for c in statuses):
            return False
        assert pod["spec"]["nodeName"] == "kube2" and all(c["restartCount"] == 0 for c in statuses)
        ready.append(pod["metadata"]["uid"])
        return True

    retry(available, timeout=timeout)
    return ready[0]


with subtest("Install the gateway independently of the evaluator and realization controllers"):
    evaluator_route = {"host": evaluation_ip, "port": 20060}
    job = source | {"project": "demo", "name": "scheduled", "selections": [{"name": ["ci", "job"], "output": "out"}]}
    profile = {"project": "demo", "jobset": "scheduled", "profile": "consumer"}
    remote = {"registry": {"backend": "postgres", "executable": tools["psql"], "postgres": service("source")},
              "profiles": [profile if transfer is None else profile | {"managedExecution": True}],
              "evaluator": evaluator_route | {"authority": authority, "iets": tools["iets"]},
              "managedWarmQueue": history(True)}
    if replicas is not None:
        remote["namedPublication"] = replicas.publication_route()
    web_config = {"jobsets": [job], "remote": remote}
    if lifecycle is not None:
        web_config = lifecycle.role("gateway", web_config)
    write(kube2, settings + "/gateway.json", web_config)
    write(kube2, settings + "/web.conf", pg_profile("source", "source_ro", "ledger_ro", "managed_ro"))
    kubectl("create", "secret", "generic", tools["web"]["secret"], "--from-file=" + settings + "/gateway.json",
            "--from-file=pg_service.conf=" + settings + "/web.conf")
    if replicas is None:
        install_hydra(kube2, "scheduled", {"managedWarmGateway": tools["web"]}, timeout,
                      ["deployment/" + gateway, "service/" + gateway])
        first = ready_gateway()
    else:
        first = replicas.install()
    web_ip = get("service/" + gateway)["spec"]["clusterIP"]
    url = f"http://{web_ip}:8080/api/v1/jobsets/demo/scheduled"
    reconcile_file = settings + "/reconcile.json"
    config = evaluator_route | {"project": "demo", "jobset": "scheduled", "managedWarmQueue": history(False)}
    if lifecycle is not None:
        config = lifecycle.role("reconciler", config)
    write(kube2, reconcile_file, config)
    # This single-request supervisor and the submitter share the saved intent.
    # No scan, latest-run lookup or inferred token drives reconciliation.
    write(kube2, token_file, {"triggerId": secrets.token_hex(16), "force": True})


def http(suffix, request=None, expected=200, *, base=None):
    args = [tools["curl"], "-q", "-sS", "--max-time", "30", "-w", "\n%{http_code}", (base or url) + suffix]
    if request is not None:
        args += ["--json", json.dumps(request)]
    raw = kube2.succeed(shlex.join(args), timeout=timeout)
    body, code = raw.strip().rsplit("\n", 1)
    assert int(code) == expected, (body, code)
    return json.loads(body)


def saved():
    return json.loads(kube2.succeed("cat " + token_file))


def trigger_row(run=None):
    return admin("source", """
        SELECT json_build_object('id', invocation, 'scope', convert_from(scope, 'UTF8'),
               'token', convert_from(trigger_id, 'UTF8'), 'submission', encode(submission, 'hex'),
               'binding', convert_from(binding, 'UTF8')) FROM hydra_jobset_run_registry.runs
    """ + ("" if run is None else f" WHERE invocation={int(run)}"))


def grants(db):
    return admin(db, "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants")


def observe():
    page = http(run_path)
    assert page["epoch"] == epoch and page["run"]["id"] == invocation
    return page["run"]


def reconcile():
    assert saved() == intent and trigger_row() == original
    command = [tools["reconciler"], reconcile_file, saved()["triggerId"]]
    result = kube2.succeed(shlex.join(command), timeout=timeout).strip()
    assert result in ("pending", "transferred"), result
    return result == "transferred"


def held():
    return admin("ledger", """
        SELECT g.request_id, g.operation, g.claimant, s.charges, s.held
          FROM hydra_resource_reserved.recoverable_grants g
          JOIN hydra_resource_reserved.slot_grants s USING (request_id,generation,operation)
    """)


def child(run=None):
    return admin("managed", """
        SELECT b.invocation,b.attempt,b.ordinal,g.operation,g.claimant,s.held,r.state,
               convert_from(l.instance,'UTF8'),l.state,l.quiet_evidence IS NOT NULL,
               encode(l.boundary,'hex'),encode(l.occurrence,'hex'),encode(r.success_reference,'hex')
          FROM hydra_realization_registration.bindings b
          JOIN hydra_resource_reserved.recoverable_grants g USING (request_id)
          JOIN hydra_resource_reserved.recoverable_requests r USING (request_id,generation)
          JOIN hydra_resource_reserved.slot_grants s USING (request_id,generation,operation)
          JOIN hydra_resource_reserved.launches l USING (request_id,generation,assignment)
         WHERE g.operation=r.winning_operation
    """ + ("" if run is None else f" AND b.invocation={int(run)}"))


def replay():
    answer = http("/trigger", saved(), 202)
    assert answer["replayed"] and answer["runId"] == invocation
    assert trigger_row() == original


with subtest("Register a saved intent and reject an unknown supervisor token without admitting work"):
    kube2.wait_until_succeeds(shlex.join([tools["curl"], "-fsS", "--max-time", "10", url]), timeout=timeout)
    intent = saved()
    if replicas is not None:
        replicas.before_commit()
    response = http("/trigger", intent, 202)
    invocation = response["runId"]
    assert not response["replayed"] and invocation > 0
    if replicas is not None:
        replicas.committed(intent, invocation)
    original = trigger_row()
    record = json.loads(original)
    assert record["token"] == intent["triggerId"] and record["id"] == invocation
    assert json.loads(record["scope"]) == ["demo", "scheduled"]
    binding = json.loads(record["binding"])
    epoch = binding["producer"]["historyEpoch"]
    run_path = f"/runs/{epoch}/{invocation}"
    replay()
    http("/trigger", intent | {"force": False}, 409)
    error = kube2.fail(shlex.join([tools["reconciler"], reconcile_file, "missing"]) + " 2>&1", timeout=timeout)
    assert "missing scheduled trigger" in error, error
    assert observe()["builds"] == [] and grants("ledger") == grants("managed") == "0"


charge = f"{invocation}|3|4|{{1}}|"


with subtest("Transfer the first live journal report without releasing the evaluator"):
    retry(lambda _: reconcile(), timeout=timeout)
    assert journal(attempt) == f"{invocation}|0|1|1" and held() == charge + "t"
    report = json.loads(journal(report_query))
    assert report["attrPath"] == ["ci", "job"]
    output = report["outputs"]["out"]
    evaluation_host.succeed("test -e " + quote(report["drvPath"]) + " && test ! -e " + quote(output))
    pending, = observe()["builds"]
    assert pending["status"] == "pending" and grants("managed") == "0"
    assert admin("managed", "SELECT count(*) FROM hydra_realization_registration.bindings") == "1"
    assert admin("source", "SELECT count(*) FROM hydra_realization_registration.bindings") == "0"
    if transfer is not None:
        transfer.stage()


def completed_run(sealed):
    run = observe()
    build, = run["builds"]
    if build["status"] != "succeeded":
        return False
    assert build["outputPath"] == output and build["worker"] == "claimant 19" and build["publication"] is None
    if sealed:
        return run["status"] == "succeeded"
    assert run["status"] != "succeeded" and run["evaluation"]["status"] == "pending"
    return True


with subtest("Observe a settled stock Nix result through the gateway while the evaluator remains open"):
    if lifecycle is None:
        kube2.succeed(shlex.join([tools["systemdRun"], "--unit=scheduled-builds", "--service-type=exec",
                                 tools["scheduler"], "schedule-managed-warm", schedule]))
    else:
        lifecycle.interrupt_and_settle()
    retry(lambda _: completed_run(False), timeout=timeout)
    prefix = f"{invocation}|0|0|81|19|f|succeeded|{actor}|retired-claimed|t|"
    retry(lambda _: child().startswith(prefix), timeout=timeout)
    receipt = child()
    assert len(receipt.splitlines()) == 1 and all(receipt.removeprefix(prefix).split("|"))
    assert owner() == actor and held() == charge + "t"
    assert journal(attempt) == f"{invocation}|0|1|1"
    assert kube1.succeed("cat " + quote(output)) == "managed scheduled result\n"
    if lifecycle is None:
        kube2.succeed("systemctl stop scheduled-builds")


with subtest("Recover the same result before sealing the producer"):
    if replicas is None:
        kubectl("delete", "pod", "-l", "app=" + gateway, "--timeout=90s")
        assert ready_gateway() != first and get("service/" + gateway)["spec"]["clusterIP"] == web_ip
    else:
        replicas.unchanged()
    kube2.wait_until_succeeds(shlex.join([tools["curl"], "-fsS", "--max-time", "10", url]), timeout=timeout)
    replay()
    assert reconcile()
    retry(lambda _: completed_run(False), timeout=timeout)
    assert child() == receipt and journal(attempt) == f"{invocation}|0|1|1"
    if transfer is not None:
        transfer.preseal()
    evaluation_host.succeed(f"""printf '%s\\n' '"release"' > {state}/release.nix""", timeout=timeout)
    retry(lambda _: journal(attempt) == f"{invocation}|0|1|0", timeout=timeout)
    if transfer is not None:
        transfer.retire()
    else:
        assert reconcile() and held() == charge + "t"
        # Only this dedicated direct producer treats successful exit as quiescence.
        write(kube2, reconcile_file, config | {"trustDirectSuccess": True})
        assert reconcile() and held() == charge + "f"
    if replicas is not None:
        # Each gateway checks retained evaluator reports asynchronously on its first read.
        for serving_pod in replicas.live.values():
            serving_url = url.replace(web_ip, serving_pod["ip"])
            retry(lambda _: http(run_path, base=serving_url)["run"]["status"] == "succeeded", timeout=timeout)
    retry(lambda _: completed_run(True), timeout=timeout)
    replay()
    assert child() == receipt and grants("managed") == grants("ledger") == "1"
    assert admin("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "1"
