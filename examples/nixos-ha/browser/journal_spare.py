# Both producers are enrolled before the protected queue and worker scope open.
# The first has only volatile journal storage. The spare shares the builder host.
primary_probe = f"timeout 4 bash -c 'exec 3<>/dev/tcp/{primary_ip}/18060'"
selection = {"name": ["greeting"], "output": "out"}


def save(host, name, config):
    # Keep the initializer's private owner and mode.
    host.succeed(shlex.join(["printf", "%s", json.dumps(config)]) + f" > {state}/{name}.json")


def provision(host, address):
    authority = initialize(host, "evaluator")
    config = json.loads(host.succeed(f"cat {state}/evaluator.json"))
    assert config["prelaunchAuthority"] == authority
    jobs, = config["profiles"]
    config["profiles"].append(jobs | {"key": "fresh", "source": fresh_jobs})
    save(host, "evaluator", config | {"iets": gated_iets})
    if host is worker:
        # Only the first producer holds the adapter pipe open after Iets exits.
        worker.succeed(f"touch {state}/opened")
    start(host, "evaluator")
    controller.wait_for_open_port(18060, addr=address, timeout=timeout)
    return {"host": address, "port": 18060, "authority": authority, "iets": gated_iets}


def configure():
    initialize(controller, "controller", worker_ip, routes[0]["authority"])
    gateway = json.loads(controller.succeed(f"cat {state}/gateway.json"))
    queue = json.loads(controller.succeed(f"cat {state}/queue.json"))
    remote = gateway["remote"]
    named = remote["namedQueue"]
    limits = queue["resourceLimits"] + [{"name": "eval2", "maximum": 1}]
    named["resourceLimits"] = queue["resourceLimits"] = limits
    remote["evaluator"], remote["retainedEvaluators"] = routes[0], routes[1:]
    offers = [
        named.pop("evaluationPlacement") | {"authority": routes[0]["authority"]},
        {"authority": routes[1]["authority"], "worker": "second-producer", "claimant": "8",
         "operation": "18", "demand": [{"name": "eval2", "units": 1}]},
    ]
    named["evaluationPlacements"] = offers
    remote["profiles"].append({"project": "demo", "jobset": "fresh", "profile": "fresh"})
    gateway["jobsets"].append(gateway["jobsets"][0] | {"name": "fresh", "source": fresh_jobs})
    queue["evaluationScopes"].append('["demo","fresh"]')
    evaluator, = queue["evaluators"]
    queue["evaluators"] = [evaluator | route | {"claimant": offer["claimant"]}
                           for route, offer in zip(routes, offers, strict=True)]
    rule, = queue["materialization"]["selections"]
    queue["materialization"]["selections"] = [
        rule | {"profile": key, "authority": route["authority"]} for route in routes for key in ("jobs", "fresh")
    ]
    save(controller, "gateway", gateway)
    save(controller, "queue", queue)
    return offers, gateway["jobsets"][0]["source"]


def instantiate(host, source):
    drv = host.succeed(shlex.join(["nix-instantiate", "--store", "daemon", source, "-A", "greeting"])).strip()
    output = host.succeed(f"nix-store --store daemon --query --outputs {shlex.quote(drv)}").strip()
    host.fail(f"test -e {shlex.quote(output)}")
    return drv, output


def continuity():
    ids = survivors() + [worker.succeed(boot).strip()]
    for role in ("worker", "evaluator"):
        worker.succeed(f"systemctl is-active hydra-fleet-{role}")
        ids.append(worker.succeed(f"systemctl show -P InvocationID hydra-fleet-{role}").strip())
    assert all(ids)
    return ids


def history(host, statement):
    return json.loads(host.succeed(query(statement, "reports", "-json")) or "[]")


def empty(host, authority):
    assert history(host, "SELECT authority FROM hydra_eval_authority") == [{"authority": authority}]
    for table in ("attempts", "reports", "prelaunch"):
        assert not history(host, f"SELECT invocation FROM hydra_eval_{table}")
    host.fail(f"test -e {state}/launches")


def check_capture(host, receipt, token, paths, index):
    offer = offers[index]
    authority = offer["authority"]
    invocation = str(receipt["invocation"])
    key = ("jobs", "fresh")[index]
    assert json.loads(bytes.fromhex(receipt["scope"])) == ["demo", ("hello", "fresh")[index]]
    assert bytes.fromhex(receipt["token"]) == token.encode() and bytes.fromhex(receipt["submission"]) == b"false"
    binding = json.loads(bytes.fromhex(receipt["binding"]))
    producer = binding["producer"]
    assert binding["evaluationPlacements"] == offers and producer["authority"] is None
    assert producer["profile"] == key and len(producer["operation"]) == 32
    source = b"\0hydra.jobset-operation.v1" + bytes(producer["operation"] + producer["journalSource"])
    assert history(host, "SELECT authority FROM hydra_eval_authority") == [{"authority": authority}]
    attempt, = history(host, """
        SELECT invocation, number, next_ordinal, hex(source) AS source, CAST(outcome AS TEXT) AS outcome
        FROM hydra_eval_attempts
    """)
    assert attempt == {"invocation": invocation, "number": "0", "next_ordinal": 1, "source": source.hex().upper(),
                       "outcome": '"completed"' if index else None}, attempt
    report, = history(host, "SELECT invocation, number, ordinal, CAST(report AS TEXT) AS job FROM hydra_eval_reports")
    assert report["invocation"] == invocation and report["number"] == "0" and report["ordinal"] == 0
    job = json.loads(report["job"])
    assert job["attrPath"] == ["greeting"] and (job["drvPath"], job["outputs"]["out"]) == paths

    descriptor = json.loads(controller.succeed(query(f"""
        SELECT CAST(g.descriptor AS TEXT) FROM hydra_resource_reserved_grants g
        JOIN hydra_resource_reserved_requests r USING(request_id,generation)
        WHERE request_id='{invocation}' AND generation='0' AND operation=winning_operation AND assignment='0'
          AND operation='{offer["operation"]}' AND claimant='{offer["claimant"]}'
          AND state='{"succeeded" if index else "pending"}' AND slot_held={1-index}
    """, mode="-list")))
    work = json.loads(descriptor["work"])
    assert work["authority"] == authority and work["requiresAuthority"] is True
    assert work["invocation"] == invocation and work["attempt"] == "0" and work["profile"] == key
    assert work["operation"] == producer["operation"] and work["profileBinding"].encode() == bytes(producer["journalSource"])
    evidence = json.loads(controller.succeed(query(
        f"SELECT CAST(evidence AS TEXT) FROM hydra_realization_intents WHERE invocation='{invocation}'",
        "registry", "-list")))
    assert evidence["headlessReport"] == selection | {
        "authority": authority, "invocation": invocation, "attempt": "0", "binding": source.hex(),
        "operation": offer["operation"], "assignment": "0", "ordinal": "0",
        "derivation": paths[0], "outputs": [["out", paths[1]]], "originStore": "daemon",
    }
    return producer["operation"]


def settlement(count):
    grants = query("""
        SELECT operation, claimant, slot_held, CAST(resource AS TEXT), units
        FROM hydra_resource_reserved_grants JOIN hydra_resource_reserved_charges
          USING(request_id, generation, operation) WHERE assignment IS NOT NULL ORDER BY operation
    """, mode="-list")
    expected = ["17|7|1|eval|1"] + ["18|8|0|eval2|1"] * (count - 1) + ["29|19|0|build|1"] * count
    cursors = query("SELECT operation,next_ordinal,report_count IS NULL FROM hydra_queue_report_cursor "
                    "ORDER BY operation", mode="-list")
    launches = query("SELECT state FROM hydra_resource_worker_launches", mode="-list")
    for command, rows in ((grants, expected), (cursors, ["17|1|1"] + ["18|1|0"] * (count - 1)),
                          (launches, ["retired-claimed"] * count)):
        answer = shlex.quote("\n".join(rows))
        controller.wait_until_succeeds(f'test "$({command})" = {answer}', timeout=timeout)
        assert controller.succeed(command).splitlines() == rows


def built(command, receipt, paths, contents):
    invocation = receipt["invocation"]
    ready = (f'.latest.id == {invocation} and .latest.builds[0].status == "succeeded" '
             'and .latest.builds[0].worker == "claimant 19"')
    if receipt != original:
        ready += ' and .latest.status == "succeeded"'
    caller.wait_until_succeeds(command + " | " + shlex.join([jq, "-e", ready]), timeout=timeout)
    run = json.loads(caller.succeed(command))["latest"]
    assert run["id"] == invocation
    build, = run["builds"]
    assert build["selection"] == selection and build["status"] == "succeeded" and build["worker"] == "claimant 19"
    assert (build["derivationPath"], build["reportedPath"]) == paths
    path = shlex.quote(paths[1])
    worker.succeed(f"nix-store --store daemon --verify-path {path}")
    controller.fail(f"nix-store --store daemon --verify-path {path}")
    assert worker.succeed(f"cat {path}/greeting.txt") == contents
    return run


def replay_form(post_body, target, receipt):
    assert caller.succeed(post_body).strip().splitlines()[-1] == f"303 {target}"
    page = caller.succeed(shlex.join([*html, "-f", target]))
    assert f"This request was already registered as run {receipt['invocation']}." in page, page


def lost():
    replay_form(post, original_url, original)
    run = built(detail, original, early, "Hello from Hydra!\n")
    assert run["status"] == run["evaluation"]["status"] == "pending", run
    assert "wrong evaluator authority" in run["evaluation"]["message"], run
    empty(primary, replacement["authority"])
    assert continuity() == alive


start_all()
with subtest("Pin two distinct evaluator offers and one builder before any registration"):
    for node in (controller, primary, worker):
        node.wait_for_unit("multi-user.target", timeout=timeout)
        node.wait_for_unit("nix-daemon.socket", timeout=timeout)
        node.succeed(shlex.join(["nix-store", "--store", "daemon", "--verify-path", fresh_jobs, fresh_greeting]))
    primary.succeed("test $(stat -f -c %T /var/lib/hydra-fleet) = tmpfs")
    routes = [provision(primary, primary_ip), provision(worker, worker_ip)]
    assert routes[0]["authority"] != routes[1]["authority"]
    offers, old_jobs = configure()
    # The first evaluation is remote from the builder. Stage its derivation
    # there, but keep the spare's distinct derivation and both outputs cold.
    early = instantiate(worker, old_jobs)
    fresh_paths = instantiate(controller, fresh_jobs)
    assert early[0] != fresh_paths[0] and early[1] != fresh_paths[1]
    for path in fresh_paths:
        worker.fail(f"test -e {shlex.quote(path)}")
    start(controller, "control")
    controller.wait_until_succeeds(f"{curl} -fsS http://127.0.0.1:3003/jobset/demo/hello", timeout=timeout)
    lineage, scope = initialize(controller, "authority").split()
    start(controller, "authority")
    worker.wait_for_open_port(18075, addr=controller_ip, timeout=timeout)
    initialize(worker, "worker", controller_ip, lineage, scope)
    start(worker, "worker")
    controller.wait_for_open_port(18070, addr=worker_ip, timeout=timeout)
    wait_for_frontend(first, first_probe)
    wait_for_frontend(second, second_probe)
    first.wait_until_succeeds(owns, timeout=timeout)
    second.wait_until_fails(owns, timeout=timeout)
    caller.wait_until_succeeds(detail, timeout=timeout)
    assert not records()

with subtest("Keep the first evaluator charged after one selected report and its early build"):
    original_url = url
    token, post = form()
    assert caller.succeed(post).split() == ["withheld-redirect", "502"]
    original, = records()
    first.crash()
    second.wait_until_succeeds(owns, timeout=timeout)
    run = built(detail, original, early, "Hello from Hydra!\n")
    assert run["status"] == run["evaluation"]["status"] == "pending", run
    assert run["evaluation"]["message"] == "The evaluator journal remains open"
    settlement(1)
    alive = continuity()
    committed = snapshot()
    assert all(committed.values())
    old_boot = primary.succeed(boot).strip()
    pid = primary.succeed(f"cat {state}/launches").strip()
    reader = primary.succeed("systemctl show -P MainPID hydra-fleet-evaluator").strip()
    assert pid.isdecimal() and int(reader) > 1
    gate = capture_gate(pid, reader)
    primary.wait_until_succeeds(gate, timeout=timedelta(seconds=10))
    primary.fail(capture_gate(pid, "1"))
    controller.succeed(probe, primary_probe)
    empty(worker, routes[1]["authority"])
    original_operation = check_capture(primary, original, token, early, 0)
    primary.succeed(gate)
    primary.crash()

with subtest("The replacement listener cannot use the lost authority or release its grant"):
    controller.fail(primary_probe)
    assert caller.succeed(post).strip().splitlines()[-1] == f"303 {original_url}"
    assert snapshot() == committed and continuity() == alive
    primary.start()
    primary.wait_for_unit("multi-user.target", timeout=timeout)
    assert primary.succeed(boot).strip() != old_boot
    primary.succeed(f"test ! -e {state}")
    replacement = provision(primary, primary_ip)
    assert replacement["authority"] not in [route["authority"] for route in routes]
    controller.succeed(primary_probe)
    lost()
    empty(worker, routes[1]["authority"])
    assert snapshot() == committed and records() == [original]

with subtest("Only the spare can admit, evaluate and build the distinct fresh jobset"):
    url = f"{origin}/jobset/demo/fresh"
    fresh_detail = shlex.join([*http, "-f", "-H", "Accept: application/json", url])
    fresh_token, fresh_post = form()
    assert fresh_token != token
    for path in fresh_paths:
        worker.fail(f"test -e {shlex.quote(path)}")
    assert caller.succeed(fresh_post).strip().splitlines()[-1] == f"303 {url}"
    retained, fresh = records()
    assert retained == original and fresh["invocation"] > original["invocation"]
    run = built(fresh_detail, fresh, fresh_paths, "Hello from the spare!\n")
    assert run["status"] == run["evaluation"]["status"] == "succeeded", run
    assert run["builds"][0]["outputPath"] == fresh_paths[1]
    settlement(2)
    assert check_capture(worker, fresh, fresh_token, fresh_paths, 1) != original_operation
    assert worker.succeed(f"cat {state}/launches").strip().isdecimal()
    updated = snapshot()
    for table, rows in committed.items():
        assert updated[table][:len(rows)] == rows, table
    replay_form(fresh_post, url, fresh)
    lost()
    assert snapshot() == updated and records() == [original, fresh]
