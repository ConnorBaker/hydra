# Observe the production Perl client's own replies, one browser operation at a time.
from base64 import urlsafe_b64encode

gateway_log = f"{state}/gateway.jsonl"
jobset_api = "http://127.0.0.1:8089/api/v1/jobsets/demo/main"


def check_submissions(host, invocation, token):
    records = map(json.loads, host.succeed(f"cat {gateway_log}").splitlines())
    first, again = [record for record in records if record[0] == "POST"]
    for record, replayed in ((first, False), (again, True)):
        method, url, body, status, raw = record
        assert (method, url, status) == ("POST", jobset_api + "/trigger", 202)
        command = json.loads(body)
        assert command["force"] is False and command == {"force": False, "triggerId": token}
        receipt = json.loads(raw)
        assert receipt["accepted"] is True and receipt["durable"] is True
        assert receipt["replayed"] is replayed and type(receipt["runId"]) is int
        assert receipt["runId"] == invocation, receipt


def check_rendered_run(page, url, epoch, run):
    invocation = run["id"]
    assert f'Run {invocation} of jobset <a href="{url}">demo/main</a>' in " ".join(page.split())
    assert f'<dt>Run source</dt><dd><code>{run["source"]}</code>' in page
    rows = [r for r in re.findall(r"<tr>(.*?)</tr>", page, re.S) if 'class="gateway-path"' in r]
    assert len(rows) == len(run["builds"]) == 2
    verified = 0
    for build in run["builds"]:
        selection = build["selection"]
        key = json.dumps([selection["name"], selection["output"]], separators=(",", ":")).encode()
        token = urlsafe_b64encode(key).decode().rstrip("=")
        href = f'href="{url}/build/{epoch}/{invocation}/{token}"'
        (row,) = [r for r in rows if href in r]
        rows.remove(row)
        label = "&quot;early.job&quot;" if selection["name"] == ["early.job"] else "early.job"
        assert f"<code>{label}</code>" in row
        assert re.search(r'title="Build details">\s*dev\s*</a>', row)
        status = "succeeded (recorded)" if build["publication"] else "succeeded"
        assert re.search(r"<td>" + re.escape(status) + r"\s*<", row)
        assert f'<td data-field="Realization worker">{build["worker"]}</td>' in row
        (cell,) = re.findall(r'<td class="gateway-path">(.*?)</td>', row, re.S)
        assert f'<code>{build["outputPath"]}</code>' in cell
        if build["publication"]:
            verified += 1
            assert f'Publication destination <strong>{build["publication"]["destination"]}</strong>' in cell
            assert "Current retention verified for this read" in cell
        else:
            assert "Recorded realization path" in cell
    assert page.count("Current retention verified") == page.count("Publication destination") == verified
    assert page.count(worker_message) == 2 - verified


def trace_history(host, replay, row, destination):
    _, url, _, original, _ = replay
    invocation = original["id"]
    link = run_url(host, url, original)
    epoch = link.split("/")[-2]
    assert row.selection["invocation"] == str(invocation)
    expected = original | {"builds": [b.copy() for b in original["builds"]]}
    selection = {"name": row.selection["job"], "output": row.selection["output"]}
    (chosen,) = [b for b in expected["builds"] if b["selection"] == selection]
    assert chosen["outputPath"] == row.output and chosen["message"] == worker_message
    if destination:
        chosen["message"] = None
        chosen["publication"] = {"destination": destination, "retained": True, "message": None}
    command = shlex.join([tools["curl"], "-fsS", "--max-time", "10", "-H", "Accept: text/html", link])
    deadline = time.monotonic() + timeout.total_seconds()
    while True:
        page = host.succeed(f": > {gateway_log} && " + command)
        record, restart_check = map(json.loads, host.succeed(f"cat {gateway_log}").splitlines())
        assert record[:4] == ["GET", f"{jobset_api}/runs/{epoch}/{invocation}", "", 200]
        assert restart_check[:4] == ["GET", jobset_api, "", 200]
        body = json.loads(record[4])
        assert (body["project"], body["name"], body["epoch"]) == ("demo", "main", epoch)
        assert body["selections"] == selections and body["run"]["id"] == invocation
        # A busy optional route can omit a result. Never accept a different
        # publication, or join a partial read to a later successful response.
        published = [b for b in body["run"]["builds"] if b["publication"] is not None]
        if published:
            assert destination and published == [chosen], body
        if body["run"] == expected:
            check_rendered_run(page, url, epoch, expected)
            print(f"Perl run {epoch}/{invocation} {selection!r} verified destination {destination}", flush=True)
            return
        assert time.monotonic() < deadline, (body, expected)
        time.sleep(0.2)


def issue_additional(host, row, route, directory, cache_env, path):
    configure(host, path + ".request", {
        "receiver": route["receiver"], "directory": directory, "source": row.reference,
        "history": row.grant["history"], "scope": row.grant["scope"], "selection": row.selection,
    })
    configure(host, path + ".receipt", json.loads(row.receipt))
    host.succeed(shlex.join(["env", cache_env, tools["worker"], "--issue-named", f"{boundary}/worker.json",
                             f"{state}/retained", path + ".request", path + ".receipt", path]), timeout=timeout)
    exported = host.succeed(f"cat {path}")
    order = json.loads(exported)
    assert all(order[key] == value for key, value in row.grant.items())
    assert order["source"] == row.reference and order["receipt"] == json.loads(row.receipt)
    return exported


def trace_revisions(transfer, browser, deliveries, foreign):
    host, dest = transfer.host, transfer.dest
    first, later = transfer.row, transfer.later
    receiver = transfer.sender["receiver"]
    job = tuple(first.selection["job"])
    assert tuple(later.selection["job"]) == job and first.output != later.output
    other, wrong = foreign[job]
    assert other["invocation"] == first.selection["invocation"] and other["trigger"] != first.selection["trigger"]
    for field in ("history", "scope", "source"):
        assert wrong["order"][field] != transfer.order[field]
    check_receipt(json.dumps(wrong["report"]), first.output, first.closure)
    # Timer recovery removed the public export. Give the read-only CLI
    # the same order separately so a missing file cannot explain refusal.
    order = f"{state}/browser-order.json"
    configure(host, order, transfer.order)
    ack = f"{state}/browser-ack.json"
    config = f"{state}/gateway.json"
    host.succeed(f"cp {config} {config}.original && cp {transfer.ack} {ack} && "
                 f"cp {transfer.ack}.publication {ack}.publication && touch {ack}.lock")
    saved = json.loads(host.succeed(f"cat {ack}"))
    assert saved["report"]["reference"] != wrong["report"]["reference"]

    def reopen():
        host.succeed("systemctl restart scheduled-web", timeout=timeout)
        host.wait_for_open_port(3000, addr="127.0.0.1", timeout=timeout)

    def check(replay, revision, row, path):
        (delivery,) = [d for d in deliveries if d.build == row]
        direct = results[alternate_case, revision]["closures"][job]
        assert selected_closure(dest, row.output) == direct == row.closure
        event = json.loads(host.succeed(f"cat {path}.publication"))
        assert event["request"]["selection"] == row.selection
        run = row.selection["invocation"]
        binding = read(host, registry, "SELECT CAST(binding AS TEXT) FROM hydra_jobset_runs "
                       f"WHERE invocation={run} AND CAST(trigger AS TEXT)='{row.selection['trigger']}'")
        assert event["registration"] == json.loads(binding)
        request = row.grant["request"]
        assert str(event["citation"]["request"]) == request
        intent = read(host, registry, "SELECT CAST(evidence AS TEXT) FROM hydra_realization_intents "
                      f"WHERE invocation='{run}' AND attempt_number='0' AND request_id={int(request) - 2**63}")
        assert event["evidence"] == json.loads(intent)["headlessReport"]
        assert event["winner"]["path"] == row.output
        admission, _ = builder_join(host, builder, f"{request}-0-0")
        assert event["order"]["descriptor"] == admission["descriptor"]
        pair = json.loads(host.succeed(f"cat {path}"))
        assert pair["order"] == event["order"]
        check_receipt(json.dumps(pair["report"]), row.output, direct, delivery.token)
        gateway = json.loads(host.succeed(f"cat {config}"))
        entry = {k: row.selection[k] for k in ("project", "jobset", "invocation", "job", "output")}
        gateway["remote"]["namedPublication"]["acknowledgements"] = [entry | {"path": path}]
        configure(host, config, gateway)
        reopen()
        trace_history(host, replay, row, receiver)

    active = "delivery-readback"
    try:
        check(browser[0], "one", first, ack)
        # Leave the timer's ACKs untouched. Keep the selected order,
        # issuance, worker and receiver live while changing only the report.
        configure(host, ack + ".new", saved | {"report": wrong["report"]})
        host.succeed(f"mv {ack}.new {ack}")
        try:
            refused(host, [*transfer.check[:-2], order, ack], "destination retention reference mismatch")
            trace_history(host, browser[0], first, None)
        finally:
            host.succeed(f"cp {transfer.ack} {ack}.new && mv {ack}.new {ack}")
        trace_history(host, browser[0], first, receiver)
        dest.succeed("systemctl stop delivery-readback", timeout=timeout)
        dest.succeed(shlex.join(["systemd-run", "--unit=later-readback", *transfer.later_listener]))
        active = "later-readback"
        dest.wait_for_open_port(transfer.sender["port"], addr=transfer.address, timeout=timeout)
        # The second closure was installed manually. Probe with niks3 offline.
        deliver = [*transfer.deliver[:-2], transfer.later_path, transfer.later_ack]
        retain_selected(host, deliver, later.output, later.closure)
        check(browser[1], "two", later, transfer.later_ack)
    finally:
        host.succeed(f"mv {config}.original {config}")
        dest.succeed(f"systemctl stop {active}", timeout=timeout)
        reopen()
