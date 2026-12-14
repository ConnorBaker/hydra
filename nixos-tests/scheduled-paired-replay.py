def check_replay(machine, post, url, invocation):
    cookies = f"{state}/replay-cookies"
    machine.succeed(f"rm -f {cookies}")
    assert machine.succeed(post + " " + shlex.join(["-c", cookies])) == f"303 {url}"
    page = machine.succeed(shlex.join([tools["curl"], "-fsS", "--max-time", "10", "-b", cookies,
                                       "-H", "Accept: text/html", url]))
    assert f"This request was already registered as run {invocation}." in page
    return page


def submit_and_restart(machine, producer, post, url, detail, invocation, token, *, replay=True):
    if invocation == 1:
        records = "SELECT invocation,CAST(trigger AS TEXT),hex(scope),hex(submission),hex(binding) FROM hydra_jobset_runs"
        send = r"""
import http.client, socket, sqlite3, sys
from urllib.parse import urljoin

origin, url, token, database, query, invocation = sys.argv[1:]
path = url.removeprefix(origin)
form = "triggerId=" + token
host = origin.removeprefix("http://")
# One small POST can be sent in full before we accept it on loopback.
with socket.create_server(("127.0.0.1", 0)) as listener:
    client = http.client.HTTPConnection(*listener.getsockname(), timeout=10)
    client.request("POST", path, form, {
        "Host": host, "Origin": origin, "Referer": url, "Accept": "text/html",
        "Content-Type": "application/x-www-form-urlencoded",
    })
    peer, _ = listener.accept()
    with peer, peer.makefile("rb") as stream:
        peer.settimeout(10)
        assert stream.readline() == f"POST {path} HTTP/1.1\r\n".encode()
        headers = http.client.parse_headers(stream)
        body = stream.read(int(headers["Content-Length"]))
        assert body == form.encode()
        upstream = http.client.HTTPConnection(host, timeout=10)
        upstream.request("POST", path, body, dict(headers))
        with upstream.getresponse() as reply:
            location = reply.getheader("Location")
            assert reply.status == 303 and location and urljoin(url, location) == url
            reply.read()
        upstream.close()
        db = sqlite3.connect(f"file:{database}?mode=ro", uri=True)
        (row,) = db.execute(query).fetchall()
        db.close()
        assert row[:2] == (int(invocation), token)
    # The peer closed without forwarding any part of the confirmed reply.
    try:
        client.getresponse()
    except http.client.RemoteDisconnected:
        print("|".join(map(str, row)))
    else:
        raise AssertionError("client received the dropped redirect")
"""
        instance = "systemctl show scheduled-web -p InvocationID --value"
        previous = machine.succeed(instance).strip()
        assert read(machine, registry, records) == ""
        command = [tools["python"], "-c", send, origin, url, token, registry, records, str(invocation)]
        original = machine.succeed(shlex.join(command), timeout=timeout).strip()
        assert read(machine, registry, records) == original and not launches(producer)
        machine.succeed("systemctl restart scheduled-web", timeout=timeout)
        current = machine.succeed(instance).strip()
        assert previous and current and previous != current
        machine.wait_until_succeeds(detail, timeout=timeout)
        latest = json.loads(machine.succeed(detail))["latest"]
        assert latest["id"] == invocation
        assert read(machine, registry, records) == original
        if replay:
            check_replay(machine, post, url, invocation)
        else:
            assert latest["status"] == "pending" and not latest["builds"], latest
            assert read(machine, ledger, "SELECT count(*) FROM hydra_resource_reserved_grants") == "0"
            machine.succeed(f"test ! -s {state}/builds")
        assert read(machine, registry, records) == original and not launches(producer)
    else:
        for _ in range(2):
            assert machine.succeed(post) == f"303 {url}"


def replay_snapshot(machine, producer):
    # SQLite quote mode preserves the exact blobs, including report newlines.
    # Compare by row identity even if SQLite changes its traversal order.
    def rows(host, database, table):
        command = shlex.join([sqlite, "-readonly", "-quote", "-cmd", ".timeout 5000", database,
                              f"SELECT * FROM hydra_{table}"])
        return set(host.succeed(command, timeout=timeout).splitlines())

    return {
        "runs": rows(machine, registry, "jobset_runs"),
        "intents": rows(machine, registry, "realization_intents"),
        "requests": rows(machine, ledger, "resource_reserved_requests"),
        "grants": rows(machine, ledger, "resource_reserved_grants"),
        "launches": rows(machine, ledger, "resource_worker_launches"),
        "executions": rows(machine, ledger, "resource_worker_executions"),
        "attempts": rows(producer, journal, "eval_attempts"),
        "reports": rows(producer, journal, "eval_reports"),
        "builds": machine.succeed(f"cat {state}/builds").splitlines(),
        "producers": launches(producer),
    }


def run_url(machine, url, run):
    binding = read(machine, registry, "SELECT CAST(binding AS TEXT) FROM hydra_jobset_runs "
                   f"WHERE invocation={run['id']}")
    return f"{url}/run/{json.loads(binding)['producer']['historyEpoch']}/{run['id']}"


def check_run_links(machine, url, original, fresh):
    first = run_url(machine, url, original)
    latest = run_url(machine, url, fresh)
    curl = [tools["curl"], "-sS", "--max-time", "10", "-H", "Accept: application/json"]
    for link, expected in ((first, original), (latest, fresh)):
        # A historical lookup may start a fresh accounting check even with both worker replies.
        command = shlex.join(curl + ["-f", link])
        deadline = time.monotonic() + timeout.total_seconds()
        while True:
            page = machine.succeed(command)
            observed = json.loads(page)
            assert observed["id"] == expected["id"], observed
            if observed["status"] != "pending" and page.count(worker_message) == len(selections):
                break
            assert time.monotonic() < deadline, observed
            time.sleep(0.2)
        assert observed == expected, observed
    # The newer epoch cannot select the original run, even though both runs exist.
    crossed = latest.rsplit("/", 1)[0] + f"/{original['id']}"
    assert machine.succeed(shlex.join(curl + ["-o", "/dev/null", "-w", "%{http_code}", crossed])) == "404"


def replay_original(machine, producer, first, second):
    post, url, detail, original, before = first
    fresh_post, fresh_url, fresh_detail, fresh, after = second
    assert url == fresh_url and detail == fresh_detail and post != fresh_post
    assert original["id"] != fresh["id"]
    for key, previous in before.items():
        current = after[key]
        if key in ("builds", "producers"):
            assert previous == current[:len(previous)], key
        else:
            assert previous <= current, key
    page = check_replay(machine, post, url, original["id"])
    assert f"<h3>Run {fresh['id']}</h3>" in page
    for command in ("reconcile", "execute-evaluations", "execute-realizations"):
        machine.succeed(scheduler(command), timeout=timeout)
    observed = json.loads(result_page(machine, detail))
    assert observed["latest"] == fresh and observed["source"] == fresh["source"]
    if compare_wake:
        check_run_links(machine, url, original, fresh)
    assert replay_snapshot(machine, producer) == after


def recover_producer(machine, producer, authority, invocation, post, url, retained):
    # The producer has sealed both reports. The controller has admitted
    # only the first one and still charges the original evaluator.
    boot = "cat /proc/sys/kernel/random/boot_id"
    previous = producer.succeed(boot).strip()
    identity = "SELECT authority FROM hydra_eval_authority"
    assert read(producer, journal, identity) == authority
    history = replay_snapshot(machine, producer)
    assert len(history["reports"]) == 2 and len(history["intents"]) == 1
    assert len(history["producers"]) == len(history["builds"]) == 1
    held = ("SELECT slot_held FROM hydra_resource_reserved_grants "
            f"WHERE request_id='{invocation}' AND operation='17'")
    assert read(machine, ledger, held) == "1" and charge(machine, invocation, "17") == "eval|1"
    producer.succeed("journalctl --sync && sync", timeout=timeout)
    start = time.monotonic()
    producer.crash()
    # The browser route and the worker remain on the original controller.
    # Do not follow the redirect into an evaluator read until recovery.
    assert machine.succeed(post) == f"303 {url}"
    assert read(machine, ledger, held) == "1"
    check_handover(machine, retained)
    assert selected_closure(machine, retained.output) == retained.closure

    producer.start()
    producer.wait_for_unit("multi-user.target", timeout=timeout)
    current = producer.succeed(boot).strip()
    assert previous and current and previous != current
    assert read(producer, journal, identity) == authority
    assert replay_snapshot(machine, producer) == history
    producer.succeed("systemctl start scheduled-cache scheduled-evaluator", timeout=timeout)
    for port in (tools["cachePort"], tools["evaluatorPort"]):
        producer.wait_for_open_port(port, timeout=timeout)
    check_replay(machine, post, url, invocation)
    assert replay_snapshot(machine, producer) == history
    print(f"Recovered evaluator for run {invocation} in {time.monotonic() - start:.2f}s "
          "with original reports and outstanding grant", flush=True)
