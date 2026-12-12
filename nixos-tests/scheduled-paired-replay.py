def check_replay(machine, post, url, invocation):
    cookies = f"{state}/replay-cookies"
    machine.succeed(f"rm -f {cookies}")
    assert machine.succeed(post + " " + shlex.join(["-c", cookies])) == f"303 {url}"
    page = machine.succeed(shlex.join([tools["curl"], "-fsS", "--max-time", "10", "-b", cookies,
                                       "-H", "Accept: text/html", url]))
    assert f"This request was already registered as run {invocation}." in page
    return page


def submit_and_restart(machine, producer, post, url, detail, invocation, token):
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
        assert json.loads(machine.succeed(detail))["latest"]["id"] == invocation
        assert read(machine, registry, records) == original
        check_replay(machine, post, url, invocation)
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
    assert replay_snapshot(machine, producer) == after
