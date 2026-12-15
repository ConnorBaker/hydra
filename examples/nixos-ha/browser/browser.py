state = "/var/lib/hydra-fleet/data"
timeout = timedelta(minutes=2)
url = f"{origin}/jobset/demo/hello"
cookies = "/run/browser-cookies"
http = [curl, "-sS", "--max-time", "15", "--cookie-jar", cookies, "--cookie", cookies]
html = [*http, "-H", "Accept: text/html"]
detail = shlex.join([*http, "-f", "-H", "Accept: application/json", url])


def initialize(machine, role, *args):
    return machine.succeed(shlex.join([
        "runuser", "--user", "hydra-fleet", "--", "hydra-init-two-hosts", role, state, *args,
    ])).strip()


def start(machine, role):
    machine.succeed(f"systemctl start hydra-fleet-{role}.service")
    machine.wait_for_unit(f"hydra-fleet-{role}.service", timeout=timeout)


def form():
    page = caller.succeed(shlex.join([*html, "-f", url]))
    found = re.search(r'<form method="post"\s+action="([^"]+)">\s*'
                      r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', page)
    assert found and "Evaluate jobset" in page, page
    action = urljoin(url, unescape(found[1]))
    assert action == url, action
    token = found[2]
    # Keep the exact action, headers and encoded body for replay. A new form is fresh work.
    post = shlex.join([*html, "-H", f"Origin: {origin}", "--referer", url, "--data-binary",
                       f"triggerId={token}", "-w", "\\n%{http_code} %{redirect_url}", action])
    return token, post


def records():
    query = """
        SELECT invocation, hex(scope) AS scope, hex(trigger) AS token,
               hex(submission) AS submission, hex(binding) AS binding
        FROM hydra_jobset_runs ORDER BY invocation
    """
    return json.loads(controller.succeed(shlex.join([
        sqlite, "-readonly", "-json", "-cmd", ".timeout 5000", f"{state}/registry.sqlite", query,
    ])) or "[]")


def verify(row, token):
    assert json.loads(bytes.fromhex(row["scope"])) == ["demo", "hello"]
    assert bytes.fromhex(row["token"]) == token.encode()
    assert bytes.fromhex(row["submission"]) == b"false"
    producer = json.loads(bytes.fromhex(row["binding"]))["producer"]
    assert producer["authority"] == journal and producer["profile"] == "jobs"


def completed(invocation):
    query = f'.latest.id == {invocation} and .latest.status == "succeeded" and .latest.builds[0].worker != null'
    caller.wait_until_succeeds(detail + " | " + shlex.join([jq, "-e", query]), timeout=timeout)
    run = json.loads(caller.succeed(detail))["latest"]
    assert run["id"] == invocation and run["evaluation"]["status"] == "succeeded", run
    build, = run["builds"]
    assert build["status"] == "succeeded" and build["worker"] == "claimant 19", build
    assert build["selection"] == {"name": ["greeting"], "output": "out"}, build
    assert build["outputPath"] and build["outputPath"] == build["reportedPath"], build
    path = shlex.quote(build["outputPath"])
    worker.succeed(f"nix-store --store daemon --verify-path {path}")
    controller.fail(f"nix-store --store daemon --verify-path {path}")
    assert worker.succeed(f"cat {path}/greeting.txt") == "Hello from Hydra!\n"
    return build["derivationPath"], build["outputPath"]


def settled(count):
    grants = shlex.join([sqlite, "-readonly", "-cmd", ".timeout 5000", f"{state}/ledger.sqlite",
                         "SELECT operation, slot_held FROM hydra_resource_reserved_grants ORDER BY operation"])
    expected = "\n".join(["17|0"] * count + ["29|0"] * count)
    controller.wait_until_succeeds(f'test "$({grants})" = {shlex.quote(expected)}', timeout=timeout)


def evaluation_history(receipts):
    def read(query):
        return json.loads(worker.succeed(shlex.join([
            sqlite, "-readonly", "-json", "-cmd", ".timeout 5000", f"{state}/reports.sqlite", query,
        ])) or "[]")

    assert read("SELECT authority FROM hydra_eval_authority") == [{"authority": journal}]
    assert not read("PRAGMA foreign_key_check")
    assert not read("SELECT invocation FROM hydra_eval_prelaunch")
    attempts = read("""
        SELECT invocation, number, hex(source) AS source, next_ordinal, hex(outcome) AS outcome
        FROM hydra_eval_attempts ORDER BY length(invocation), invocation
    """)
    reports = read("""
        SELECT invocation, number, ordinal, hex(report) AS report
        FROM hydra_eval_reports ORDER BY length(invocation), invocation, length(ordinal), ordinal
    """)
    operations = set()
    for row, attempt, report in zip(receipts, attempts, reports, strict=True):
        producer = json.loads(bytes.fromhex(row["binding"]))["producer"]
        operation = bytes(producer["operation"])
        assert len(operation) == 32 and operation not in operations
        operations.add(operation)
        source = b"\0hydra.jobset-operation.v1" + operation + bytes(producer["journalSource"])
        assert bytes.fromhex(attempt["source"]) == source
        assert bytes.fromhex(attempt["outcome"]) == b'"completed"'
        assert attempt["invocation"] == str(row["invocation"]) and attempt["number"] == "0"
        assert attempt["next_ordinal"] == "1" and report["invocation"] == attempt["invocation"]
        assert report["ordinal"] == report["number"] == "0"
        job = json.loads(bytes.fromhex(report["report"]))
        assert job["attrPath"] == ["greeting"] and job["drvPath"] == paths[0]
        assert job["outputs"] == {"out": paths[1]}
    return attempts, reports


start_all()
with subtest("Provision the fixed scheduler and the remote evaluator and builder"):
    worker.wait_for_unit("multi-user.target")
    controller.wait_for_unit("multi-user.target")
    journal = initialize(worker, "evaluator")
    start(worker, "evaluator")
    controller.wait_for_open_port(18060, addr=worker_ip, timeout=timeout)
    initialize(controller, "controller", worker_ip, journal)
    start(controller, "control")
    controller.wait_until_succeeds(f"{curl} -fsS http://127.0.0.1:3003/jobset/demo/hello", timeout=timeout)
    history, scope = initialize(controller, "authority").split()
    start(controller, "authority")
    worker.wait_for_open_port(18075, addr=controller_ip, timeout=timeout)
    initialize(worker, "worker", controller_ip, history, scope)
    start(worker, "worker")
    controller.wait_for_open_port(18070, addr=worker_ip, timeout=timeout)
    for edge, probe in ((first, first_probe), (second, second_probe)):
        wait_for_frontend(edge, probe)
        edge.wait_until_succeeds(shlex.join([
            curl, "-fsS", "-H", "Host: " + origin.removeprefix("http://"),
            "http://127.0.0.1:3004/jobset/demo/hello",
        ]), timeout=timeout)
    first.wait_until_succeeds(owns, timeout=timeout)
    second.wait_until_fails(owns, timeout=timeout)
    caller.wait_until_succeeds(detail, timeout=timeout)
    assert caller.succeed(f"{curl} -sS -o /dev/null -w '%{{http_code}}' "
                          f"http://{controller_ip}:18093/api/v1/jobsets") == "403"
    assert caller.succeed(shlex.join([
        curl, "-sS", "-o", "/dev/null", "-w", "%{http_code}", "-H", "Host: wrong.invalid", url,
    ])) == "403"
    assert records() == []


with subtest("Withhold the redirect after registration and crash the answering web host"):
    token, post = form()
    assert caller.succeed(post).split() == ["withheld-redirect", "502"]
    original, = records()
    verify(original, token)
    first.crash()
    second.wait_until_succeeds(owns, timeout=timeout)
    caller.wait_until_succeeds(detail, timeout=timeout)


with subtest("Retry identical form bytes through the surviving Perl frontend"):
    assert caller.succeed(post).strip().splitlines()[-1] == f"303 {url}"
    page = caller.succeed(shlex.join([*html, "-f", url]))
    assert f"This request was already registered as run {original['invocation']}." in page, page
    assert records() == [original]
    paths = completed(original["invocation"])


if execution_recovery:
    with subtest("Replay through the same VIP while the evaluator and worker guest is off"):
        settled(1)
        before = evaluation_history([original])
        boot = "cat /proc/sys/kernel/random/boot_id"
        previous = worker.succeed(boot).strip()
        worker.succeed("sync")
        worker.crash()
        # Span two 2s health intervals before the retry. Do not follow the
        # redirect into a live journal observation until the guest returns.
        second.succeed("sleep 6")
        second.succeed(owns)
        assert caller.succeed(post).strip().splitlines()[-1] == f"303 {url}"
        assert records() == [original]
        settled(1)

    with subtest("Boot the retained execution disk without provisioning either fleet unit"):
        worker.start()
        worker.wait_for_unit("multi-user.target", timeout=timeout)
        current = worker.succeed(boot).strip()
        assert current and previous and current != previous
        for role, port in (("evaluator", 18060), ("worker", 18070)):
            worker.wait_for_unit(f"hydra-fleet-{role}.service", timeout=timeout)
            controller.wait_for_open_port(port, addr=worker_ip, timeout=timeout)
        assert evaluation_history([original]) == before
        worker.succeed(f"nix-store --store daemon --verify-path {shlex.quote(paths[1])}")
        page = caller.succeed(shlex.join([*html, "-f", url]))
        assert f"This request was already registered as run {original['invocation']}." in page, page
        assert records() == [original]


with subtest("A new form creates a second run on the same remote worker"):
    fresh_token, fresh_post = form()
    assert fresh_token != token
    assert caller.succeed(fresh_post).strip().splitlines()[-1] == f"303 {url}"
    retained, fresh = records()
    assert retained == original and fresh["invocation"] > retained["invocation"]
    verify(fresh, fresh_token)
    assert completed(fresh["invocation"]) == paths
    assert records() == [original, fresh]
    if execution_recovery:
        settled(2)
        after = evaluation_history([original, fresh])
        for previous_rows, rows in zip(before, after, strict=True):
            assert rows[:len(previous_rows)] == previous_rows
