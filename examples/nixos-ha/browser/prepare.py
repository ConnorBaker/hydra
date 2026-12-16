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


def evaluation_history(receipts, unfinished=None):
    def read(query):
        return json.loads(worker.succeed(shlex.join([
            sqlite, "-readonly", "-json", "-cmd", ".timeout 5000", f"{state}/reports.sqlite", query,
        ])) or "[]")

    assert read("SELECT authority FROM hydra_eval_authority") == [{"authority": journal}]
    assert not read("PRAGMA foreign_key_check")
    assert not read("SELECT invocation FROM hydra_eval_prelaunch")
    attempts = read("""
        SELECT invocation, number, hex(source) AS source, next_ordinal, CASE WHEN outcome IS NOT NULL THEN hex(outcome) END AS outcome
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
        if row == unfinished:
            assert attempt["outcome"] is None
        else:
            assert bytes.fromhex(attempt["outcome"]) == b'"completed"'
        assert attempt["invocation"] == str(row["invocation"]) and attempt["number"] == "0"
        assert attempt["next_ordinal"] == "1" and report["invocation"] == attempt["invocation"]
        assert report["ordinal"] == report["number"] == "0"
        job = json.loads(bytes.fromhex(report["report"]))
        assert job["attrPath"] == ["greeting"] and job["drvPath"] == paths[0]
        assert job["outputs"] == {"out": paths[1]}
    return attempts, reports


def configure_capture(machine, name, expression, gate: str = gated_iets):
    if not gate:
        return
    path = f"{state}/{name}.json"
    command = shlex.join([jq, "--arg", "gate", gate, expression, path])
    machine.succeed(f"{command} > /run/config.json && cat /run/config.json > {path}")


start_all()
with subtest("Provision the fixed scheduler and the remote evaluator and builder"):
    worker.wait_for_unit("multi-user.target")
    controller.wait_for_unit("multi-user.target")
    journal = initialize(worker, "evaluator")
    configure_capture(worker, "evaluator", ".iets = $gate")
    start(worker, "evaluator")
    controller.wait_for_open_port(18060, addr=worker_ip, timeout=timeout)
    initialize(controller, "controller", worker_ip, journal)
    # Configure spare capacity before either ledger or scope pins exist.
    limits = '(.resourceLimits[] | select(.name == "eval").maximum) = 2'
    configure_capture(controller, "queue", limits)
    configure_capture(controller, "gateway", ".remote.evaluator.iets = $gate | .remote.namedQueue |= (" + limits + ")")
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
