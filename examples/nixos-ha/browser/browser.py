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


with subtest("A new form creates a second run on the same remote worker"):
    fresh_token, fresh_post = form()
    assert fresh_token != token
    assert caller.succeed(fresh_post).strip().splitlines()[-1] == f"303 {url}"
    retained, fresh = records()
    assert retained == original and fresh["invocation"] > retained["invocation"]
    verify(fresh, fresh_token)
    assert completed(fresh["invocation"]) == paths
    assert records() == [original, fresh]
