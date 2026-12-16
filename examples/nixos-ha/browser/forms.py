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
