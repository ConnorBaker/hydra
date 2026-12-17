# Only the loopback gateway stops making progress. Both reconcilers
# remain eligible to settle the original charge and admit new work.
def gateway_process(app):
    pid = int(app.succeed(f"systemctl show -P MainPID {gateway_service}"))
    assert pid > 1
    return pid, active(app, *stack)


def browser_asset():
    code = victim.succeed(shlex.join([tools["curl"], "-q", "--noproxy", "*", "-fsS", "--max-time", "3",
                                      "-w", "%{http_code}", "-o", "/dev/null", "-H", "Host: " + browser.split("//")[1],
                                      "http://127.0.0.1:3004/static/css/hydra.css"]))
    assert code == "200", code


def stalled_gateway(processes):
    pid = processes[0][0]
    assert [gateway_process(app) for app in apps] == processes
    victim.succeed(f"grep -Eq '^State:[[:space:]]+T' /proc/{pid}/status")
    browser_asset()
    victim.fail(owns)
    survivor.succeed(owns)


def stall_gateway():
    processes = [gateway_process(app) for app in apps]
    pid = processes[0][0]
    probe = shlex.join([tools["curl"], "-q", "--noproxy", "*", "-fsS", "--max-time", "1",
                        "http://127.0.0.1:18090/api/v2/jobsets/attempt-logs"])
    for app in apps:
        assert json.loads(app.succeed(probe)) == {"enabled": False}
    browser_asset()
    victim.succeed(f"kill -STOP {pid}")
    status, _ = victim.execute(probe)
    assert status == 28, status  # A stopped listener still accepts TCP connections.
    survivor.wait_until_succeeds(owns, timeout=timedelta(seconds=40))
    stalled_gateway(processes)
    assert held() == original and surviving() == lifetime
    return processes


def resume_gateway(processes):
    stalled_gateway(processes)
    victim.succeed(f"kill -CONT {processes[0][0]}")
    victim.wait_until_succeeds(owns, timeout=timedelta(seconds=40))
    survivor.wait_until_fails(owns, timeout=timedelta(seconds=15))
    evaluator.wait_until_succeeds(detail("fresh"), timeout=timeout)
    assert [gateway_process(app) for app in apps] == processes
