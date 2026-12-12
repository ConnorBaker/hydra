import json
import shlex


def _worker_invalid(machine, settings, *paths):
    return set(machine.succeed(shlex.join([
        settings["nixStore"], "--store", "local", "--check-validity", "--print-invalid", "--", *paths,
    ])).splitlines())


def prepare_builder(machine, settings, profile, ledger, cache, public_key, timeout, *, gate=False):
    state = settings["state"]
    derivation, output = profile["derivationPath"], profile["outputPath"]
    assert profile["originStore"] == "local" and profile["targetStore"] == "local", profile
    assert _worker_invalid(machine, settings, derivation, output) == {derivation, output}
    machine.succeed(shlex.join([
        settings["nix"], "copy", "--derivation", "--from", cache, "--to", "local",
        "--option", "extra-trusted-public-keys", public_key, derivation,
    ]), timeout=timeout)
    assert _worker_invalid(machine, settings, derivation, output) == {output}
    requisites = machine.succeed(shlex.join([
        settings["nixStore"], "--store", "local", "--query", "--requisites", derivation,
    ])).splitlines()
    assert derivation in requisites
    machine.succeed(shlex.join([
        settings["nixStore"], "--store", "local", "--verify-path", *requisites,
    ]), timeout=timeout)
    if gate:
        machine.succeed(f"install -d -m 0700 {state} && mkfifo -m 0600 {state}/descendant-release")
    config = {
        "nix": settings["scopedNix"] if gate else settings["nix"],
        "nixStore": settings["nixStore"],
        "ledger": ledger | {"durableLaunches": True},
        "managedNix": {"directory": f"{state}/execution", "systemdRun": settings["systemdRun"]},
        "profiles": [profile],
    }
    machine.succeed(
        f"install -d -m 0700 {shlex.quote(state)} && "
        + "umask 077 && "
        + shlex.join(["printf", "%s", json.dumps(config)])
        + f" > {shlex.quote(state + '/worker.json')}",
        timeout=timeout,
    )
    machine.succeed(shlex.join(["systemctl", "start", settings["unit"]]), timeout=timeout)
    machine.wait_for_open_port(settings["port"], timeout=timeout)
    return requisites


def builder_join(machine, settings, occurrence):
    directory = f"{settings['state']}/execution"
    path = f"{directory}/{occurrence}.quiescence"
    record = json.loads(machine.succeed(shlex.join(["cat", path])))
    scope = machine.succeed(shlex.join(["cat", f"{directory}/boundary.json"])).strip()
    assert record["version"] == 2 and record["scope"] == scope, record
    decision = machine.succeed(shlex.join(["cat", f"{directory}/{occurrence}.decision"]))
    assert record["admission"] == decision, record
    admission = json.loads(decision)
    assert admission["decision"] == "admitted-bound-join", admission
    expected = [admission["request"], admission["generation"], admission["assignment"]]
    assert occurrence.split("-") == expected, admission
    return admission, record["result"]


def wait_builder_gate(machine, settings, occurrence, timeout):
    state = settings["state"]
    scope = machine.succeed(f"cat {state}/execution/boundary.json").strip()
    unit = "hydra-build-" + "-".join(map(str, json.loads(scope))) + "-" + occurrence + ".service"
    machine.wait_until_succeeds(
        f'test -s {state}/descendant && test "$(systemctl show --property=MainPID --value {unit})" = 0',
        timeout=timeout,
    )
    machine.succeed(f"systemctl is-active --quiet {unit}")
    machine.succeed(
        f'group=$(systemctl show --property=ControlGroup --value {unit}) && test -n "$group" && '
        f'grep -Fx "$(cat {state}/descendant)" "/sys/fs/cgroup$group/cgroup.procs"'
    )
    machine.fail(f"test -e {state}/execution/{occurrence}.quiescence")
    return scope


def release_builder(machine, settings, timeout):
    state = settings["state"]
    machine.succeed(f"printf '%s\\n' release > {state}/descendant-release", timeout=timeout)
    machine.wait_until_succeeds(f"test -s {state}/descendant-joined", timeout=timeout)
    assert len(machine.succeed(f"cat {state}/build-invocations").splitlines()) == 1
