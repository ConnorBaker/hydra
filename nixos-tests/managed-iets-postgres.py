import json
import re
import shlex
from datetime import timedelta

# Both listeners use one provisioned journal. Capture and command start as
# separate transient services on the original evaluator.
state = settings["state"]
original = f"{state}/original"
replacement = f"{state}/replacement"
gate = f"{state}/release.nix"
timeout = timedelta(seconds=120)
port = 50060
host = "127.0.0.1"
machine.start()
if database is not machine:
    database.start()
database.wait_for_unit("postgresql-setup.service", timeout=timeout)
machine.succeed(f"install -d -m 0700 {state} {original} && mkfifo -m 0600 {gate}")


policy = json.loads(settings["config"]).get("derivationPublication")
if policy:
    cache = policy["cacheDirectory"]
    secret = policy["secretKey"]
    for guest in (machine, database):
        guest.succeed("mountpoint -q /tmp/shared && test ! -e /tmp/shared/closures")
    machine.succeed(f"umask 077; mkdir {cache} && nix-store --generate-binary-cache-key producer {secret} {state}/public")
    public_key = machine.succeed(f"cat {state}/public").strip()
    assert public_key.startswith("producer:")
    machine.succeed(shlex.join(["systemctl", "set-environment", f"NIX_CONFIG=trusted-public-keys = {public_key}"]))


def configure(directory, authority=None, guest=machine):
    config = json.loads(settings["config"])
    config["managedIets"] = {"directory": directory, "systemdRun": settings["manager"]}
    if authority is not None:
        config["prelaunchAuthority"] = authority
    path = f"{directory}.json"
    guest.succeed(f"printf '%s\\n' {shlex.quote(json.dumps(config))} > {path}")
    return path


def listen(name, config, guest=machine):
    guest.succeed(shlex.join([
        settings["manager"], "--unit", name, "--property=Type=exec",
        f"--setenv=TMPDIR={state}", settings["evaluator"], config, f"{host}:{port}",
    ]), timeout=timeout)
    guest.wait_for_open_port(port, addr=host, timeout=timeout)
    return identity(f"{name}.service", guest)


def identity(unit, guest=machine):
    fields = guest.succeed(f"systemctl show -p MainPID,InvocationID,ControlGroup {unit}")
    values = dict(line.split("=", 1) for line in fields.splitlines())
    pid, invocation, group = int(values["MainPID"]), values["InvocationID"], values["ControlGroup"]
    assert pid > 0 and re.fullmatch("[a-f0-9]{32}", invocation) and int(invocation, 16), fields
    assert group.endswith("/" + unit), fields
    assert guest.succeed(f"cat /proc/{pid}/cgroup").strip() == "0::" + group
    return pid, invocation, group


def observe(phase, config, owner, other, guest=machine):
    return guest.succeed(shlex.join([
        settings["driver"], "--run", settings["client"], phase, config, host, str(port),
        f"{state}/first-report", owner, other,
    ]), timeout=timeout)


def launches():
    return machine.succeed(f"cat {state}/launches").splitlines()


def check_exit(claim, directory):
    unit = claim["unit"]
    name = re.fullmatch(r"hydra-iets-([a-f0-9]{32})\.service", unit)
    assert name, unit
    nonce = name.group(1)
    receipt = json.loads(machine.succeed(f"cat {directory}/{nonce}.exit.json"))
    command = receipt["command"]
    assert command["nonce"] == nonce and command["directory"] == directory, command
    for field in ["invocation", "attempt", "source", "provider"]:
        assert command[field] == claim[field], field
    assert receipt["exitCode"] == claim["exitCode"] == 0
    assert receipt["reports"] == claim["reportCount"] == 1
    machine.wait_until_succeeds(f"! systemctl is-active --quiet {unit}", timeout=timeout)


with subtest("Observe the protected prefix and the independent services before listener loss"):
    provision = configure(original)
    authority = machine.succeed(shlex.join([settings["evaluator"], "--provision-journal", provision])).strip()
    first = configure(original, authority)
    old = listen("first-listener", first)
    recorded = json.loads(observe("start", first, original, replacement))
    before = launches()
    assert len(before) == 1, before
    producer, helper = map(int, before[0].split())
    group = machine.succeed(f"cat /proc/{producer}/cgroup").strip()
    unit = group.split("/")[-1]
    assert re.fullmatch(r"hydra-iets-[a-f0-9]{32}\.service", unit), unit
    command_id = identity(unit)
    assert command_id[0] == helper and group == "0::" + command_id[2]
    captures = machine.succeed(
        "systemctl list-units --state=running --no-legend --plain 'hydra-iets-capture-*.service'"
    ).splitlines()
    assert len(captures) == 1, captures
    capture = captures[0].split()[0]
    assert re.fullmatch(r"hydra-iets-capture-[a-f0-9]{32}\.service", capture), capture
    capture_id = identity(capture)
    assert len({old[1], command_id[1], capture_id[1]}) == 3


def listener_loss():
    with subtest("Replace only the listener and replay without copying any local execution state"):
        machine.succeed("systemctl kill --kill-whom=main --signal=SIGKILL first-listener")
        machine.wait_until_succeeds(f"test ! -e /proc/{old[0]}", timeout=timeout)
        machine.succeed(f"mkdir -m 0700 {replacement}")
        second = configure(replacement, authority)
        assert listen("second-listener", second)[1] != old[1]
        observe("replay", second, original, replacement)
        assert launches() == before
        assert identity(capture) == capture_id and identity(unit) == command_id
        assert machine.succeed(f"cat /proc/{producer}/cgroup").strip() == group
        assert not machine.succeed(f"find {replacement} -type f").strip()

    with subtest("Observe the original join through PostgreSQL and keep its archive local"):
        machine.succeed(f"printf '\"release\"\\n' > {gate}", timeout=timeout)
        retained = json.loads(observe("sealed", second, original, replacement))
        assert retained["unit"] == unit
        check_exit(retained, original)
        machine.wait_until_succeeds(f"! systemctl is-active --quiet {capture}", timeout=timeout)
        assert launches() == before

    with subtest("Start and join a distinct evaluation from the cold listener"):
        fresh = json.loads(observe("fresh", second, replacement, original))
        assert fresh["unit"] != unit and fresh["attempt"] != retained["attempt"]
        check_exit(fresh, replacement)
        assert json.loads(observe("sealed", second, original, replacement)) == retained
        after = launches()
        assert len(after) == 2 and after[:1] == before, after
