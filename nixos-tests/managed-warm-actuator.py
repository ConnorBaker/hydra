"""Exercise the fixed-host actuator with separate controller processes."""

import json
import shlex
from datetime import timedelta


state = settings["state"]
stock = settings["config"]
unit = str(stock["unit"])
config = state + "/actuator.json"


def put(path, data):
    machine.succeed("printf %s " + shlex.quote(json.dumps(data)) + " > " + path)


def command(*args, path=config):
    return shlex.join([str(settings["client"]), path, *args])


def invoke(*args, path=config):
    return machine.succeed(command(*args, path=path)).strip()


def refuses(reason, *args, path=config):
    status, text = machine.execute(command(*args, path=path) + " 2>&1")
    assert status != 0 and reason in text, (status, text)


def owner():
    return machine.succeed("systemctl show -p InvocationID --value " + unit).strip()


def effects():
    return machine.succeed("cat " + state + "/effects").splitlines()


def held_call(cut, path, epoch, token, desired):
    service = "cut-" + cut
    machine.succeed(f"touch {state}/cut-{cut}")
    machine.succeed(f"systemd-run --unit={service} --service-type=exec " +
                    command(epoch, "set", token, desired, path=path))
    machine.wait_until_succeeds(f"test -s {state}/paused-{cut}", timeout=timedelta(seconds=45))
    refuses("worker actuator busy", "acquire", token, path=path)
    machine.succeed(f"systemctl kill --signal=KILL {service}")
    machine.wait_until_succeeds(f"systemctl is-failed {service}")
    machine.succeed(f"rm {state}/cut-{cut}")
    for args in (("inspect",), ("acquire", token), ("receipt", token, desired),
                 (epoch, "observe"), (epoch, "set", token, desired)):
        refuses("unresolved worker journal", *args, path=path)


with subtest("Provision a closed uncharged PostgreSQL worker and a protected actuator"):
    machine.start()
    machine.wait_for_unit("postgresql-setup.service")
    machine.succeed("systemctl start " + settings["prepareUnit"])
    put(config, stock)
    machine.succeed(f"{settings['install']} {config}")
    machine.succeed(f"touch {state}/journal.lock {state}/effects")
    refuses("missing worker journal", "inspect")
    invoke("install")
    refuses("not empty", "install")
    absent = invoke("inspect")
    assert invoke("acquire", absent) == "1"
    refuses("superseded worker owner", "acquire", absent)
    for change in ({"claimant": "20"}, {"installation": "other"}):
        put(state + "/crossed", stock | change)
        refuses("crossed worker installation", "inspect", path=state + "/crossed")


with subtest("Interrupt a separate actuator before the manager receives Start"):
    sentinel = state + "/sentinel"
    put(sentinel, stock | {"installation": "sentinel", "unit": "actuator-sentinel.service",
                           "journal": state + "/before"})
    machine.succeed(f"touch {state}/before.lock")
    invoke("install", path=sentinel)
    assert invoke("acquire", invoke("inspect", path=sentinel), path=sentinel) == "1"
    held_call("before", sentinel, "1", invoke("inspect", path=sentinel), "1")
    assert effects() == []
    machine.fail("systemctl is-active actuator-sentinel")


with subtest("Recover a lost acknowledgment without issuing a second manager call"):
    initial = invoke("1", "observe")
    # Discard both output and status even if the actuator committed.
    request = command("1", "set", initial, "1")
    status, text = machine.execute(f"({request} >/dev/null 2>&1 || true; exit 73)")
    assert status == 73 and not text
    machine.wait_for_open_port(int(stock["port"]), timeout=timedelta(seconds=45))
    a = owner()
    serving = invoke("inspect")
    assert a and json.loads(serving)["actor"] == a
    assert invoke("receipt", initial, "1") == "true"
    assert invoke("receipt", initial, "0") == "false"
    refuses("stale worker version", "1", "set", initial, "1")
    invoke("1", "set", serving, "1")
    before = invoke("1", "observe")
    assert before != serving and owner() == a and effects() == ["start " + unit]
    refuses("stale worker version", "1", "set", serving, "0")


with subtest("Reject a delayed stop both before and after replacing the worker"):
    delayed = command("1", "set", before, "0")
    assert invoke("acquire", before) == "2"
    same = invoke("2", "observe")
    assert same != before and owner() == a
    refuses("stale worker owner", "1", "set", before, "0")
    refuses("stale worker version", "2", "set", before, "0")
    assert invoke("receipt", serving, "1") == "false"
    assert owner() == a and effects() == ["start " + unit]
    invoke("2", "set", same, "0")
    cold = invoke("inspect")
    assert invoke("receipt", same, "0") == "true" and json.loads(cold)["actor"] is None
    refuses("stale worker version", "2", "set", same, "1")
    invoke("2", "set", cold, "1")
    machine.wait_for_open_port(int(stock["port"]), timeout=timedelta(seconds=45))
    b = owner()
    assert b and b != a
    status, text = machine.execute(delayed + " 2>&1")
    assert status != 0 and "stale worker owner" in text
    assert owner() == b and effects() == ["start " + unit, "stop " + unit, "start " + unit]


with subtest("Lose the actuator after the manager completes Stop but before acknowledgment"):
    held_call("after", config, "2", invoke("2", "observe"), "0")
    machine.fail("systemctl is-active " + unit)
    assert effects() == ["start " + unit, "stop " + unit] * 2
