"""Exercise finite production turns through the supervised host and stock Nix."""

import json
import shlex
from datetime import timedelta

state = settings["state"]
stock = settings["stock"]
scheduler = settings["scheduler"]
leased = settings["mode"] == "leased"
host = state + ("/successor.json" if leased else "/host.json")
unit = str(stock["unit"])


def authority():
    sql = """
    SELECT concat_ws(':', f.epoch, i.revision, i.instance IS NULL,
      w.instance IS NULL, r.revision, r.worker IS NULL,
      (SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held))
    FROM hydra_resource_reserved.warm_fleet f,
      hydra_resource_reserved.warm_intake i,
      hydra_resource_reserved.warm_workers w,
      hydra_executor_directory.roles r
    """
    return machine.succeed(shlex.join(["env", "PGSERVICEFILE=" + str(stock["profile"]),
                                       str(stock["psql"]), "service=fixture", "-XAtc", sql])).strip()


with subtest("Interrupt the controller during a charged build and reconcile through withdrawal and reactivation"):
    machine.start()
    machine.wait_for_unit("postgresql-setup.service")
    machine.succeed("systemctl start " + settings["prepareUnit"])
    machine.succeed(f"touch {state}/journal.lock")
    drv = machine.succeed(shlex.join([settings["instantiate"], "--store", "local", settings["job"]])).strip()
    output = machine.succeed(shlex.join([str(stock["nixStore"]), "--store", "local", "-q", "--outputs", drv])).strip()
    file = state + "/stock.json"
    machine.succeed("printf %s " + shlex.quote(json.dumps(stock | {"derivation": drv, "output": output})) +
                    " > " + file)
    text = machine.succeed(shlex.join([*shlex.split(settings["driver"]), settings["mode"], file, scheduler]),
                           timeout=timedelta(seconds=240))
    assert "Managed host settled one stock occurrence and replayed it after withdrawal and reactivation" in text
    pair = ["start " + unit, "stop " + unit]
    assert machine.succeed(f"cat {state}/effects").splitlines() == pair + pair[:1]
    assert authority().endswith(":f:f:4:f:0")


with subtest("An unresolved manager effect prevents a new epoch, directory update or activation"):
    machine.succeed(f"echo stopped >{state}/journal.desired; touch {state}/cut-after")
    version = machine.succeed(shlex.join([scheduler, "inspect-managed-host", host])).strip()
    turn = shlex.join([scheduler, "reconcile-managed-host", host, version, "--once"])
    machine.succeed("systemd-run --unit=interrupt-host-stop --service-type=exec " + turn)
    machine.wait_until_succeeds(f"test -s {state}/paused-after", timeout=timedelta(seconds=45))
    machine.succeed("systemctl kill --signal=KILL interrupt-host-stop")
    machine.wait_until_succeeds("systemctl is-failed interrupt-host-stop")
    machine.fail("systemctl is-active " + unit)
    before = authority()
    assert before.endswith(":t:t:6:t:0"), before
    machine.succeed(f"rm {state}/cut-after; echo running >{state}/journal.desired")
    commands = [turn, shlex.join([scheduler, "inspect-managed-host", host])]
    if leased:
        term = json.loads(machine.succeed("cat " + host))["controllerTerm"]
        assert term["number"] == "1" and term["holder"] == "e" * 64
        intent = json.dumps({"fromTerm": term, "toHolder": "d" * 64})
        machine.succeed("printf %s " + shlex.quote(intent) + " >" + state + "/journal.desired")
        commands.extend(shlex.join([scheduler, verb, host, version, "d" * 64])
                        for verb in ("transfer-managed-host", "confirm-managed-host"))
    for command in commands:
        status, text = machine.execute(command + " 2>&1")
        assert status != 0 and "unresolved worker journal" in text, text
    assert authority() == before
    assert machine.succeed(f"cat {state}/effects").splitlines() == pair * 2
