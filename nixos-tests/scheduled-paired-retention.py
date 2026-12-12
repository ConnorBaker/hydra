# Each successful grant is retained immediately. Collection waits for both
# completed revisions and replay. Only the worker command may add roots.

from typing import NamedTuple


class RetainedBuild(NamedTuple):
    command: list[str]
    output: str
    closure: dict
    reference: str
    controls: set[str]


def retain_selected(machine, command, output, expected, reference=None):
    args = command if reference is None else [*command, reference]
    receipt = json.loads(machine.succeed(shlex.join(args), timeout=timeout))
    assert isinstance(receipt["reference"], str) and receipt["reference"]
    assert isinstance(receipt["tag"], str) and receipt["tag"]
    if reference is not None:
        assert receipt["reference"] == reference
    digest, size, _ = expected[output]
    assert receipt["roots"] == [{"path": output, "narHash": digest, "narSize": size}], receipt
    observed = {path: (info["narHash"], info["narSize"], sorted(info["references"]))
                for path, info in receipt["closure"].items()}
    assert observed == expected, receipt
    return receipt["reference"]


def retain_build(machine, request, drv, outputs, shared, first):
    # Use the same trust settings as the worker service when verifying NARs.
    cache_env = machine.succeed(f"cat {state}/cache.env").strip()
    assert cache_env.startswith("NIX_CONFIG=extra-trusted-public-keys = ")
    history = read(machine, ledger, "SELECT lower(hex(identity)) FROM hydra_resource_reserved_lineage WHERE singleton=1")
    scope = read(machine, ledger, "SELECT lower(hex(identity)) FROM hydra_resource_worker_scope WHERE singleton=1")
    assert re.fullmatch("[0-9a-f]{64}", history) and re.fullmatch("[0-9a-f]{64}", scope)
    output = outputs["dev"]
    expected = selected_closure(machine, output)
    assert shared in expected
    controls = {drv, outputs["out"]}
    # The first actual build retains the common input for the second one,
    # regardless of which request the planner admitted first.
    dead = shlex.join([nix_store, "--store", "local", "--gc", "--print-dead"])
    before = set(machine.succeed(dead, timeout=timeout).splitlines())
    assert controls <= before
    assert before.intersection(expected) == (set(expected) if first else set(expected) - {shared})
    target = f"{state}/retain-{request}.json"
    configure(machine, target, {
        "history": history, "scope": scope, "request": request,
        "generation": "0", "operation": placement["operation"], "assignment": "0",
    })
    command = ["env", cache_env, tools["worker"], "--retain-named", f"{boundary}/worker.json",
               f"{state}/retained", target]
    reference = retain_selected(machine, command, output, expected)
    after = set(machine.succeed(dead, timeout=timeout).splitlines())
    assert after.isdisjoint(expected) and controls <= after
    print(f"Retained {output} for request {request} after worker completion", flush=True)
    return RetainedBuild(command, output, expected, reference, controls)


def check_retention(machine, retained):
    assert len(retained) == len(revisions) * len(selections)
    assert len({row.reference for row in retained}) == len(retained)
    # Both results and bindings are live, but the reference belongs to a sibling.
    swapped = [*retained[0].command, retained[1].reference]
    status, error = machine.execute(shlex.join(swapped) + " 2>&1", timeout=timeout)
    assert status != 0 and "retention reference does not match" in error, error
    machine.succeed(shlex.join([nix_store, "--store", "local", "--gc"]), timeout=timeout)
    check_absent(machine, *(path for row in retained for path in row.controls))
    # Verify every closure before any retry can touch the registry again.
    for row in retained:
        assert selected_closure(machine, row.output) == row.closure, row.output
    for command, output, expected, reference, _ in retained:
        retain_selected(machine, command, output, expected, reference)
        print(f"Retained {output} and its selected closure through garbage collection", flush=True)
