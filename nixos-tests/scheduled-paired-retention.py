# Nix protects each selected output until the worker registers it for
# retention. Only production commands may add or retire these roots.

from typing import NamedTuple


class RetainedBuild(NamedTuple):
    command: list[str]
    output: str
    closure: dict
    reference: str
    controls: set[str]
    provisional: str
    permanent: str


def sole_root(machine, output):
    query = shlex.join([nix_store, "--store", "local", "--query", "--roots", "--", output])
    (line,) = machine.succeed(query, timeout=timeout).splitlines()
    link, target = line.split(" -> ")
    assert target == output
    return link


def check_handover(machine, row):
    machine.succeed(f"test ! -e {row.provisional} && test ! -L {row.provisional}")
    assert sole_root(machine, row.output) == row.permanent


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
    provisional = f"{boundary}/execution/output-{request}-0-0/result-dev"
    assert sole_root(machine, output) == provisional
    dead = shlex.join([nix_store, "--store", "local", "--gc", "--print-dead"])
    before = set(machine.succeed(dead, timeout=timeout).splitlines())
    assert before.isdisjoint(expected) and controls <= before
    target = f"{state}/retain-{request}.json"
    grant = {
        "history": history, "scope": scope, "request": request,
        "generation": "0", "operation": placement["operation"], "assignment": "0",
    }
    command = ["env", cache_env, tools["worker"], "--retain-named", f"{boundary}/worker.json",
               f"{state}/retained", target]
    configure(machine, target, grant | {"assignment": "1"})
    status, error = machine.execute(shlex.join(command) + " 2>&1", timeout=timeout)
    assert status != 0 and "assignment mismatch" in error, error
    assert sole_root(machine, output) == provisional

    # Challenge the temporary root while keeping derivations available for
    # the sibling. Leave the second unselected output for full collection.
    delete = [nix_store, "--store", "local", "--delete", "--"]
    status, error = machine.execute(shlex.join([*delete, output]) + " 2>&1", timeout=timeout)
    assert status == 1 and f"Cannot delete path '{output}' since it is still alive" in error, error
    if first:
        machine.succeed(shlex.join([*delete, outputs["out"]]), timeout=timeout)
        check_absent(machine, outputs["out"])
    assert selected_closure(machine, output) == expected
    configure(machine, target, grant)
    reference = retain_selected(machine, command, output, expected)
    permanent = f"{state}/retained/named-{history}-{request}-0.root-0"
    row = RetainedBuild(command, output, expected, reference, controls, provisional, permanent)
    check_handover(machine, row)
    after = set(machine.succeed(dead, timeout=timeout).splitlines())
    assert after.isdisjoint(expected) and drv in after
    if first:
        check_absent(machine, outputs["out"])
    else:
        assert outputs["out"] in after
    print(f"Retained {output} for request {request} after worker completion", flush=True)
    return row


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
        check_handover(machine, row)
        assert selected_closure(machine, row.output) == row.closure, row.output
    for row in retained:
        retain_selected(machine, row.command, row.output, row.closure, row.reference)
        check_handover(machine, row)
        print(f"Retained {row.output} and its selected closure through garbage collection", flush=True)
