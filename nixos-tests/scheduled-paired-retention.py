# Nix protects each selected output until the worker registers it for
# retention. Only production commands may add or retire these roots.

from typing import NamedTuple


class RetainedBuild(NamedTuple):
    command: list[str]
    output: str
    closure: dict
    receipt: str
    controls: set[str]
    provisional: str
    permanent: str
    grant: dict
    selection: dict | None = None

    @property
    def reference(self) -> str:
        return json.loads(self.receipt)["reference"]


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
    raw = machine.succeed(shlex.join(args), timeout=timeout).strip()
    check_receipt(raw, output, expected, reference)
    return raw


def check_receipt(raw, output, expected, reference=None):
    receipt = json.loads(raw)
    assert isinstance(receipt["reference"], str) and receipt["reference"]
    assert isinstance(receipt["tag"], str) and receipt["tag"]
    if reference is not None:
        assert receipt["reference"] == reference
    digest, size, _ = expected[output]
    assert receipt["roots"] == [{"path": output, "narHash": digest, "narSize": size}], receipt
    observed = {path: (info["narHash"], info["narSize"], sorted(info["references"]))
                for path, info in receipt["closure"].items()}
    assert observed == expected, receipt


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
    receipt = retain_selected(machine, command, output, expected)
    permanent = f"{state}/retained/named-{history}-{request}-0.root-0"
    row = RetainedBuild(command, output, expected, receipt, controls, provisional, permanent, grant)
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


class Delivery(NamedTuple):
    build: RetainedBuild
    observe: list[str]
    token: str
    root: str
    tag: str
    recheck: list[str]


def refused(machine, args, reason):
    status, message = machine.execute(shlex.join(args) + " 2>&1", timeout=timeout)
    assert status != 0 and reason in message, (status, message)


def expose_outputs(host, retained, paths):
    # Test-provisioned signed cache on the worker. Only the production
    # receiver transfers into the destination or establishes a root there.
    secret = f"{state}/output.key"
    cache = f"{state}/outputs"
    host.succeed(f"umask 077; {nix} key generate-secret --key-name outputs > {secret}")
    public = host.succeed(f"{nix} key convert-secret-to-public < {secret}").strip()
    host.succeed(shlex.join([nix, "copy", "--from", "local", "--to", f"file://{cache}?secret-key={secret}",
                             "--", *(row.output for row in retained)]), timeout=timeout)
    host.succeed(f"unlink {secret}")
    for path in paths:
        info = f"{cache}/{narinfo(path)}"
        host.succeed(f"grep -Fx 'StorePath: {path}' {info} && grep '^Sig: outputs:' {info}")
    host.succeed("systemctl start scheduled-outputs")
    return public


def output_url(client):
    return f"http://{client}:{tools['cachePort']}"


def push_outputs(host, dest, source, retained, paths, controls):
    host.succeed("systemctl start niks3.service", timeout=timeout)
    dest.wait_until_succeeds(input_probe(source), timeout=timeout)
    public = host.succeed("cat /run/scheduled-niks3/public").strip()
    assert public.startswith("outputs:")

    # Inspect from the receiver without warming its Nix path-info cache.
    def check(path, present):
        command = [tools["curl"], "--noproxy", "*", "-sS", "--max-time", "10",
                   "--write-out", r"\n%{http_code}", f"{source}/{narinfo(path)}"]
        body, status = dest.succeed(shlex.join(command)).rstrip().rsplit("\n", 1)
        assert status == ("200" if present else "404"), (path, status)
        if present:
            assert f"StorePath: {path}" in body.splitlines()
            assert any(line.startswith("Sig: outputs:") for line in body.splitlines())

    push = ["env", "NIX_REMOTE=local", f"NIKS3_SERVER_URL={output_url('127.0.0.1')}",
            "niks3", "push", "--auth-token-path", "/run/scheduled-niks3/token"]
    rest = [row.output for row in retained[1:]]
    for path in sorted(paths):
        check(path, False)
    remote = RemoteDelivery(host, dest, source, public, retained)
    remote.interrupt()
    check_absent(dest, *paths, *controls)
    for path in sorted(paths):
        check(path, path in retained[0].closure)
    assert rest and set(rest).isdisjoint(retained[0].closure)
    host.succeed(shlex.join([*push, *rest]), timeout=timeout)
    for path in sorted(paths):
        check(path, True)
    for path in sorted(controls):
        check(path, False)
    print(f"niks3 served signed metadata for {len(paths)} paths before receiver verification", flush=True)
    return public, remote


def receive_outputs(host, dest, client, retained):
    dest.start()
    dest.wait_for_unit("multi-user.target", timeout=timeout)
    dest.succeed(f"install -d -m 0700 {state}")
    assert not dest.succeed(f"{nix} config show substituters").strip()
    paths = {path for row in retained for path in row.closure}
    controls = {path for row in retained for path in row.controls}
    check_absent(dest, *paths, *controls)
    source = output_url(client)
    if tools["outputCache"] == "niks3":
        public, remote = push_outputs(host, dest, source, retained, paths, controls)
    else:
        remote = None
        assert tools["outputCache"] == "file"
        public = expose_outputs(host, retained, paths)
        dest.wait_until_succeeds(input_probe(source), timeout=timeout)
    # Floating roots can be self-authenticating. The shared input-addressed
    # prerequisite must fail without our independently pinned cache signer.
    common = next(path for path in paths if path.endswith("-scheduled-common-one"))
    refused(dest, [nix, "--store", source, "store", "verify", common], "is untrusted")
    worker = ["env", f"NIX_CONFIG=extra-trusted-public-keys = {public}", tools["worker"]]
    directory = f"{state}/receiver"
    delivered = []
    for index, row in enumerate(retained):
        target = f"{state}/receipt-{index}.json"
        dest.succeed(shlex.join(["printf", "%s", row.receipt]) + f" > {target}")
        assert dest.succeed(f"cat {target}").strip() == row.receipt
        receive = [*worker, "--receive-named", directory, source, target]
        if index == 0:
            refused(dest, [*receive, retained[1].reference], "worker retention reference mismatch")
            check_absent(dest, *paths)
        if index == 0 and remote is not None:
            raw = remote.install()
            assert selected_closure(dest, row.output) == row.closure
            check_absent(dest, *(paths - row.closure.keys()))
        else:
            raw = retain_selected(dest, [*receive, row.reference], row.output, row.closure)
        saved = f"{state}/received-{index}.json"
        dest.succeed(shlex.join(["printf", "%s", raw]) + f" > {saved}")
        receipt = json.loads(raw)
        token = receipt["reference"]
        assert token != row.reference
        root = f"{directory}/received-{json.loads(row.reference)['key']}.root-0"
        assert sole_root(dest, row.output) == root
        observe = [*worker, "--observe-received", directory, target, row.reference]
        recheck = [*worker, "--recheck-received", directory, target, row.reference, saved]
        delivered.append(Delivery(row, observe, token, root, receipt["tag"], recheck))
        print(f"Receiver retained {row.output} with exact closure before worker shutdown", flush=True)
    check_absent(dest, *controls)
    assert len({delivery.token for delivery in delivered}) == len(retained)
    return delivered, remote


def check_received(dest, client, delivered):
    assert dest.execute(input_probe(output_url(client)))[0] in (7, 28)
    # Collection must actually delete something. No worker, evaluator,
    # cache endpoint, test-supplied roots or repair pass can rescue a path.
    garbage = dest.succeed(f"cat /proc/sys/kernel/random/uuid > /run/unrooted && "
                           f"{nix} --store local store add-file /run/unrooted").strip()
    assert garbage.endswith("-unrooted") and not _worker_invalid(dest, builder, garbage)
    dest.succeed(shlex.join([nix_store, "--store", "local", "--gc"]), timeout=timeout)
    check_absent(dest, garbage, *(path for delivery in delivered for path in delivery.build.controls))
    for row, _, _, root, _, _ in delivered:
        assert sole_root(dest, row.output) == root
        assert selected_closure(dest, row.output) == row.closure
    refused(dest, [*delivered[0].observe, delivered[1].token], "destination retention reference mismatch")
    original = delivered[0]
    tampered = json.loads(original.build.receipt)
    shared = next(path for path in tampered["closure"] if path.endswith("-scheduled-common-one"))
    tampered["closure"][shared]["narSize"] += 1
    wrong = f"{state}/wrong-dependency.json"
    configure(dest, wrong, tampered)
    refused(dest, [*original.observe[:-2], wrong, original.build.reference, original.token],
            "worker retention closure mismatch")
    # A valid token alone cannot rescue a changed saved closure.
    changed = json.loads(dest.succeed(shlex.join(["cat", original.recheck[-1]])))
    changed["closure"][shared]["narSize"] += 1
    configure(dest, wrong, changed)
    refused(dest, [*original.recheck[:-1], wrong], "saved retention report mismatch")
    refused(dest, [*original.recheck[:-1], delivered[1].recheck[-1]], "destination retention reference mismatch")
    prior_tags = {}
    for row, observe, token, _, tag, recheck in delivered:
        live = json.loads(retain_selected(dest, recheck, row.output, row.closure))
        assert live["reference"] == token and live["tag"] != tag
        fresh = json.loads(retain_selected(dest, observe, row.output, row.closure, token))
        prior_tags[token] = {tag, live["tag"], fresh["tag"]}
        assert len(prior_tags[token]) == 3
        print(f"Receiver rechecked {row.output} and all references offline after collection", flush=True)
    # Inject receiver root loss only after all independent reads succeeded.
    # Neither historical evidence nor bytes still on disk establish a live pin.
    binding = original.root.removesuffix(".root-0") + ".json"
    previous = dest.succeed(shlex.join(["cat", binding]))
    dest.succeed(shlex.join(["unlink", original.root]))
    assert selected_closure(dest, original.build.output) == original.build.closure

    def check_inactive():
        refused(dest, original.recheck, "destination retention is not active")
        refused(dest, [*original.observe, original.token], "destination retention is not active")
        dest.succeed(f"test ! -L {original.root} && test ! -e {original.root}")
        assert dest.succeed(shlex.join(["cat", binding])) == previous

    check_inactive()
    # Only the lost selection and its private input should disappear.
    # Its sibling still needs the common prerequisite from revision one.
    survivors = delivered[1:]
    assert shared in survivors[0].build.closure
    remaining = {path for delivery in survivors for path in delivery.build.closure}
    lost = original.build.closure.keys() - remaining
    assert len(lost) == 2 and original.build.output in lost, lost
    dest.succeed(shlex.join([nix_store, "--store", "local", "--gc"]), timeout=timeout)
    check_absent(dest, *lost)
    for row, _, _, root, _, _ in survivors:
        assert sole_root(dest, row.output) == root
        assert selected_closure(dest, row.output) == row.closure
    check_inactive()
    for row, _, token, _, _, recheck in survivors:
        live = json.loads(retain_selected(dest, recheck, row.output, row.closure))
        assert live["reference"] == token and live["tag"] not in prior_tags[token]
    check_absent(dest, *lost)
    print(f"Collected {sorted(lost)} while retaining {shared} and all other selections", flush=True)
