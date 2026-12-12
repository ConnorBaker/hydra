# Compare the selected closure at query time, after both scheduled builds.
# The producer already has the evaluated derivation and its inputs.


def selected_closure(machine, output):
    local = [nix, "--store", "local", "--offline"]
    info = [*local, "path-info", "--recursive", "--json", "--json-format", "1", "--", output]
    paths = json.loads(machine.succeed(shlex.join(info), timeout=timeout))
    assert output in paths
    # Recompute contents as well as comparing the two stores' registration data.
    verify = [*local, "store", "verify", "--recursive", "--no-trust", "--", output]
    machine.succeed(shlex.join(verify), timeout=timeout)
    return {path: (row["narHash"], row["narSize"], sorted(row["references"]))
            for path, row in paths.items()}


def check_absent(host, *paths):
    assert _worker_invalid(host, builder, *paths) == set(paths)
    for path in paths:
        host.succeed(f"test ! -e {shlex.quote(path)} && test ! -L {shlex.quote(path)}")


def shared_input(producer, drv, revision):
    query = [nix_store, "--store", "local", "-q"]
    direct = producer.succeed(shlex.join([*query, "--references", drv])).splitlines()
    (common,) = [path for path in direct if path.endswith(f"-scheduled-common-{revision}.drv")]
    (output,) = producer.succeed(shlex.join([*query, "--outputs", common])).splitlines()
    return common, output


def check_common(host, prerequisite):
    common, output = prerequisite
    name = common.split("-", 1)[1].removesuffix(".drv")
    assert host.succeed(shlex.join(["cat", output])) == name + "\n"
    log = host.succeed(shlex.join([nix_store, "--store", "local", "-l", common]))
    assert "built " + name in log.splitlines(), log


def check_direct_outputs(machine, producer, facts, prerequisite):
    _, shared = prerequisite
    check_absent(producer, shared)
    for drv, outputs in facts.values():
        output = outputs["dev"]
        check_absent(producer, *outputs.values())
        command = [nix, "--store", "local", "--offline", "--no-substitute", "--option", "builders", "",
                   "build", "--no-link", "--json", "--", drv + "^dev"]
        (built,) = json.loads(producer.succeed(shlex.join(command), timeout=timeout))
        assert built["drvPath"] == drv and built["outputs"]["dev"] == output, built
        log = producer.succeed(shlex.join([nix_store, "--store", "local", "-l", drv]))
        assert "built " + drv.split("-", 1)[1].removesuffix(".drv") in log.splitlines(), log
        scheduled = selected_closure(machine, output)
        check_common(producer, prerequisite)
        (dependency,) = [path for path in scheduled[output][2] if path.endswith("-hydra-scheduled-input")]
        assert scheduled[output][2] == sorted([dependency, shared])
        assert set(scheduled) == {output, dependency, shared}
        assert selected_closure(producer, output) == scheduled, drv
        print(f"Direct and scheduled builds agree for {drv}^dev on {scheduled}", flush=True)
