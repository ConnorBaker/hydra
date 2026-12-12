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


def check_direct_outputs(machine, producer, facts):
    for drv, outputs in facts.values():
        output = outputs["dev"]
        assert _worker_invalid(producer, builder, *outputs.values()) == set(outputs.values())
        for path in outputs.values():
            producer.succeed(f"test ! -e {shlex.quote(path)} && test ! -L {shlex.quote(path)}")
        command = [nix, "--store", "local", "--offline", "--no-substitute", "--option", "builders", "",
                   "build", "--no-link", "--json", "--", drv + "^dev"]
        (built,) = json.loads(producer.succeed(shlex.join(command), timeout=timeout))
        assert built["drvPath"] == drv and built["outputs"]["dev"] == output, built
        log = producer.succeed(shlex.join([nix_store, "--store", "local", "-l", drv]))
        assert "built " + drv.split("-", 1)[1].removesuffix(".drv") in log.splitlines(), log
        scheduled = selected_closure(machine, output)
        (dependency,) = scheduled[output][2]
        assert dependency.endswith("-hydra-scheduled-input") and set(scheduled) == {output, dependency}
        assert selected_closure(producer, output) == scheduled, drv
        print(f"Direct and scheduled builds agree for {drv}^dev on {scheduled}", flush=True)
