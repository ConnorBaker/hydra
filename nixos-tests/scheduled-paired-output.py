# Compare the selected closure at query time, after both scheduled builds.
# The producer already has the evaluated derivation and its inputs.


def registered_closure(machine, output):
    local = [nix, "--store", "local", "--offline"]
    info = [*local, "path-info", "--recursive", "--json", "--json-format", "1", "--", output]
    paths = json.loads(machine.succeed(shlex.join(info), timeout=timeout))
    assert output in paths
    return {path: (row["narHash"], row["narSize"], sorted(row["references"]))
            for path, row in paths.items()}


def selected_closure(machine, output):
    paths = registered_closure(machine, output)
    local = [nix, "--store", "local", "--offline"]
    # Recompute contents as well as comparing the two stores' registration data.
    verify = [*local, "store", "verify", "--recursive", "--no-trust", "--", output]
    machine.succeed(shlex.join(verify), timeout=timeout)
    return paths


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
    name = common.rsplit("/", 1)[1].split("-", 1)[1].removesuffix(".drv")
    assert host.succeed(shlex.join(["cat", output])) == name + "\n"
    log = host.succeed(shlex.join([nix_store, "--store", "local", "-l", common]))
    assert "built " + name in log.splitlines(), log


def floating_outputs(machine, drv):
    # The trace keys name a resolved derivation when the shared input is
    # itself a build. Query the original selection, without enabling builds.
    command = [nix, "--store", "local", "--offline", "--max-jobs", "0", "--option", "builders", "",
               "store", "build-trace", "info", "--json", "--", drv + "^dev,out"]
    trace = json.loads(machine.succeed(shlex.join(command), timeout=timeout))
    entries = [row for row in trace if "key" in row]
    assert len(entries) == 2 and len({row["key"]["drvPath"] for row in entries}) == 1, trace
    directory = drv.rsplit("/", 1)[0]
    outputs = {row["key"]["outputName"]: directory + "/" + row["value"]["outPath"] for row in entries}
    assert set(outputs) == {"dev", "out"} and outputs["dev"] != outputs["out"], trace
    assert {row["opaquePath"] for row in trace if "opaquePath" in row} == set(outputs.values()), trace
    info = [nix, "--store", "local", "--offline", "path-info", "--json", "--json-format", "1", "--",
            *outputs.values()]
    paths = json.loads(machine.succeed(shlex.join(info), timeout=timeout))
    # A content-addressed path may have other producers. Its path-info
    # deriver need not be the resolved derivation from this build trace.
    for path in outputs.values():
        assert paths[path]["ca"].startswith("fixed:r:sha256:"), paths
    return outputs


def check_direct_outputs(machine, producer, facts, prerequisite, realized):
    _, shared = prerequisite
    check_absent(producer, shared)
    assert facts.keys() == realized.keys()
    closures = {}
    for name, (drv, outputs) in facts.items():
        scheduled_outputs = realized[name]
        floating = outputs == {"dev": None, "out": None}
        assert floating or outputs == scheduled_outputs
        # Only after observing the worker can we test these exact paths
        # for absence on the producer, including the unselected sibling.
        check_absent(producer, *scheduled_outputs.values())
        command = [nix, "--store", "local", "--offline", "--no-substitute", "--option", "builders", "",
                   "build", "--no-link", "--json", "--", drv + "^dev"]
        (built,) = json.loads(producer.succeed(shlex.join(command), timeout=timeout))
        assert built["drvPath"] == drv and built["outputs"] == {"dev": scheduled_outputs["dev"]}, built
        output = built["outputs"]["dev"]
        if floating:
            assert floating_outputs(producer, drv) == scheduled_outputs
        assert producer.succeed(shlex.join(["cat", scheduled_outputs["out"]])) == "out\n"
        log = producer.succeed(shlex.join([nix_store, "--store", "local", "-l", output]))
        assert "built " + drv.rsplit("/", 1)[1].split("-", 1)[1].removesuffix(".drv") in log.splitlines(), log
        scheduled = selected_closure(machine, output)
        check_common(producer, prerequisite)
        (dependency,) = [path for path in scheduled[output][2] if path.endswith("-hydra-scheduled-input")]
        assert scheduled[output][2] == sorted([dependency, shared])
        assert set(scheduled) == {output, dependency, shared}
        assert selected_closure(producer, output) == scheduled, drv
        closures[name] = scheduled
        print(f"Direct and scheduled builds agree for {drv}^dev on {scheduled}", flush=True)
    return closures
