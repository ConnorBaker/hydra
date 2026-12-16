def service_instance(node, service):
    node.succeed(f"systemctl is-active {service}")
    instance = node.succeed(f"systemctl show -P InvocationID {service}").strip()
    assert instance
    return instance


def survivors():
    return (service_instance(controller, "postgresql"), service_instance(routes, "postgresql"),
            service_instance(evaluator, "evaluator"))


with subtest("Lose the entire builder after publication and retirement"):
    reference = json.loads(blob(link["retention_reference"]))
    key = f"native-publication-81-{grant['request_id']}-0-0"
    assert reference["directory"] == roots and reference["destination"] == "verified" and reference["key"] == key
    manifest = controller.succeed(f"cat {roots}/{key}.json")
    assert json.loads(manifest)["identity"] == reference["identity"] and json.loads(manifest)["rootPaths"] == [output]
    pin = f"{roots}/{key}.root-0"
    inode = controller.succeed(f"stat -c %i {pin}")
    current = detail()
    build, = current["builds"]
    assert current["id"] == receipt["runId"] and current["status"] == "succeeded"
    assert build["outputPath"] == output and build["publication"]["retained"]
    unchanged = survivors()
    listener = service_instance(controller, "listener")
    cache = shlex.join(curl + [origin + "/" + narinfo(output)])
    rpc = f"timeout 5 bash -c 'exec 3<>/dev/tcp/{address('worker')}/20070'"
    controller.succeed(cache, rpc)
    worker.crash()
    controller.fail(cache, rpc)
    assert survivors() == unchanged and service_instance(controller, "listener") == listener
    assert register() == replay and detail()["builds"] == current["builds"] and snapshot() == original

with subtest("Reopen the receipt after receiver collection with no builder"):
    store = [nix_store, "--store", destination]
    collect = shlex.join(store + ["--gc"])
    controller.succeed("systemctl stop listener", collect)
    assert invalid(controller, output) == invalid(evaluator, output) == {output}
    assert closure(controller, destination) == expected
    controller.succeed(shlex.join(store + ["--verify-path", output, dependency]))
    assert controller.succeed(shlex.join(store + ["--query", "--roots", output])).splitlines() == [
        f"{pin} -> {output}"
    ]
    assert controller.succeed(f"cat {roots}/{key}.json") == manifest
    assert controller.succeed(f"stat -c %i {pin}") == inode
    controller.succeed("systemctl start listener")
    controller.wait_for_open_port(18090, timeout=deadline)
    assert service_instance(controller, "listener") != listener
    assert register() == replay and detail()["builds"] == current["builds"] and snapshot() == original

with subtest("Removing only the receiving root hides the path before collection"):
    controller.succeed(f"unlink {pin}")
    missing = detail()
    hidden, = missing["builds"]
    assert missing["id"] == receipt["runId"] and hidden["status"] == "succeeded"
    assert not hidden["publication"]["retained"] and hidden.get("outputPath") is None
    assert closure(controller, destination) == expected
    controller.succeed(collect)
    assert invalid(controller, output, dependency, store=destination) == {output, dependency}
    assert survivors() == unchanged and register() == replay and snapshot() == original
