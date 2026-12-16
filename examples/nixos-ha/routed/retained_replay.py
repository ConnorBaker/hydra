with subtest("Replay with origin offline, then withhold the path after loss of the original root"):
    reference = json.loads(blob(link["retention_reference"]))
    key = f"native-publication-81-{grant['request_id']}-0-0"
    assert reference["directory"] == roots and reference["destination"] == "verified" and reference["key"] == key
    manifest = json.loads(controller.succeed(f"cat {roots}/{key}.json"))
    assert reference["identity"] == manifest["identity"] and manifest["rootPaths"] == [output]
    pin = f"{roots}/{key}.root-0"
    inode = controller.succeed(f"stat -c %i {pin}")
    current = detail()
    build, = current["builds"]
    assert current["id"] == run["invocation"] and current["status"] == "succeeded"
    assert build["worker"] == "managed" and build["status"] == "succeeded" and build["outputPath"] == output
    assert build["publication"]["destination"] == "verified" and build["publication"]["retained"]

    worker.succeed("systemctl stop worker nix-serve")
    evaluator.succeed("systemctl stop nix-serve")
    controller.succeed("systemctl stop listener")
    controller.succeed(shlex.join([nix_store, "--store", destination, "--gc"]))
    assert closure(controller, destination) == expected
    controller.succeed("systemctl start listener")
    controller.wait_for_open_port(18090, timeout=deadline)
    assert register() == replay
    assert detail()["builds"] == current["builds"] and snapshot() == original
    assert controller.succeed(f"stat -c %i {pin}") == inode
    controller.succeed(f"unlink {pin}")
    missing = detail()
    hidden, = missing["builds"]
    assert hidden["status"] == "succeeded" and not hidden["publication"]["retained"]
    assert hidden.get("outputPath") is None
    assert closure(controller, destination) == expected and register() == replay and snapshot() == original
