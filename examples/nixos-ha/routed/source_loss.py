# This variant provisions the worker once, before registration. Its only
# derivation cache is the signed mirror of the controller's staged inputs.
primary = inputs
inputs = "http://controller:5000"


def derivation_closure(node, store):
    paths = json.loads(node.succeed(shlex.join([
        "env", f"XDG_CACHE_HOME={state}/audit", nix, "--store", store, "path-info", "--recursive", "--json", "--json-format", "1", "--", drv,
    ]), timeout=deadline))
    return {path: (row["narHash"], row["narSize"], sorted(row["references"])) for path, row in paths.items()}


with subtest("Authorize an independent cache before starting the cold worker"):
    mirror_key = serve(controller, "mirror-1", inputs)
    assert mirror_key != input_key
    baseline = derivation_closure(evaluator, "local")
    assert {drv, dependency, tools["bash"]} <= baseline.keys() and output not in baseline
    assert derivation_closure(controller, "local") == baseline
    assert derivation_closure(controller, inputs) == baseline
    for path in (drv, dependency):
        info = controller.succeed(shlex.join(curl + [f"{inputs}/{narinfo(path)}"]))
        assert "Sig: mirror-1:" in info
    # Some caches advertise content addresses, allowing unsigned trust.
    # Require actual wrong-key refusal on both HTTP records from this server.
    verify_input = [nix, "--store", inputs, "store", "verify", "--no-contents", "--sigs-needed", "1",
                    "--option", "trusted-public-keys"]
    for path in (drv, dependency):
        wrong = evaluator.fail(shlex.join(verify_input + [output_key, "--", path]) + " 2>&1")
        assert "untrusted" in wrong and path in wrong
        evaluator.succeed(shlex.join(verify_input + [mirror_key, "--", path]))
    trust(worker, cache_keys(worker, nix, state, "mirror-base", mirror_key))


def evaluator_instance():
    evaluator.succeed("systemctl is-active evaluator")
    evaluator.wait_for_open_port(20060, timeout=deadline)
    instance = evaluator.succeed("systemctl show -P InvocationID evaluator").strip()
    assert instance
    return instance


def cut_source():
    with subtest("Lose only the original derivation cache before the first grant"):
        instance = evaluator_instance()
        probe = shlex.join(curl + [primary + "/nix-cache-info"])
        worker.succeed(probe)
        evaluator.succeed("systemctl stop nix-serve")
        assert worker.execute(probe)[0] == 7
        # A separate stock Nix copy restricted to the lost source cannot
        # stage this derivation. No worker claim or route changes hands.
        worker.fail(shlex.join([
            "env", f"XDG_CACHE_HOME={state}/refusal", nix, "copy", "--derivation",
            "--option", "download-attempts", "1", "--option", "extra-trusted-public-keys", input_key,
            "--from", primary, "--to", "local", drv,
        ]), timeout=deadline)
        # Query the mirror's full advertised closure from the worker
        # without staging the paths or warming the managed launch cache.
        assert derivation_closure(worker, inputs) == baseline
        assert invalid(worker, drv, dependency, output) == {drv, dependency, output}
        for path in (drv, dependency, output):
            worker.succeed(f"test ! -e {path} && test ! -L {path}")
        for schema in ("hydra_reserved_evaluation", "hydra_reserved_evidenced"):
            assert sql(f"SELECT count(*) FROM {schema}.slot_grants") == "0"
        assert evaluator_instance() == instance
        return instance


def check_staging(instance):
    with subtest("Check the staged derivation against the original closure before offline replay"):
        assert evaluator_instance() == instance
        assert worker.execute(shlex.join(curl + [primary + "/nix-cache-info"]))[0] == 7
        assert derivation_closure(worker, "local") == baseline
        assert invalid(controller, output) == {output}
