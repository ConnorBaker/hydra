"""Replicate both pinned inputs independently of the signed derivation cache."""


class PairedInput(InputStaging):
    def __init__(self, source, replica):
        with subtest("Replicate both input closures and retire their origin before placement"):
            source.start()
            replica.start()
            for guest in (source, replica):
                guest.wait_for_unit("multi-user.target", timeout=stage_timeout)
            inputs = {rev: publish_input(source, rev) for rev in ("one", "two")}
            source.succeed("systemctl start comparison-inputs")
            replica.wait_until_succeeds(input_probe(input_url), timeout=stage_timeout)
            replica.succeed(f"test ! -e {cache_dir} && test ! -L {cache_dir}")
            target = f"file://{cache_dir}"
            for root, payload, expected in inputs.values():
                cold(replica, [root, payload])
                replica.succeed(shlex.join([
                    str(builder["nix"]), "copy", "--from", input_url, "--to", target, root,
                ]), timeout=stage_timeout)
                input_access(source, root, 200)
                input_access(source, payload, 200)
                verify_input(replica, target, root, expected)
            source.succeed("systemctl stop comparison-inputs")
            assert replica.execute(input_probe(input_url))[0] == 7
            source.shutdown()
        super().__init__(replica, "http://inputreplica:8000", inputs)

    def after_grant(self, machine, revision, withhold=False):
        # The original guest is powered off. Either refusal or timeout is possible.
        assert machine.execute(input_probe(input_url))[0] in (7, 28)
        super().after_grant(machine, revision, withhold)

    def before_exec(self, machine, revision, count):
        input_access(self.cache, self.snapshots[revision], 200)
        super().before_exec(machine, revision, count)
