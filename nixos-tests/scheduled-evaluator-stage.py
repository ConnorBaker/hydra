"""Withhold a resolved input, inspect production staging, then isolate each evaluator."""

import datetime

stage_timeout = datetime.timedelta(seconds=120)
input_url = "http://inputcache:8000"
cache_probe = shlex.join([tools["curl"], "--noproxy", "*", "--fail", "--max-time", "5",
                          input_url + "/nix-cache-info"])
cache_dir = "/var/cache/comparison"


def cold(machine, paths):
    assert _worker_invalid(machine, builder, *paths) == set(paths)
    for path in paths:
        machine.succeed(f"test ! -e {shlex.quote(path)} && test ! -L {shlex.quote(path)}")


def publish_input(inputcache, rev):
    # Fresh bytes prevent the guest's shared read-only store from supplying
    # either path. Bash, selected via builtins.storePath, is a base tool.
    inputcache.succeed(f"cat /etc/comparison/{rev}.nix > /run/payload.nix && "
                       "echo \"# $(cat /proc/sys/kernel/random/uuid)\" >> /run/payload.nix")
    expression = ('let payload = builtins.toFile "payload.nix" (builtins.readFile /run/payload.nix); '
                  'in builtins.toFile "jobs.nix" "import ${payload}"')
    nix = [str(builder["nix"]), "--store", "local"]
    root = inputcache.succeed(shlex.join([*nix, "eval", "--impure", "--raw", "--expr", expression])).strip()
    # Pin expectations from the trusted originating store, independently of HTTP.
    paths = json.loads(inputcache.succeed(shlex.join([
        *nix, "path-info", "--recursive", "--json", "--json-format", "2", root,
    ])))["info"]
    meta = paths[root.split("/")[-1]]
    (payload,) = meta["references"]
    assert len(paths) == 2 and paths[payload]["references"] == []
    inputcache.succeed(shlex.join([*nix, "copy", "--to", "file:///var/cache/comparison", root]))
    narinfo = f"{cache_dir}/{payload[:32]}.narinfo"
    nar = inputcache.succeed(f"sed -n 's/^URL: //p' {narinfo}").strip()
    assert nar.startswith("nar/") and "/" not in nar[4:]
    return root, "/nix/store/" + payload, paths, nar


class InputStaging:
    def __init__(self, cache):
        self.cache = cache
        cache.wait_for_unit("multi-user.target", timeout=stage_timeout)
        self.inputs = {rev: publish_input(cache, rev) for rev in ("one", "two")}
        self.snapshots = {rev: row[0] for rev, row in self.inputs.items()}
        self.config = {"inputStaging": [
            {"profile": rev, "nix": builder["nix"], "nixStore": builder["nixStore"], "cache": input_url}
            for rev in self.inputs
        ]}
        with subtest("Reject wrong input sizes without populating either store"):
            cache.succeed("systemctl start comparison-inputs")
            for machine in (primary, alternate):
                machine.wait_for_unit("nix-daemon.socket", timeout=stage_timeout)
                machine.wait_until_succeeds(cache_probe, timeout=stage_timeout)
                for root, payload, paths, _ in self.inputs.values():
                    cold(machine, [root, payload])
                    meta = paths[root.split("/")[-1]]
                    bad = shlex.join([tools["lean"], "-DwarningAsError=true", "--run", tools["stage"],
                                      str(builder["nix"]), str(builder["nixStore"]), input_url, root,
                                      meta["narHash"], str(meta["narSize"] + 1), payload])
                    status, error = machine.execute(bad + " 2>&1", timeout=stage_timeout)
                    assert status != 0 and "missing references or changed root identities" in error, error
                    cold(machine, [root, payload])
            cache.succeed("systemctl stop comparison-inputs")

    def artifact(self, revision):
        root, _, paths, _ = self.inputs[revision]
        meta = paths[root.split("/")[-1]]
        return {"inputArtifact": {key: meta[key] for key in ("narHash", "narSize")}}

    def after_grant(self, machine, revision, withhold):
        root, payload, _, nar = self.inputs[revision]
        cold(machine, [root, payload])
        assert machine.execute(cache_probe)[0] == 7
        machine.succeed(f"echo {shlex.quote(payload)} > {state}/payload")
        if withhold:
            self.cache.succeed(f"mv {cache_dir}/{nar} /run/withheld")
        self.cache.succeed("systemctl start comparison-inputs")
        machine.wait_until_succeeds(cache_probe, timeout=stage_timeout)

    def access(self, revision, status):
        nar = self.inputs[revision][3]
        unit = self.cache.succeed("systemctl show -p InvocationID --value comparison-inputs").strip()
        assert unit
        self.cache.wait_until_succeeds(
            f"journalctl --no-pager -o cat _SYSTEMD_INVOCATION_ID={unit} | "
            + shlex.join(["grep", "-F", f'GET /{nar} HTTP/1.1" {status}']), timeout=stage_timeout)

    def offline(self, machine):
        self.cache.succeed("systemctl stop comparison-inputs")
        assert machine.execute(cache_probe)[0] == 7

    def repair(self, machine, revision):
        root, payload, _, nar = self.inputs[revision]
        self.access(revision, 404)
        cold(machine, [root, payload])
        self.cache.succeed(f"mv /run/withheld {cache_dir}/{nar}")
        machine.succeed(cache_probe.replace("nix-cache-info", nar) + " --head >/dev/null")

    def before_exec(self, machine, revision, count):
        machine.wait_until_succeeds(f"test $(wc -l < {state}/producers) -eq {count}", timeout=stage_timeout)
        self.access(revision, 200)
        self.offline(machine)
        root, _, expected, _ = self.inputs[revision]
        nix = [str(builder["nix"]), "--store", "daemon"]
        machine.succeed(shlex.join([*nix, "store", "verify", "--recursive", root]), timeout=stage_timeout)
        actual = json.loads(machine.succeed(shlex.join([
            *nix, "path-info", "--recursive", "--json", "--json-format", "2", root,
        ])))["info"]
        assert set(actual) == set(expected)
        for path, meta in expected.items():
            for key in ("narHash", "narSize", "references"):
                assert actual[path][key] == meta[key]
        machine.succeed(f"echo start > {state}/start", timeout=stage_timeout)
