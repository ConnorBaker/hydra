"""Withhold a resolved input, inspect production staging, then isolate each evaluator."""

import datetime

stage_timeout = datetime.timedelta(seconds=120)
input_url = "http://inputcache:8000"
cache_dir = "/var/cache/comparison"


def input_probe(url):
    return shlex.join([tools["curl"], "--noproxy", "*", "--fail", "--max-time", "5",
                       url + "/nix-cache-info"])


def input_archive(cache, path):
    narinfo = f"{cache_dir}/{path.split('/')[-1][:32]}.narinfo"
    nar = cache.succeed(f"sed -n 's/^URL: //p' {narinfo}").strip()
    assert nar.startswith("nar/") and "/" not in nar[4:]
    return nar


def input_access(cache, path, status):
    nar = input_archive(cache, path)
    unit = cache.succeed("systemctl show -p InvocationID --value comparison-inputs").strip()
    assert unit
    cache.wait_until_succeeds(
        f"journalctl --no-pager -o cat _SYSTEMD_INVOCATION_ID={unit} | "
        + shlex.join(["grep", "-F", f'GET /{nar} HTTP/1.1" {status}']), timeout=stage_timeout)


def verify_input(machine, store, root, expected):
    nix = [str(builder["nix"]), "--store", store]
    machine.succeed(shlex.join([*nix, "store", "verify", "--recursive", root]), timeout=stage_timeout)
    actual = json.loads(machine.succeed(shlex.join([
        *nix, "path-info", "--recursive", "--json", "--json-format", "2", root,
    ])))["info"]
    assert set(actual) == set(expected)
    for path, meta in expected.items():
        for key in ("narHash", "narSize", "references"):
            assert actual[path][key] == meta[key]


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
    inputcache.succeed(shlex.join([*nix, "copy", "--to", f"file://{cache_dir}", root]))
    return root, "/nix/store/" + payload, paths


def standalone_inputs(cache, machines, lean, script):
    cache.wait_for_unit("multi-user.target", timeout=stage_timeout)
    inputs = {rev: publish_input(cache, rev) for rev in ("one", "two")}
    with subtest("Reject wrong input sizes without populating either store"):
        cache.succeed("systemctl start comparison-inputs")
        for machine in machines:
            machine.wait_for_unit("nix-daemon.socket", timeout=stage_timeout)
            machine.wait_until_succeeds(input_probe(input_url), timeout=stage_timeout)
            for root, payload, paths in inputs.values():
                cold(machine, [root, payload])
                meta = paths[root.split("/")[-1]]
                bad = shlex.join([lean, "-DwarningAsError=true", "--run", script,
                                  str(builder["nix"]), str(builder["nixStore"]), input_url, root,
                                  meta["narHash"], str(meta["narSize"] + 1), payload])
                status, error = machine.execute(bad + " 2>&1", timeout=stage_timeout)
                assert status != 0 and "missing references or changed root identities" in error, error
                cold(machine, [root, payload])
        cache.succeed("systemctl stop comparison-inputs")
    return InputStaging(cache, input_url, inputs)


class InputStaging:
    def __init__(self, cache, url, inputs):
        self.cache = cache
        self.cache_probe = input_probe(url)
        self.inputs = inputs
        self.snapshots = {rev: row[0] for rev, row in inputs.items()}
        self.config = {"inputStaging": [
            {"profile": rev, "nix": builder["nix"], "nixStore": builder["nixStore"], "cache": url}
            for rev in inputs
        ]}

    def cold(self, machine, revision):
        cold(machine, self.inputs[revision][:2])

    def artifact(self, revision):
        root, _, paths = self.inputs[revision]
        meta = paths[root.split("/")[-1]]
        return {"inputArtifact": {key: meta[key] for key in ("narHash", "narSize")}}

    def after_grant(self, machine, revision, withhold=False):
        root, payload, _ = self.inputs[revision]
        cold(machine, [root, payload])
        assert machine.execute(self.cache_probe)[0] == 7
        machine.succeed(f"echo {shlex.quote(payload)} > {state}/payload")
        if withhold:
            nar = input_archive(self.cache, payload)
            self.cache.succeed(f"mv {cache_dir}/{nar} /run/withheld")
        self.cache.succeed("systemctl start comparison-inputs")
        machine.wait_until_succeeds(self.cache_probe, timeout=stage_timeout)

    def offline(self, machine):
        self.cache.succeed("systemctl stop comparison-inputs")
        assert machine.execute(self.cache_probe)[0] == 7

    def repair(self, machine, revision):
        root, payload, _ = self.inputs[revision]
        nar = input_archive(self.cache, payload)
        input_access(self.cache, payload, 404)
        cold(machine, [root, payload])
        self.cache.succeed(f"mv /run/withheld {cache_dir}/{nar}")
        machine.succeed(self.cache_probe.replace("nix-cache-info", nar) + " --head >/dev/null")

    def before_exec(self, machine, revision, count):
        machine.wait_until_succeeds(f"test $(wc -l < {state}/producers) -eq {count}", timeout=stage_timeout)
        root, payload, expected = self.inputs[revision]
        input_access(self.cache, payload, 200)
        self.offline(machine)
        verify_input(machine, "daemon", root, expected)
        machine.succeed(f"echo start > {state}/start", timeout=stage_timeout)
