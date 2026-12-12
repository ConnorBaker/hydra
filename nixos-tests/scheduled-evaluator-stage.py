"""Supply resolved jobsets to both evaluators before opening either queue."""

import datetime

stage_timeout = datetime.timedelta(seconds=120)
input_url = "http://inputcache:8000"
cache_probe = shlex.join([tools["curl"], "--noproxy", "*", "--fail", "--max-time", "5",
                          input_url + "/nix-cache-info"])
snapshots: dict[str, str] = {}


def cold(machine, paths):
    assert _worker_invalid(machine, builder, *paths) == set(paths)
    for path in paths:
        machine.succeed(f"test ! -e {shlex.quote(path)} && test ! -L {shlex.quote(path)}")


def publish_input(rev):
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
    return root, "/nix/store/" + payload, meta


with subtest("Verify both cold evaluator input closures independently of the serving cache"):
    inputcache.wait_for_unit("multi-user.target", timeout=stage_timeout)
    inputs = {rev: publish_input(rev) for rev in ("one", "two")}
    inputcache.succeed("systemctl start comparison-inputs")
    for machine in (primary, alternate):
        machine.wait_for_unit("nix-daemon.socket", timeout=stage_timeout)
        machine.wait_until_succeeds(cache_probe, timeout=stage_timeout)
        for rev, (root, payload, meta) in inputs.items():
            cold(machine, [root, payload])
            stage = [tools["lean"], "-DwarningAsError=true", "--run", tools["stage"],
                     str(builder["nix"]), str(builder["nixStore"]), input_url, root, meta["narHash"]]
            size = meta["narSize"]
            bad = shlex.join([*stage, str(size + 1), payload])
            status, error = machine.execute(bad + " 2>&1", timeout=stage_timeout)
            assert status != 0 and "missing references or changed root identities" in error, error
            cold(machine, [root, payload])
            machine.succeed(shlex.join([*stage, str(size), payload]), timeout=stage_timeout)
            snapshots[rev] = root
    inputcache.succeed("systemctl stop comparison-inputs")
    for machine in (primary, alternate):
        assert machine.execute(cache_probe)[0] == 7
