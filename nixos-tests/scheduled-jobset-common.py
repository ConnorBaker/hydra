import re
import time
from datetime import timedelta


timeout = timedelta(seconds=90)
state = tools["state"]
sqlite = str(tools["sqlite"])
nix = str(builder["nix"])
nix_store = str(builder["nixStore"])
journal = f"{state}/reports.sqlite"
ledger = f"{state}/ledger.sqlite"
registry = f"{state}/registry.sqlite"
limits = [{"name": name, "maximum": 1} for name in ("eval", "build")]
pool = {"pool": "scheduled", "resourceLimits": limits}
evaluation = {"worker": "producer", "claimant": "7", "operation": "17", "demand": [{"name": "eval", "units": 1}]}
build_resource = "eval" if shared_slot else "build"
placement = {"id": "one", "worker": "native", "claimant": "19", "operation": "29", "profile": "builder",
             "targetStore": "local", "demand": [{"name": build_resource, "units": 1}]}


def configure(machine, path, value):
    machine.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(value)]) + " > " + shlex.quote(path))


def configure_trust(machine, label, public_key):
    # VM images do not retain signatures. Endorse only this guest's base
    # shell and requisites before the trigger can introduce new data.
    base_key = f"{state}/base.key"
    machine.succeed(f"umask 077; {nix} key generate-secret --key-name {label} > {base_key}")
    base_public = machine.succeed(f"{nix} key convert-secret-to-public < {base_key}").strip()
    machine.succeed(shlex.join([
        nix, "--store", "local", "store", "sign", "--recursive", "--key-file", base_key, str(tools["bash"]),
    ]))
    machine.succeed(f"unlink {base_key}")
    return f"extra-trusted-public-keys = {public_key} {base_public}"


def narinfo(path):
    return path.split("/")[-1].split("-")[0] + ".narinfo"


def query(database, sql):
    return shlex.join([sqlite, "-readonly", "-cmd", ".timeout 5000", database, sql])


def scheduler(command):
    return shlex.join([str(tools["scheduler"]), command, f"{state}/queue.json", "--once"])


origin = "http://127.0.0.1:3000"
published = f"{state}/cache"
key = f"{state}/cache.key"
boundary = builder["state"]
evaluator_config = f"{state}/evaluator.json"


def setup_cache(controller, producer, delayed):
    for host in (controller, producer):
        host.wait_for_unit("nix-daemon.socket", timeout=timeout)
        host.succeed(f"install -d -m 0700 {state}")
    producer.succeed(f"install -d -m 0700 {state}/managed")
    # The worker's operator provisions the cache address and signer before
    # enrollment. No report or scheduler placement can choose these settings.
    producer.succeed(f"umask 077; {nix} key generate-secret --key-name scheduled > {key}")
    public_key = producer.succeed(f"{nix} key convert-secret-to-public < {key}").strip()
    worker_trust = configure_trust(controller, "controller-base", public_key)
    controller.succeed(shlex.join(["printf", "%s", f"NIX_CONFIG={worker_trust}"]) + f" > {state}/cache.env")
    source_trust = configure_trust(producer, "producer-base", public_key)
    producer.succeed(shlex.join(["printf", "%s", source_trust]) + f" > {state}/store-trust.conf")
    producer.succeed("systemctl restart nix-daemon.service")
    served = f"{state}/empty" if delayed else published
    producer.succeed(
        f"install -d -m 0700 {published} {state}/empty && "
        f"printf 'StoreDir: /nix/store\\n' > {served}/nix-cache-info && "
        f"ln -s {served} {state}/served-cache"
    )
    producer.succeed("systemctl start scheduled-cache")
    producer.wait_for_open_port(tools["cachePort"], timeout=timeout)


def configure_worker(controller, cache, executable, *, protect_output=False):
    managed = {"directory": f"{boundary}/execution", "systemdRun": builder["systemdRun"]}
    if protect_output:
        managed["retentionDirectory"] = f"{state}/retained"
    configure(controller, f"{boundary}/worker.json", {
        "nix": executable, "nixStore": nix_store,
        "ledger": pool | {"backend": "named-sqlite", "database": ledger, "executable": sqlite,
                          "durableLaunches": True, "claimant": placement["claimant"]},
        "managedNix": managed,
        "launchScopes": [{"key": placement["profile"], "originStore": "local", "targetStore": "local",
                          "storeDir": "/nix/store", "systems": [tools["system"]], "derivationCache": cache}],
    })


def publication(profile, selections):
    return {
        "nix": nix, "originStore": "daemon", "storeDir": "/nix/store",
        "cacheDirectory": published, "secretKey": key, "signer": "scheduled", "profile": profile, "selections": selections,
        "timeoutMs": 60000,
    }
