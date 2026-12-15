# Stock Nix file cache with a signing key outside the served directory.
def cache_signer(producer, nix, key):
    producer.succeed(f"umask 077; {nix} key generate-secret --key-name scheduled > {key}")
    return producer.succeed(f"{nix} key convert-secret-to-public < {key}").strip()


def cache_keys(machine, nix, directory, label, public_key, *extra_roots):
    # VM images do not retain signatures. Endorse only this guest's base
    # shell, explicit seed roots and requisites before the trigger can introduce new data.
    base_key = f"{directory}/base.key"
    machine.succeed(f"umask 077; {nix} key generate-secret --key-name {label} > {base_key}")
    base_public = machine.succeed(f"{nix} key convert-secret-to-public < {base_key}").strip()
    machine.succeed(shlex.join([
        nix, "--store", "local", "store", "sign", "--recursive", "--key-file", base_key, str(tools["bash"]), *extra_roots,
    ]))
    machine.succeed(f"unlink {base_key}")
    return [public_key, base_public]


def narinfo(path):
    return path.split("/")[-1].split("-")[0] + ".narinfo"


def publication_config(nix, published, key, profile, selections):
    return {
        "nix": nix, "originStore": "daemon", "storeDir": "/nix/store",
        "cacheDirectory": published, "secretKey": key, "signer": "scheduled", "profile": profile, "selections": selections,
        "timeoutMs": 60000,
    }
