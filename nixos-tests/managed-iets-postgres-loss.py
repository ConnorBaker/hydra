# Nix may accept a content-addressed path without checking a signature.
# Independently verify each Ed25519 signature over its Nix fingerprint.
def write_base64(path, encoded):
    database.succeed(f"printf %s {shlex.quote(encoded)} | base64 -d > {path}")


def metadata(guest, store, drv):
    raw = guest.succeed(shlex.join([
        "nix", "--store", store, "path-info", "--json", "--json-format", "2",
        "--recursive", "--sigs", "--", drv,
    ]), timeout=timeout)
    return json.loads(raw)["info"]


def closure(table):
    assert all(row["storeDir"] == "/nix/store" for row in table.values())
    return {path: (row["narHash"], row["narSize"], row["references"]) for path, row in table.items()}


def signatures(table, key):
    import base64

    # SubjectPublicKeyInfo for Ed25519, with the producer's public bytes.
    der = bytes.fromhex("302a300506032b6570032100") + base64.b64decode(key.removeprefix("producer:"), validate=True)
    write_base64(f"{state}/public.der", base64.b64encode(der).decode())
    verify = (f"openssl pkeyutl -verify -pubin -inkey {state}/public.der -keyform DER "
              f"-rawin -in {state}/fingerprint -sigfile {state}/signature")
    previous = None
    for path, row in table.items():
        digest = database.succeed(shlex.join(["nix", "hash", "convert", "--hash-algo", "sha256",
                                               "--to", "nix32", row["narHash"]])).strip()
        refs = ",".join("/nix/store/" + ref for ref in row["references"])
        fingerprint = f"1;/nix/store/{path};sha256:{digest};{row['narSize']};{refs}"
        database.succeed(f"printf %s {shlex.quote(fingerprint)} > {state}/fingerprint")
        if previous is not None:
            database.fail(verify)
        signature, = row["signatures"]
        assert signature.startswith("producer:")
        write_base64(f"{state}/signature", signature.removeprefix("producer:"))
        database.succeed(verify)
        previous = signature


def committed_prefix(expected):
    sql = """
        SELECT convert_from(identity,'UTF8'), epoch, invocation, number, next_ordinal,
               outcome IS NULL, prelaunch, ordinal, encode(source,'hex'),
               replace(encode(report,'base64'), chr(10), '')
        FROM hydra_evaluation_journal.authority
        CROSS JOIN hydra_evaluation_journal.attempts
        LEFT JOIN hydra_evaluation_journal.reports USING (invocation, number)
    """
    psql = json.loads(settings["config"])["psql"]
    row, = database.succeed(shlex.join([psql, "-XAt", "-U", "capture", "-d", "capture", "-c", sql])).splitlines()
    values = row.split("|")
    assert values[:8] == [authority, "0", "89", "1", "1", "t", "f", "0"]
    assert len(values) == 10 and values[8] and values[9] == expected
    return row


with subtest("Lose the live evaluator after a selected report, without releasing the gate"):
    assert policy and database is not machine
    postmaster = identity("postgresql.service", database)
    witness = machine.succeed(f"base64 -w0 {state}/first-report").strip()
    prefix = committed_prefix(witness)
    origin = closure(metadata(machine, "daemon", recorded["drv"]))
    assert len(origin) == 2
    assert identity("first-listener.service") == old
    assert identity(capture) == capture_id and identity(unit) == command_id
    assert machine.succeed(f"test -p {gate} && cat /proc/{producer}/cgroup").strip() == group
    machine.crash()


with subtest("Read the original open report from the surviving journal through a fresh listener"):
    assert identity("postgresql.service", database) == postmaster
    assert committed_prefix(witness) == prefix
    database.succeed(f"test ! -e {state} && install -d -m 0700 {state} {replacement}")
    # Only the observing client uses this byte witness. No execution files
    # or store objects are supplied to the replacement listener.
    write_base64(f"{state}/first-report", witness)
    restart = configure(replacement, authority, database)
    assert listen("second-listener", restart, database)[1] != old[1]
    recovered = json.loads(observe("replay", restart, replacement, original, database))
    assert recovered == recorded
    drv, output = recovered["drv"], recovered["output"]
    assert re.fullmatch(r"/nix/store/[a-z0-9]{32}-managed-gated\.drv", drv)
    assert re.fullmatch(r"/nix/store/[a-z0-9]{32}-managed-gated", output)
    assert not database.succeed(f"find {replacement} -type f").strip()
    database.succeed(f"test ! -e {state}/launches && test ! -e {secret} && test ! -e {drv} && test ! -e {output}")


with subtest("Import only the signed derivation closure after producer loss"):
    source = "file://" + cache
    retained = metadata(database, source, drv)
    assert closure(retained) == origin
    signatures(retained, public_key)
    drv_name = drv.removeprefix("/nix/store/")
    dependency, = retained[drv_name]["references"]
    assert re.fullmatch(r"[a-z0-9]{32}-managed-input", dependency)
    assert set(retained) == {drv_name, dependency}
    root = f"{state}/cold"
    destination = "local?root=" + root
    database.succeed(f"test ! -e {root} && test ! -e /nix/store/{dependency}")
    nix = ["nix", "--option", "substitute", "false", "--trusted-public-keys", public_key]
    database.succeed(shlex.join([*nix, "copy", "--derivation", "--from", source, "--to", destination, "--", drv]),
                     timeout=timeout)
    database.succeed(shlex.join([*nix, "--store", destination, "store", "verify", "--recursive", "--", drv]),
                     timeout=timeout)
    assert closure(metadata(database, destination, drv)) == origin
    assert database.succeed(f"cat {root}/nix/store/{dependency}") == "surviving dependency"
    database.succeed(f"test -f {root}{drv} && test ! -e {root}{output} && test ! -e {state}/launches")
    assert json.loads(observe("replay", restart, replacement, original, database)) == recovered
    assert identity("postgresql.service", database) == postmaster
    assert committed_prefix(witness) == prefix
