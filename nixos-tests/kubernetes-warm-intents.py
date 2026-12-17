labels = ("base", "burst", "reuse", "renewed", "lost") if grant_only else ("base", "burst", "reuse", "lost")
if "psql" in tools:
    labels = ("base", "burst", "reuse", "lost", "fresh")
if all_cold:
    labels = ("base", "burst")
outputs = []
placements = []


def instantiate(guest, label):
    drv = guest.succeed(shlex.join([tools["instantiate"], "--store", "daemon", "--argstr", "label",
                                    label, tools["jobs"]])).strip()
    output = guest.succeed(shlex.join([tools["nixStore"], "--store", "daemon", "-q", "--outputs", drv])).strip()
    guest.fail("test -e " + quote(output))
    return drv, output


with subtest("Stage identical derivations with no realized outputs on either host"):
    for guest in hosts:
        guest.succeed(shlex.join(["mkfifo", "-m", "0666", *(f"{gates}/{label}" for label in labels)]))
    for label in labels:
        drv, output = instantiate(kube1, label)
        assert instantiate(kube3, label) == (drv, output)
        outputs.append(output)
        descriptor = "hydra-realization:1:" + json.dumps(selector | {
            "profile": "builder", "derivationPath": drv, "outputName": "out", "outputPath": output,
        }, separators=(",", ":"), sort_keys=True)
        placements.append([{
            "id": name, "worker": name, "operation": str(73 + i), "claimant": claimants[i],
            "descriptor": descriptor, "demand": [{"name": name, "units": 1}],
        } for i, name in enumerate(names)])
    assert len(set(outputs)) == len(labels)


def enroll(job):
    # Seed only the same enrollment boundary as NamedRealization.py.
    # All registrations prefer A. Only committed capacity can force B.
    evidence = json.dumps({"placements": placements[job]}).encode().hex()
    sql(f"""
        BEGIN IMMEDIATE;
        INSERT INTO hydra_realization_intents VALUES ({job},'{job+1}','0',
            CAST('["job"]' AS BLOB), CAST('out' AS BLOB), '0', X'{evidence}');
        UPDATE hydra_realization_range SET next_request={job+1};
        COMMIT;
    """, registrations)


def admit(job):
    enroll(job)
    once()
    expect(job, "pending|1|")


def finish(job):
    i = int(job != 0)
    release(job, outputs[job])
    hosts[1-i].fail("test -e " + quote(outputs[job]))
