# Keep the named ledger on kube2. Only executor enrollment moves between
# database hosts. Choose both evaluator/worker pairs after observing quorum.
with subtest("Place both evaluator and worker pairs away from the synchronous directory writer"):
    members = {"kube1": kube1, "kube3": kube3, "kube4": kube4}
    postgres_install(kube2, tools["operatorManifest"], tools["resources"])
    writer = postgres_protect(kube2)
    worker_nodes = [node for node in members if node != writer[1]]
    assert len(worker_nodes) == 2
    hosts = tuple(members[node] for node in worker_nodes)
    writer_ip = postgres_objects(kube2, "service/hydra-db-rw")["spec"]["clusterIP"]
    service = (f"[directory]\nhost={writer_ip}\ndbname=hydra\nuser=hydra\n"
               "password=fixture-hydra-postgres\ntarget_session_attrs=read-write\nconnect_timeout=5\n")
    kube2.succeed("umask 077 && " + shlex.join(["printf", "%s", service]) + " > /run/warm-pg-service.conf")


def directory_command(*args):
    return kube2.succeed(shlex.join([tools["scheduler"], "directory", queue_file, *args]), timeout=timeout)


def enroll(role, instance, endpoint):
    path = "/run/warm-enrollment.json"
    empty = pins | {"role": role, "revision": "0", "entry": None}
    assert json.loads(directory_command("show", *role)) == empty
    config(path, empty)
    directory_command("register", path, instance, endpoint["host"], str(endpoint["port"]))
    entry = {"instance": instance, "host": endpoint["host"], "port": endpoint["port"], "draining": False}
    assert json.loads(directory_command("show", *role)) == empty | {"revision": "1", "entry": entry}


def enroll_directory():
    directory_command("provision")
    for host, offer, endpoint in zip(hosts, offers, evaluators, strict=True):
        instance = host.succeed("systemctl show scheduled-evaluator -p InvocationID --value").strip()
        assert instance
        enroll(["evaluation", offer["claimant"], endpoint["authority"]], instance, endpoint)
    enroll(["realization", claimants[0]], baseline[0], routes[0])


def directory_rows(pod):
    # Bypass the Service to compare the actual promoted database with its predecessor.
    return postgres_sql(kube2, pod, """
        SELECT claimant, journal, revision, worker, host, port, draining
          FROM hydra_executor_directory.roles ORDER BY claimant, journal
    """, direct=True)


def lose_writer():
    check_routes()
    expect(0, "pending|1|claimed")
    before = snapshot()
    rows = directory_rows(writer[0])
    assert rows and len(rows.splitlines()) == 3
    assert postgres_quorum_ready(kube2) == writer
    members[writer[1]].crash()
    promoted = postgres_recover(kube2, writer)
    assert promoted[1] in worker_nodes and directory_rows(promoted[0]) == rows
    assert postgres_objects(kube2, "service/hydra-db-rw")["spec"]["clusterIP"] == writer_ip
    saved = json.loads(directory_command("show", "realization", claimants[0]))
    assert saved == pins | {"role": ["realization", claimants[0]], "revision": "1", "entry": {
        "instance": baseline[0], "host": services[0], "port": port, "draining": False,
    }}
    assert snapshot() == before
    expect(0, "pending|1|claimed")
    check_routes()
    return promoted, rows


def enroll_standby(recovery):
    promoted, rows = recovery
    # B has a stable Service but no enrollment. A still holds the only
    # eligible slot. Reconciliation may grant B only after registration.
    once()
    assert sql(f"SELECT count(*) FROM hydra_resource_reserved_grants WHERE request_id='{2**63 + 1}'") == "0"
    expect(0, "pending|1|claimed")
    assert cold()
    enroll(["realization", claimants[1]], "cold-20", routes[1])
    assert postgres_writer(kube2) == promoted
    updated = directory_rows(promoted[0])
    assert updated and len(updated.splitlines()) == 4 and set(rows.splitlines()) < set(updated.splitlines())
