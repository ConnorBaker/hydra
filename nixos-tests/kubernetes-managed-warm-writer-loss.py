"""Recover the launch and its registered worker together on the promoted writer."""

with subtest("Protect the managed warm pool and directory away from the retained worker"):
    control = kube1
    members = {"kube2": kube2, "kube3": kube3, "kube4": kube4}
    postgres_install(control, settings["operatorManifest"], settings["resources"])
    writer = postgres_protect(control)
    assert writer[1] in members
    peer = next(guest for node, guest in members.items() if node != writer[1])
    writer_ip = postgres_objects(control, "service/hydra-db-rw")["spec"]["clusterIP"]
    profile = (f"[fixture]\nhost={writer_ip}\ndbname=hydra\nuser=hydra\n"
               "password=fixture-hydra-postgres\ntarget_session_attrs=read-write\nconnect_timeout=5\n")
    kube1.succeed("umask 077 && " + postgres_shell_join(["printf", "%s", profile])
                  + " > " + quote(settings["stock"]["profile"]))


def managed_snapshot(pod):
    # Read the named Pod directly. A working Service or the directory alone
    # cannot show that this writer remembers consumption of the permission.
    row = postgres_sql(control, pod, """
        SELECT json_build_object(
          'history', encode(uuid_send(p.lineage), 'hex'), 'pool', p, 'fleet', f,
          'grant', g, 'slot', s, 'request', r, 'launch', l,
          'admitted', convert_from(w.instance, 'UTF8'), 'actor', convert_from(l.instance, 'UTF8'),
          'pin', pin, 'directory', d, 'route', json_build_array(
            d.revision, convert_from(d.worker, 'UTF8'), convert_from(d.host, 'UTF8'), d.port, d.draining))
        FROM hydra_resource_reserved.pool p, hydra_resource_reserved.warm_fleet f,
          hydra_executor_directory.pin pin,
          hydra_resource_reserved.recoverable_grants g
          JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
          JOIN hydra_resource_reserved.recoverable_requests r USING (request_id, generation)
          JOIN hydra_resource_reserved.warm_workers w ON w.claimant = g.claimant
          JOIN hydra_executor_directory.roles d ON d.claimant = g.claimant AND octet_length(d.journal) = 0
          LEFT JOIN hydra_resource_reserved.launches l USING (request_id, generation, assignment)
        WHERE r.winning_operation = g.operation
    """, direct=True)
    assert row
    return postgres_json.loads(row)


def check_worker_writer(current):
    expected = postgres_writer_ip(control, current)
    service_file, psql = stock["profile"], stock["psql"]
    assert isinstance(service_file, str) and isinstance(psql, str)
    command = postgres_shell_join(["env", "PGSERVICEFILE=" + service_file, psql,
                                   "-XqAtw", "-d", "service=fixture", "-c", "SELECT host(inet_server_addr())"])
    kube1.wait_until_succeeds(f'test "$({command})" = {quote(expected)}', timeout=timedelta(seconds=30))


def lose_writer(config, actor):
    def pause(phase):
        flag = f"{state}/{phase}"
        await_client(f"test -s {flag}.ready")
        owner, executor, build = kube1.succeed(f"cat {flag}.ready", timeout=short).splitlines()
        assert owner == actor and executor and build
        verify_owner(actor)
        return executor, build

    units = pause("pending")
    check_worker_writer(writer)
    prior = managed_snapshot(writer[0])
    assert prior["history"] == config["history"] and prior["admitted"] == actor
    assert prior["route"] == [1, actor, address, port, False]
    grant = prior["grant"]
    assert (grant["request_id"], grant["generation"], grant["operation"],
            grant["claimant"], grant["assignment"]) == (2**63, 1, 3, 19, 0)
    assert prior["request"]["state"] == "pending" and prior["slot"]["held"] and prior["slot"]["charges"] == [1]
    assert prior["launch"] is None and prior["actor"] is None
    kube1.succeed(f"touch {state}/pending.checked", timeout=short)

    assert pause("claimed") == units
    original = managed_snapshot(writer[0])
    launch = original["launch"]
    assert launch["state"] == "claimed" and launch["boundary"] and launch["occurrence"]
    assert launch["quiet_evidence"] is None
    assert original == prior | {"launch": launch, "actor": actor}
    assert postgres_quorum_ready(control) == writer
    members[writer[1]].crash()
    promoted = postgres_recover(control, writer)
    assert postgres_objects(control, "service/hydra-db-rw")["spec"]["clusterIP"] == writer_ip
    assert managed_snapshot(promoted[0]) == original
    check_worker_writer(promoted)
    assert topology() == initial
    verify_owner(actor)
    # The stock client retries Start before opening the FIFO. It compares
    # both active units, their journals and the original sandbox gate.
    kube1.succeed(f"touch {state}/claimed.checked", timeout=short)
