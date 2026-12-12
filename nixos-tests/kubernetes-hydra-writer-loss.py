with subtest("Crash the verified writer while a descendant remains in the other worker's unit"):
    # Read back the mounted service files without printing credentials.
    inspect_options = ('while IFS= read -r line; do case "$line" in '
                       'connect_timeout=*|keepalives*=*|tcp_user_timeout=*) echo "$line";; esac; done')
    for lane in lanes:
        guest = servers[lane["node"]]
        config = json.loads(guest.succeed(f"cat {settings['state']}/worker.json"))
        worker_options = guest.succeed(inspect_options + " < " + shlex.quote(config["ledger"]["postgres"]["serviceFile"]))
        web_options = web.kubectl("exec", f"deployment/hydra-web-{web.active}", "-c", f"web-{lane['name']}",
                                  "--", settings["bash"], "-c", inspect_options + ' < "$PGSERVICEFILE"')
        assert worker_options.splitlines() == settings["pgTimeouts"], worker_options
        assert web_options.splitlines() == settings["pgTimeouts"] * len(lanes), web_options
    print("Worker and gateway service options", settings["pgTimeouts"], flush=True)
    former = servers[before[1]]
    assert check_early(live) == live["early"]
    assert postgres_quorum_ready(observer) == before
    former.crash()
    after = postgres_recover(observer, before)
    assert cluster_ip(observer, "hydra-db-rw") == database_ip
    promoted = postgres_writer_ip(observer, after)
    for lane in lanes:
        assert web.query(lane, "SELECT host(inet_server_addr()) WHERE NOT pg_is_in_recovery()") == promoted
    assert web.execution(live) == live["early"][2]
    assert web.execution(finished) == settled
    replay(live)
    assert check_early(live) == live["early"]
    replay(finished)
    assert web.execution(finished) == settled
    finished["browser"].wait_for_result(finished["early"][0]["invocation"], evaluation="succeeded")


def promoted_settlement():
    # Query the promoted server independently of Service routing and the web
    # process. Keep unjoined rows visible if a transition is missing.
    return postgres_sql(observer, after[0], """
        SELECT json_build_array(pg_is_in_recovery(),
          (SELECT json_build_array(invocation, convert_from(trigger_id, 'UTF8'))
             FROM hydra_jobset_run_registry.runs),
          (SELECT json_build_array(request_id, generation, operation, held)
             FROM hydra_reserved_launch_completion.slot_grants),
          (SELECT json_build_array(assignment, convert_from(occurrence, 'UTF8'), state,
                                   convert_from(quiet_evidence, 'UTF8'))
             FROM hydra_reserved_launch_completion.launches));
    """, live["database"], direct=True)


def explain_settlement_failure():
    guest = servers[live["node"]]
    state = settings["state"]
    probes = {
        "promoted receipt, slot and launch": promoted_settlement,
        "promoted activity": lambda: postgres_sql(observer, after[0], """
            SELECT client_addr, state, wait_event_type, wait_event, now() - query_start
              FROM pg_stat_activity WHERE datname = current_database() AND pid <> pg_backend_pid()
        """, live["database"], direct=True),
        "browser latest": live["browser"].latest,
        "worker join": lambda: guest.execute(
            f"ls -l {state}/execution && cat {state}/descendant-joined {state}/execution/*.decision "
            f"{state}/execution/*.quiescence"),
        "worker journal": lambda: guest.execute(join([
            "journalctl", "--no-pager", "-n", "50", "-u", settings["unit"],
        ])),
        "worker PostgreSQL sockets": lambda: guest.execute("ss -ntpo 'dport = :5432'"),
        "web log": lambda: postgres_kubectl(
            observer, "-n", NAMESPACE, "logs", f"deployment/hydra-web-{web.active}",
            "-c", f"web-{live['name']}", "--tail=50", "--limit-bytes=8192"),
    }
    for label, probe in probes.items():
        try:
            print(label, probe())
        except Exception as error:
            print(label, "unavailable", error)


with subtest("Settle the original charged attempt on the promoted database before writer rejoin"):
    try:
        final = settle(live)
        receipt, grant = live["early"][:2]
        observed = promoted_settlement()
        assert observed and json.loads(observed) == [
            False, [receipt["invocation"], live["token"]],
            [grant["request"], grant["generation"], grant["operation"], False],
            [grant["assignment"], final["occurrence"], final["state"], final["quiescence"]],
        ], observed
    except Exception:
        explain_settlement_failure()
        raise
    former.start()
    former.wait_for_unit("k3s.service", timeout=timeout)
    postgres_rejoin(observer, before, after)
    for lane in lanes:
        replay(lane)
        assert web.execution(lane) == (final if lane is live else settled)
        lane["browser"].wait_for_result(lane["early"][0]["invocation"], evaluation="succeeded")
