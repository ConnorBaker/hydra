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
        original_view = live["browser"].wait_for_result(receipt["invocation"], evaluation="succeeded")
    except Exception:
        explain_settlement_failure()
        raise


def writer_history(pod, *, both=False):
    # Read each relation independently. A join can conceal an extra receipt
    # without a registration, or a missing record of the original settlement.
    history = postgres_sql(observer, pod, """
        SELECT json_build_array(pg_is_in_recovery(),
          (SELECT json_agg(r ORDER BY invocation) FROM hydra_jobset_run_registry.runs r),
          (SELECT json_agg(b ORDER BY invocation) FROM hydra_realization_registration.bindings b),
          (SELECT json_agg(r ORDER BY request_id) FROM hydra_reserved_launch_completion.recoverable_requests r),
          (SELECT json_agg(g ORDER BY request_id) FROM hydra_reserved_launch_completion.recoverable_grants g),
          (SELECT json_agg(s ORDER BY request_id) FROM hydra_reserved_launch_completion.slot_grants s),
          (SELECT json_agg(l ORDER BY request_id) FROM hydra_reserved_launch_completion.launches l));
    """, live["database"], direct=True)
    if not history:
        return None
    recovering, runs, bindings, *tables = json.loads(history)
    if not both:
        # Reservations may precede dispatch. Only a worker can claim a launch.
        assert len(tables[-1]) == 1
    original_rows = []
    fresh_rows = []
    for rows in tables:
        (original_row,) = [row for row in rows if row["request_id"] == grant["request"]]
        original_rows.append(original_row)
        if both:
            if recovering and len(rows) == 1:
                return None  # Standby has not replayed this insert yet.
            (fresh_row,) = [row for row in rows if row["request_id"] != grant["request"]]
            assert fresh_row["request_id"] == new["request_id"]
            fresh_rows.append(fresh_row)
    return [recovering, runs, bindings, *original_rows, *fresh_rows]


def settled_view(run):
    (build,) = run["builds"]
    result = tuple(build[key] for key in ("selection", "status", "worker", "derivationPath", "outputPath"))
    return run["id"], run["source"], run["status"], run["evaluation"]["status"], result


def check_pending_selection(run):
    assert run["id"] == second["invocation"] and run["status"] == "pending", run
    assert run["evaluation"]["status"] == "succeeded", run
    (build,) = run["builds"]
    assert build["status"] in ("pending", "running") and build.get("outputPath") is None, run
    assert build["selection"] == {"name": live["output"], "output": "out"}, build
    assert build["derivationPath"] == live["realization"]["derivationPath"], build


def check_latest():
    check_pending_selection(browser.latest())
    host.succeed(f"test $(systemctl show --property=ActiveState --value {unit}) = inactive")
    assert host.succeed(f"cat {settings['state']}/build-invocations").splitlines() == [identity[1]]
    assert writer_history(after[0]) == admitted


def replay_admissions(check=check_latest):
    browser.wait_ready()
    check()
    for token, invocation in [(live["token"], receipt["invocation"]), (fresh, second["invocation"])]:
        replay_admission(browser, token, invocation)
        check()


with subtest("Admit a fresh selection on the promoted writer with the settled worker stopped"):
    host.succeed(f"systemctl stop {unit}")
    host.wait_for_closed_port(settings["port"], timeout=timeout)
    recovering, (original,), (selection,), *settlement = writer_history(after[0])
    assert not recovering and all(settlement)
    browser = live["browser"]
    fresh = browser.form()
    assert fresh != live["token"]
    browser.submit(fresh)
    postgres_eventually(lambda: web.query(live, "SELECT count(*) FROM hydra_realization_registration.bindings") == "2",
                        "the second registration on the promoted database")
    admitted = writer_history(after[0])
    recovering, (first, second), (old, new), *retained = admitted
    assert not recovering and (first, old, retained) == (original, selection, settlement)
    assert second["invocation"] > receipt["invocation"] and bytes.fromhex(second["trigger_id"][2:]).decode() == fresh
    assert new["invocation"] == second["invocation"] and new["request_id"] != grant["request"]
    assert all(new[key] == old[key] for key in ("name", "selection", "evidence"))
    first_epoch, second_epoch = (
        json.loads(bytes.fromhex(row["binding"][2:]))["producer"]["historyEpoch"]
        for row in (first, second)
    )
    assert first_epoch != second_epoch, (first_epoch, second_epoch)
    check_fresh_report(second, new, terminal=False)
    release_evaluator(kube4, timeout, live["name"])
    browser.wait_for_evaluation(second["invocation"])
    check_fresh_report(second, new, terminal=True)
    replay_admissions()


with subtest("Retain both admissions and the original settlement across writer rejoin"):
    former.start()
    former.wait_for_unit("k3s.service", timeout=timeout)
    postgres_rejoin(observer, before, after)
    replay(finished)
    assert web.execution(finished) == settled
    finished["browser"].wait_for_result(finished["early"][0]["invocation"], evaluation="succeeded")
    replay_admissions()
    postgres_eventually(lambda: writer_history(before[0]) == [True, *admitted[1:]],
                        "both Hydra registrations and the original settlement on the rejoined standby")


def fresh_execution():
    history = writer_history(after[0], both=True)
    assert history[:-4] == admitted
    request, assignment, slot, launch = history[-4:]
    assert request["generation"] == assignment["generation"] == slot["generation"] == launch["generation"] == 0
    assert request["winning_operation"] == assignment["operation"] == slot["operation"]
    assert launch["assignment"] == assignment["assignment"]
    occurrence = "-".join(str(assignment[field]) for field in ("request_id", "generation", "assignment"))
    assert occurrence != final["occurrence"] and bytes.fromhex(launch["occurrence"][2:]).decode() == occurrence
    assert launch["boundary"] == settlement[3]["boundary"]
    return history


def check_rebuilt():
    assert host.succeed(f"cat {state}/build-invocations").splitlines() == commands
    assert not _worker_invalid(host, settings, derivation, output)
    assert host.succeed(join(["cat", output])) == live["name"] + " Kubernetes Hydra artifact\n"


def check_completed():
    browser.wait_for_result(second["invocation"], evaluation="succeeded")
    assert fresh_execution() == completed
    check_rebuilt()


def check_absent_output():
    check_latest()
    assert _worker_invalid(host, settings, derivation, output) == {output}
    host.succeed(f"test ! -e {quote(output)} && test ! -L {quote(output)}")


with subtest("Read the original success and pending successor while the worker output is absent"):
    state = settings["state"]
    derivation = live["realization"]["derivationPath"]
    output = live["realization"]["outputPath"]
    assert postgres_writer(observer) == after
    assert web.query(live, "SELECT host(inet_server_addr()) WHERE NOT pg_is_in_recovery()") == promoted
    # Both requests select the same path. In this local, non-substituting
    # store a second Nix command alone would also count a warm cache hit.
    assert not _worker_invalid(host, settings, derivation, output)
    host.succeed(join([settings["nixStore"], "--store", "local", "--delete", output]))
    host.succeed(f"mv {state}/descendant {state}/first-descendant && "
                 f"mv {state}/descendant-joined {state}/first-descendant-joined")
    # The original result records the winner independently of current store contents.
    check_absent_output()
    prior = browser.historical_run(first_epoch, first["invocation"], status="succeeded")
    assert settled_view(prior) == settled_view(original_view), prior
    pending = browser.historical_run(second_epoch, second["invocation"], status="pending")
    check_pending_selection(pending)
    assert pending["source"] == live["evaluator"]["source"], pending
    assert pending["builds"][0].get("worker") is None, pending
    assert all(run["builds"][0].get("publication") is None for run in (prior, pending))
    check_absent_output()


with subtest("Restore worker capacity and rebuild the fresh selection from an absent output"):
    host.succeed(f"test ! -e {quote(output)} && systemctl start {unit}")
    host.wait_for_open_port(settings["port"], timeout=timeout)
    host.wait_until_succeeds(f"test -s {state}/descendant && test -f {quote(output)}", timeout=timeout)
    held = fresh_execution()
    request, assignment, slot, launch = held[-4:]
    assert request["state"] == "pending" and slot["held"]
    assert launch["state"] == "claimed" and launch["quiet_evidence"] is None
    occurrence = bytes.fromhex(launch["occurrence"][2:]).decode()
    scope = wait_builder_gate(host, settings, occurrence, timeout)
    assert scope == bytes.fromhex(final["boundary"]).decode()
    commands = host.succeed(f"cat {state}/build-invocations").splitlines()
    assert len(commands) == 2 and commands[0] == identity[1]
    check_rebuilt()
    check_pending_selection(browser.latest())
    assert fresh_execution() == held


with subtest("Join the second occurrence and replay both tokens against both retained settlements"):
    host.succeed(f"printf '%s\\n' release > {state}/descendant-release", timeout=timeout)
    host.wait_until_succeeds(f"test -s {state}/descendant-joined", timeout=timeout)
    browser.wait_for_result(second["invocation"], evaluation="succeeded")
    completed = [
        *admitted, request | {"state": "succeeded"}, assignment, slot | {"held": False},
        launch | {"state": final["state"], "quiet_evidence": settlement[3]["quiet_evidence"]},
    ]
    postgres_eventually(lambda: fresh_execution() == completed, "fresh launch retirement and release of its slot")
    decision, transcript = builder_join(host, settings, occurrence)
    expected = {key: str(assignment[key]) for key in ("generation", "operation", "claimant", "assignment")}
    assert decision == expected | {
        "request": str(new["request_id"]), "descriptor": bytes.fromhex(assignment["descriptor"][2:]).decode(),
        "decision": "admitted-bound-join",
    }
    work = json.loads(transcript)["work"]
    assert (work["derivationPath"], work["output"], work["expectedPath"]) == (derivation, "out", output)
    replay_admissions(check_completed)
    check_fresh_report(second, new, terminal=True)
    postgres_eventually(lambda: writer_history(before[0], both=True) == [True, *completed[1:]],
                        "both completed executions on the rejoined standby")


with subtest("Read both historical run results with distinct issuance and equal outputs"):
    fresh_view = browser.wait_for_result(second["invocation"], evaluation="succeeded")
    for epoch, wrong_epoch, expected in ((first_epoch, second_epoch, original_view),
                                         (second_epoch, first_epoch, fresh_view)):
        historical = browser.historical_run(epoch, expected["id"], status="succeeded")
        assert settled_view(historical) == settled_view(expected), (historical, expected)
        browser.reject_history(wrong_epoch, expected["id"])
    assert fresh_view["id"] != original_view["id"]
    assert fresh_view["builds"][0]["outputPath"] == original_view["builds"][0]["outputPath"] == output
    assert settled_view(browser.wait_for_result(second["invocation"], evaluation="succeeded")) == settled_view(fresh_view)
    assert fresh_execution() == completed
