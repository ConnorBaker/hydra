# Each coordinator is the deployed --reconcile process. Its local listener
# can accept registrations, but cannot grant a native realization.
def start_coordinators():
    query(leader, f"""
        CREATE TABLE public.coordinator_writes (
          action text, peer inet NOT NULL, app text NOT NULL, record jsonb NOT NULL
        );
        GRANT INSERT ON public.coordinator_writes TO hydra_registry;
        CREATE FUNCTION public.witness_write() RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN
          INSERT INTO public.coordinator_writes VALUES
            (TG_TABLE_NAME, inet_client_addr(), current_setting('application_name'), to_jsonb(NEW));
          RETURN NULL;
        END;
        $$;
        CREATE TRIGGER reserved AFTER INSERT ON {build_schema}.recoverable_requests
          FOR EACH ROW WHEN (NEW.state = 'pending' AND NEW.winning_operation IS NULL)
          EXECUTE FUNCTION public.witness_write();
        CREATE TRIGGER granted AFTER INSERT ON {build_schema}.recoverable_grants
          FOR EACH ROW WHEN (NEW.assignment IS NOT NULL) EXECUTE FUNCTION public.witness_write();
        CREATE TRIGGER retired AFTER UPDATE OF held ON {build_schema}.slot_grants
          FOR EACH ROW WHEN (OLD.held AND NOT NEW.held) EXECUTE FUNCTION public.witness_write();
    """)
    identities = {}
    for label, app in (("first", first), ("second", second)):
        phase = "reserve" if app is victim else "grant"
        app.succeed(f"touch {state}/delay-{phase} {state}/barrier && systemctl start hydra-reconciler")
        identities[label] = active(app, *stack)
        uid = identities[label][-1]
        assert app.succeed(f"cat {state}/reconciler-id") == uid
        app.wait_until_succeeds(f"journalctl -o cat _SYSTEMD_INVOCATION_ID={uid} | "
                                "grep -Fx 'Hydra reconciliation started'", timeout=timeout)
    assert identities["first"][-1] != identities["second"][-1]
    assert not query(leader, rows) and not writes(leader)
    return identities


def writes(member):
    sql = "SELECT json_build_array(action, host(peer), app, record) FROM public.coordinator_writes"
    return [json.loads(line) for line in query(member, sql).splitlines()]


def witness(action, app, row):
    label = "first" if app is first else "second"
    return [action, addresses[label], "hydra-reconciler-" + coordinators[label][-1], row]


def split_progress():
    # Each waiting marker precedes psql opening a connection. No pool or
    # request lock can be held by the corresponding delayed transaction.
    for app in apps:
        app.wait_until_succeeds(f"test -e {state}/waiting", timeout=timeout)
    pending = json.loads(query(leader, f"SELECT row_to_json(r) FROM {build_schema}.recoverable_requests r"))
    assert pending["state"] == "pending" and pending["generation"] == 0 and pending["winning_operation"] is None
    assert query(leader, "SELECT request_id FROM hydra_realization_registration.bindings "
                 f"WHERE invocation={registered['invocation']}") == str(pending["request_id"])
    assert writes(leader) == [witness("recoverable_requests", survivor, pending)]
    for table in ("recoverable_grants", "slot_grants", "launches"):
        assert query(leader, f"SELECT count(*) FROM {build_schema}.{table}") == "0"
    victim.succeed(f"unlink {state}/barrier")


def verify_writes(member, records):
    evidence = writes(member)
    for current in records[8]:
        key = current["request_id"]
        assigned, = [g for g in records[5] if g["request_id"] == key]
        slot, = [s for s in records[6] if s["request_id"] == key]
        assert assigned["assignment"] == 0 and assigned["operation"] == slot["operation"] == 0
        pending = current | {"state": "pending", "winning_operation": None, "success_reference": None}
        grantor = victim if key == rid else survivor
        evidence.remove(witness("recoverable_requests", survivor, pending))
        evidence.remove(witness("recoverable_grants", grantor, assigned))
        if not slot["held"]:
            # Only the worker can settle. Never attribute its write to the
            # remaining controller just because the latter observed success.
            release, = [e for e in evidence if e[0] == "slot_grants" and e[3] == slot]
            assert release[1] == addresses["worker"]
            evidence.remove(release)
    assert not evidence, evidence


def before_cut():
    assert ready_to_submit() == baseline
    for label, app in (("first", first), ("second", second)):
        assert active(app, *stack) == coordinators[label]
        app.succeed(f"test ! -e {state}/barrier && test ! -e {state}/timed-out")
    verify_writes(leader, initial)
    assert held() == original
    print(f"Both reconcilers committed on request {rid}, powering off grantor {lose_grantor}")


def after_cut():
    survivor.succeed(f"mkdir -m 700 {state}/after-cut")
    observed_pending(survivor, grant, f"{state}/after-cut")
    assert not victim.booted and held() == original
    verify_writes(leader, initial)


def check_survivor(records):
    assert not victim.booted and victim.process is not None and victim.process.poll() is not None
    assert active(survivor, *stack) == coordinators["first" if survivor is first else "second"]
    cluster, record = leader_key(leader)
    assert (cluster, record["lease"], record["create_revision"]) == baseline[0][1]
    verify_writes(leader, records)
    starts = []
    for row in records[7]:
        suffix = "-".join(map(str, json.loads(scope))) + "-" + blob(row["occurrence"]).decode() + ".service"
        starts.extend("hydra-" + role + "-" + suffix for role in ("executor", "build"))
    execution_starts(starts, starts)
