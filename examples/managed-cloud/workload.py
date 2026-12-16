import json
import shlex
import time

state = "/var/lib/hydra-cloud"
directory = f"{state}/execution"
controller = "hydra-cloud-controller"
url = "http://frontend:8080/api/v1/jobsets/demo/hello"
drv = target["derivationPath"]
output = target["outputPath"]
evaluation = "hydra_reserved_evaluation"
build = "hydra_reserved_launch_completion"


def trigger(token, force=False):
    data = json.dumps({"triggerId": token, "force": force})
    response = evaluator.succeed(shlex.join([
        "curl", "-sS", "--max-time", "15", "--json", data, "-w", "\n%{http_code}", url + "/trigger",
    ]))
    body, status = response.strip().rsplit("\n", 1)
    assert status == ("409" if force else "202"), response
    return json.loads(body)


def query(statement):
    return shlex.join(["psql", "-h", "frontend", "-U", "hydra", "-XAt", "hydra", "-c", statement])


def history():
    # Each scalar subquery rejects duplicates, including unrelated grants.
    tables = ["hydra_jobset_run_registry.runs", "hydra_realization_registration.bindings"]
    tables.extend(f"{schema}.{table}" for schema in (evaluation, build)
                  for table in ("recoverable_requests", "recoverable_grants", "slot_grants"))
    tables.append(f"{build}.launches")
    fields = ", ".join(f"(SELECT row_to_json(r) FROM {table} r)" for table in tables)
    return json.loads(frontend.succeed(query(f"SELECT json_build_array({fields})")))


def journal():
    return json.loads(evaluator.succeed(shlex.join([
        "sqlite3", "-readonly", "-json", "-cmd", ".timeout 5000", f"{state}/reports.sqlite", """
        SELECT invocation, number, ordinal, next_ordinal, hex(source) AS source, hex(report) AS report,
               CAST(outcome AS TEXT) AS outcome FROM hydra_eval_attempts
        LEFT JOIN hydra_eval_reports USING (invocation, number) ORDER BY CAST(invocation AS INTEGER)
        """,
    ])))


def decode(blob):
    assert blob.startswith("\\x")
    return bytes.fromhex(blob[2:]).decode()


def check_grant(key, request, grant, slot, held):
    assert all(row["request_id"] == key and row["generation"] == 0 for row in (request, grant, slot))
    assert request["winning_operation"] == grant["operation"] == slot["operation"]
    assert slot["held"] is held and request["state"] == ("pending" if held else "succeeded")


def frontend_id():
    return frontend.succeed("systemctl show --value -p InvocationID hydra-cloud-web").strip()


def check_complete(run_id):
    deadline = time.monotonic() + 30
    while True:
        latest = json.loads(evaluator.succeed(f"curl -fsS --max-time 5 {url}"))["jobset"]["latest"]
        if latest["status"] == "succeeded" or time.monotonic() >= deadline:
            break
        time.sleep(0.2)
    assert str(latest["id"]) == str(run_id) and latest["status"] == "succeeded"
    finished, = latest["builds"]
    assert finished["worker"] == "managed" and finished["status"] == "succeeded"
    assert finished["outputPath"] == output


start_all()
assert evaluator_ip != builder_ip
frontend.wait_for_unit("postgresql-setup.service")
frontend.wait_for_unit("nginx.service")
frontend.fail(f"systemctl is-active {controller}")
evaluator.wait_for_open_port(20060, addr=evaluator_ip)
evaluator.fail("systemctl is-active hydra-cloud-worker")
builder.wait_for_unit("multi-user.target")
builder.fail("systemctl is-active hydra-cloud-evaluator")
builder.succeed(f"nix-instantiate --store local --add-root {state}/greeting.drv {jobs} -A greeting")
assert builder.succeed(f"readlink -f {state}/greeting.drv").strip() == drv
builder.succeed(f"nix-store --check-validity {drv}")
for host in (builder, evaluator):
    host.succeed(f"test ! -e {output}")
builder.succeed("systemctl start hold-output")
builder.wait_until_succeeds("test -e /run/holding-output")
evaluator.wait_until_succeeds(f"curl -fsS {url}")
# Let the installed poller provision all of its tables before the offline submission.
frontend.succeed(f"systemctl start {controller}")
frontend.wait_until_succeeds(query(f"SELECT count(*) FROM {build}.launches") + " | grep -x 0")
frontend.succeed(f"systemctl stop {controller}")

# Observe every release so an intervening release and recharge cannot be hidden.
frontend.succeed(query(f"""
    CREATE TABLE public.build_releases (prior json);
    CREATE FUNCTION public.record_release() RETURNS trigger LANGUAGE plpgsql AS $$
    BEGIN
      INSERT INTO public.build_releases VALUES (row_to_json(OLD));
      RETURN NULL;
    END;
    $$;
    CREATE TRIGGER record_release AFTER UPDATE OF held ON {build}.slot_grants
      FOR EACH ROW WHEN (OLD.held AND NOT NEW.held) EXECUTE FUNCTION public.record_release();
"""))
web_id = frontend_id()
assert web_id

with subtest("Register once while the poller is offline"):
    receipt = trigger("cold")
    invocation = receipt["runId"]
    assert invocation > 0 and receipt == dict(runId=invocation, durable=True, accepted=True, replayed=False)
    replay = receipt | {"replayed": True}
    assert trigger("cold") == replay
    run, *empty = history()
    assert run["invocation"] == invocation and decode(run["trigger_id"]) == "cold"
    assert all(row is None for row in empty)
    frontend.succeed(f"systemctl start {controller}")
    frontend.wait_until_succeeds(query(
        f"SELECT 1 FROM {evaluation}.slot_grants e, {build}.slot_grants b "
        "WHERE NOT e.held AND b.held") + " | grep -x 1")
    pending = history()
    registered, intent, request, producer, slot, work, grant, charge, launch = pending
    assert registered == run and launch is None
    check_grant(invocation, request, producer, slot, False)
    check_grant(intent["request_id"], work, grant, charge, True)
    entry, = journal()
    assert int(entry["invocation"]) == intent["invocation"] == invocation
    assert int(entry["number"]) == int(entry["ordinal"]) == int(intent["ordinal"]) == int(intent["attempt"]) == 0
    assert entry["next_ordinal"] == "1" and entry["outcome"] == '"completed"'
    binding = json.loads(decode(run["binding"]))["producer"]
    source = bytes(binding["journalSource"])
    assert json.loads(decode(producer["descriptor"])) == dict(
        invocation=str(invocation), attempt="0", authority=binding["authority"],
        profile=binding["profile"], operation=binding["operation"], profileBinding=source.decode())
    assert bytes.fromhex(entry["source"]) == b"\0hydra.jobset-operation.v1" + bytes(binding["operation"]) + source
    descriptor = decode(grant["descriptor"])
    assert descriptor.startswith("hydra-realization:1:")
    assert json.loads(descriptor.removeprefix("hydra-realization:1:")) == {
        **{key: value for key, value in target.items() if key != "key"},
        "profile": target["key"], "storeDir": "/nix/store",
    }
    report = json.loads(bytes.fromhex(entry["report"]))
    assert report["attrPath"] == json.loads(decode(intent["name"])) == ["greeting"]
    assert report["drvPath"] == drv and report["outputs"] == {"out": output}
    assert decode(intent["selection"]) == "out"
    assert json.loads(decode(intent["evidence"])) == {"derivationPath": drv, "outputs": [["out", output]]}

with subtest("Lose only the controller while the managed build is active"):
    builder.succeed(f"hydra-realization-worker --init-managed-nix {directory}")
    builder.succeed("systemctl start hydra-cloud-worker")
    builder.wait_for_open_port(20070, addr=builder_ip)
    scope = builder.succeed(f"cat {directory}/boundary.json").strip()
    occurrence = f'{grant["request_id"]}-0-{grant["assignment"]}'
    unit = "hydra-build-" + "-".join(map(str, json.loads(scope))) + f"-{occurrence}.service"
    builder.wait_until_succeeds(f"systemctl is-active --quiet {unit}")
    held = history()
    launch = held[-1]
    assert held[:-1] == pending[:-1]
    assert launch["state"] == "claimed" and launch["quiet_evidence"] is None
    assert all(launch[key] == grant[key] for key in ("request_id", "generation", "assignment"))
    assert decode(launch["occurrence"]) == occurrence and decode(launch["boundary"]) == scope
    decision = builder.succeed(f"cat {directory}/{occurrence}.decision").strip()
    assert json.loads(decision) == dict(
        request=str(grant["request_id"]), generation="0", assignment=str(grant["assignment"]),
        operation=str(grant["operation"]), claimant=str(grant["claimant"]),
        descriptor=decode(grant["descriptor"]), decision="admitted-bound-join")
    lost = time.monotonic()
    frontend.succeed(f"systemctl kill --signal=KILL {controller}")
    frontend.wait_until_succeeds(f"systemctl is-failed {controller}")
    assert trigger("cold") == replay
    assert trigger("cold", force=True)["code"] == "trigger_conflict"
    assert history() == held and journal() == [entry]
    builder.succeed(f"systemctl is-active {unit} && test ! -e {output} && test ! -e {directory}/{occurrence}.quiescence")

with subtest("Recover the original assignment and check the joined result"):
    frontend.succeed(f"systemctl start {controller}")
    frontend.wait_for_unit(f"{controller}.service")
    assert history() == held
    assert frontend_id() == web_id
    assert frontend.succeed(query("SELECT count(*) FROM public.build_releases")).strip() == "0"
    builder.succeed("touch /run/release-output")
    frontend.wait_until_succeeds(query(f"SELECT 1 FROM {build}.slot_grants WHERE NOT held") + " | grep -x 1")
    print(f"Controller loss to settlement observed in {time.monotonic() - lost:.3f}s")
    assert trigger("cold") == replay
    assert history() == pending[:5] + [
        work | {"state": "succeeded"}, grant, charge | {"held": False},
        launch | {"state": "retired-claimed", "quiet_evidence": "\\x" + b"whole-action-joined".hex()},
    ]
    assert journal() == [entry]
    joined = json.loads(builder.succeed(f"cat {directory}/{occurrence}.quiescence"))
    assert joined["version"] == 2 and joined["scope"] == scope and joined["admission"] == decision
    result, = json.loads(json.loads(joined["result"])["report"])
    assert result["drvPath"] == drv and result["outputs"] == {"out": output}
    builder.fail(f"systemctl is-active {unit}")
    builder.succeed(f"nix-store --check-validity {output}")
    assert builder.succeed(f"cat {output}/greeting.txt").strip() == "Hello from Hydra!"
    evaluator.succeed(f"test ! -e {output}")
    assert json.loads(frontend.succeed(query("SELECT prior FROM public.build_releases"))) == charge
    check_complete(invocation)

with subtest("Admit a fresh operation after the original release"):
    fresh = trigger("fresh")
    assert fresh["runId"] != invocation and not fresh["replayed"]
    frontend.wait_until_succeeds(query(
        f"SELECT count(DISTINCT occurrence) FROM {build}.launches "
        "WHERE state = 'retired-claimed' AND convert_from(quiet_evidence, 'UTF8') = 'whole-action-joined'"
    ) + " | grep -x 2")
    frontend.wait_until_succeeds(query("SELECT count(*) FROM public.build_releases") + " | grep -x 2")
    original, second = journal()
    assert original == entry and int(second["invocation"]) == fresh["runId"]
    assert second["source"] != original["source"] and second["outcome"] == '"completed"'
    assert trigger("fresh") == fresh | {"replayed": True}
    assert frontend_id() == web_id
    check_complete(fresh["runId"])
