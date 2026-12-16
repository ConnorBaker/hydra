"""Retain the original browser bytes and compare both authority histories on replacement."""

import json
import os
import sys
from pathlib import Path

from PostgresNativeWorkerGateway import (
    EVALUATION_SCHEMA,
    LAUNCH_SCHEMA,
    PROJECT,
    SERVICE,
    check_execution,
    checked,
    http,
    settled_execution,
    sql_command,
    until,
)
from RoutedBrowser import Form


def snapshot(query):
    relations = [
        ("hydra_jobset_run_registry.runs", "invocation"),
        ("hydra_realization_registration.bindings", "invocation"),
        *[(f"{LAUNCH_SCHEMA}.{name}", "request_id") for name in
          ("recoverable_requests", "recoverable_grants", "slot_grants", "launches")],
        *[(f"{EVALUATION_SCHEMA}.{name}", "request_id") for name in
          ("recoverable_requests", "recoverable_grants", "slot_grants")],
    ]
    fields = ", ".join(f"(SELECT json_agg(r ORDER BY {key}) FROM {table} r)" for table, key in relations)
    return json.loads(query(f"SELECT json_build_array({fields})"))


def save(work, query, history, completed, forms, receipts):
    rows = snapshot(query)
    assert all(len(table) == 2 for table in rows)
    for run in completed:
        assert all(row in table for row, table in zip(run, rows[:6], strict=True))
    assert all(not grant["held"] for grant in rows[-1])
    requests = [{"url": form.url, "request": form.request.hex(), "trigger": form.trigger, "receipt": receipt}
                for form, receipt in zip(forms, receipts, strict=True)]
    (work / "saved.json").write_text(json.dumps({"rows": rows, "history": history, "requests": requests}))


def added_execution(query, saved, invocation):
    rows = snapshot(query)
    delta = []
    for table, previous in zip(rows, saved["rows"], strict=True):
        assert len(table) == len(previous) + 1
        for row in previous:
            table.remove(row)
        delta.append(table[0])
    assert all(row["request_id"] == invocation for row in delta[6:]) and not delta[-1]["held"]
    assert delta[6]["state"] == "succeeded"
    assert delta[6]["winning_operation"] == delta[7]["operation"] == delta[8]["operation"]
    assert delta[5]["boundary"] == saved["rows"][5][0]["boundary"]
    return delta


def recover(work, origin, psql, service_file, mode="all"):
    saved = json.loads((work / "saved.json").read_text())
    profiles = json.loads((work / "gateway.json").read_text())["remote"]["realizationWorker"]["profiles"]
    env = {"PGSERVICEFILE": service_file, "PGCONNECT_TIMEOUT": "5"}

    def query(sql):
        return checked(sql_command(psql, SERVICE + "_replica", sql), env=env)

    def history():
        # Observe the published route without running provision or promotion again.
        return json.loads(checked(sql_command(psql, SERVICE + "_route", """
            SELECT json_build_array(
                (SELECT row_to_json(r) FROM hydra_promotion_route.routes r),
                (SELECT row_to_json(o) FROM hydra_promotion_route.operations o))
        """), env=env))

    assert history() == saved["history"]
    assert snapshot(query) == saved["rows"]
    for name, profile, request in zip(("managed", "other"), profiles[:2], saved["requests"], strict=True):
        form = Form(origin, PROJECT, name, until)
        assert form.url == request["url"]
        form.request = bytes.fromhex(request["request"])
        invocation = form.submit(replay=True)
        assert invocation == int(request["receipt"]["runId"])
        form.completed(invocation, profile)
        assert http(18093, True, request["trigger"], route=f"/api/v1/jobsets/{PROJECT}/{name}") == request["receipt"]
    assert snapshot(query) == saved["rows"]

    if mode == "replay":
        return

    fresh = Form(origin, PROJECT, "fresh", until)
    invocation = fresh.submit(replay=False)
    assert invocation not in [row["invocation"] for row in saved["rows"][0]]
    route = f"/api/v1/jobsets/{PROJECT}/fresh"

    controlled = mode in ("builder", "reboot")
    if controlled:
        until(lambda: query(f"SELECT 1 FROM {LAUNCH_SCHEMA}.launches WHERE state='claimed'"),
              "the replacement builder to claim the third launch")
        held = added_execution(query, saved, invocation)
        occurrence = check_execution(held[:6], invocation, profiles[2], fresh.trigger)
        grant = held[3]
        admission = {key: str(grant[key]) for key in ("generation", "operation", "claimant", "assignment")}
        admission.update(request=str(grant["request_id"]), descriptor=bytes.fromhex(grant["descriptor"][2:]).decode(),
                         decision="admitted-bound-join")
        (work / "admission.json").write_text(json.dumps(admission))
        (work / "occurrence").write_text(occurrence)
        cuts = ("offline", "reopened")
        if mode == "reboot":
            receipt = http(18093, True, fresh.trigger, route=route)
            assert receipt["durable"] and receipt["replayed"] and int(receipt["runId"]) == invocation
            cuts = ("offline", "joined", "powered-off", "booted")
        for cut in cuts:
            until((work / cut).exists, f"worker listener {cut}", seconds=120)
            assert fresh.submit(replay=True) == invocation
            if mode == "reboot":
                assert http(18093, True, fresh.trigger, route=route) == receipt
            assert added_execution(query, saved, invocation) == held
            assert history() == saved["history"]
            (work / f"{cut}-checked").touch()

    def finished():
        latest = http(18093, route=route)["jobset"]["latest"]
        assert latest["id"] == invocation and latest["status"] != "failed", latest
        return latest["status"] == "succeeded"

    until(finished, "the replacement to finish a distinct build")
    fresh.completed(invocation, profiles[2])
    assert fresh.submit(replay=True) == invocation
    # A visible terminal result can precede the separate worker retirement RPC.
    # Keep checking the original rows while waiting for that charge to clear.
    stage = 0

    def released():
        nonlocal stage
        current = added_execution(query, saved, invocation)
        if current[4]["held"]:
            assert current[2]["state"] == "succeeded"
            if controlled:
                expected = settled_execution(held[:6])
                assert current[:5] == expected[:4] + [held[4]]
                assert current[6:] == held[6:]
                stages = (held[5], held[5] | {"state": "retired-claimed"}, expected[5])
                assert current[5] in stages[stage:], "retirement changed or regressed"
                stage = stages.index(current[5])
            return None
        return current

    delta = until(released, "retirement of the completed realization grant")
    check_execution(delta[:6], invocation, profiles[2], fresh.trigger, settled=True)
    if controlled:
        assert delta == settled_execution(held[:6]) + held[6:]
    assert history() == saved["history"]

    if mode == "reboot":
        assert http(18093, True, fresh.trigger, route=route) == receipt
        # Retain the three complete histories. Reuse a prepared output but
        # require a separate evaluation, grant, managed occurrence and join.
        previous = [table + [row] for table, row in zip(saved["rows"], delta, strict=True)]
        (work / "settled").touch()
        until((work / "verified").exists, "the first joined occurrence on disk after settlement")
        later = Form(origin, PROJECT, "other", until)
        assert later.trigger["triggerId"] != saved["requests"][1]["trigger"]["triggerId"]
        next_run = later.submit(replay=False)
        assert next_run > invocation

        def done():
            latest = http(18093, route=f"/api/v1/jobsets/{PROJECT}/other")["jobset"]["latest"]
            assert latest["id"] == next_run and latest["status"] != "failed", latest
            return latest["status"] == "succeeded"

        until(done, "a fresh submission to reuse capacity after the original join")
        later.completed(next_run, profiles[1])
        assert later.submit(replay=True) == next_run

        def settled():
            rows = added_execution(query, {"rows": previous}, next_run)
            return rows if not rows[4]["held"] else None

        fourth = until(settled, "the new assignment to retire")
        assert check_execution(fourth[:6], next_run, profiles[1], later.trigger, settled=True) != occurrence
        assert fresh.submit(replay=True) == invocation
        assert http(18093, True, fresh.trigger, route=route) == receipt
        assert settled() == fourth and history() == saved["history"]


if __name__ == "__main__":
    recover(Path(os.environ["TMPDIR"]), *sys.argv[1:])
