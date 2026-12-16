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


def recover(work, origin, psql, service_file):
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

    fresh = Form(origin, PROJECT, "fresh", until)
    invocation = fresh.submit(replay=False)
    assert invocation not in [row["invocation"] for row in saved["rows"][0]]
    route = f"/api/v1/jobsets/{PROJECT}/fresh"

    def finished():
        latest = http(18093, route=route)["jobset"]["latest"]
        assert latest["id"] == invocation and latest["status"] != "failed", latest
        return latest["status"] == "succeeded"

    until(finished, "the replacement to finish a distinct build")
    fresh.completed(invocation, profiles[2])
    assert fresh.submit(replay=True) == invocation
    rows = snapshot(query)
    delta = []
    for table, previous in zip(rows, saved["rows"], strict=True):
        assert len(table) == 3
        for row in previous:
            table.remove(row)
        delta.append(table[0])
    assert all(row["request_id"] == invocation for row in delta[6:]) and not delta[-1]["held"]
    assert delta[6]["state"] == "succeeded"
    assert delta[6]["winning_operation"] == delta[7]["operation"] == delta[8]["operation"]
    check_execution(delta[:6], invocation, profiles[2], fresh.trigger, settled=True)
    assert delta[5]["boundary"] == saved["rows"][5][0]["boundary"]
    assert history() == saved["history"]


if __name__ == "__main__":
    recover(Path(os.environ["TMPDIR"]), *sys.argv[1:])
