"""Crash only the remote reconciler during a managed build on the original writer."""

import json
from pathlib import Path
from urllib.request import Request, urlopen

import PostgresSharedCapacity as capacity
from PostgresNativeWorkerGateway import (
    JOBSET, LAUNCH_SCHEMA, PROJECT, check_execution, check_held, http,
    log_entries, release_builder, settled_execution, until,
)
from Replacement import added_execution, snapshot
from RoutedBrowser import Form


def completed(form, invocation, source, profile):
    # A passive gateway may still be accounting for the sealed reports after
    # both grants settle. Retry only that observation on the original ingress.
    def accounted():
        try:
            with urlopen(Request(form.url, headers={"Accept": "application/json"}), timeout=10) as response:
                assert response.url == form.url
                run = json.load(response)["latest"]
        except OSError as error:
            raise AssertionError(f"lost ingress for {form.url}") from error
        assert run["id"] == invocation and run["source"] == str(source), run
        assert run["evaluation"]["status"] == "succeeded", run
        build, = run["builds"]
        assert build["selection"] == {"name": ["job"], "output": "out"}, build
        assert build["status"] == "succeeded" and build["worker"] == "managed", build
        assert build["derivationPath"] == profile["derivationPath"], build
        assert build["outputPath"] == profile["outputPath"], build
        if run["status"] == "succeeded":
            return True
        assert run["status"] == "pending" and run["message"] == "Checking the retained evaluator reports", run
        return False

    until(accounted, f"report accounting for run {invocation} at {form.url}")
    form.completed(invocation, profile)


def exercise(routed, controller, locate_build, ports, processes, browser, form, profiles, held, pid, marker):
    work, query = routed.work, routed.query
    invocation = held[0]["invocation"]
    occurrence = check_held(held, invocation, profiles[0], form.trigger)
    outputs = [Path(profile["outputPath"]) for profile in profiles]
    assert len(set(outputs)) == 3
    history = routed.route_history()
    route, operation = history
    assert operation is None and route["pending_operation"] is None
    assert json.loads(bytes.fromhex(route["current_route"][2:])) == routed.request["expected"]

    def live():
        assert all(process.poll() is None for process in processes)
        assert routed.route_history() == history
        routed.old_admission().check_returncode()

    def launches(evaluations, builds):
        assert log_entries(work / "evaluation-launches.log") == ["launched"] * evaluations
        assert len(log_entries(work / "build-invocations.log")) == builds

    def birth():
        return Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[19]

    started = birth()

    def still_building(evaluations):
        live()
        launches(evaluations, 1)
        assert not any(output.exists() for output in outputs)
        assert locate_build(occurrence) == (pid, marker) and birth() == started

    def replay(name, submission, number):
        assert submission.submit(replay=True) == number
        replies = [http(port, True, submission.trigger, route=f"/api/v1/jobsets/{PROJECT}/{name}")
                   for port in ports]
        receipt, peer = replies
        assert receipt == peer and receipt["durable"] and receipt["replayed"]
        assert int(receipt["runId"]) == number
        return receipt

    initial = snapshot(query)
    assert all(len(table) == 1 for table in initial)
    assert [table[0] for table in initial[:6]] == held
    assert not initial[-1][0]["held"]
    still_building(1)
    routed.host_cut("crash-controller")
    assert snapshot(query) == initial
    original = replay(JOBSET, form, invocation)
    assert snapshot(query) == initial

    # The same ingress still takes new work. Neither listener reconciles it.
    capacity.observe_reuse(query, LAUNCH_SCHEMA)
    other = Form(browser, PROJECT, "other", until)
    next_run = other.submit(replay=False)
    assert next_run != invocation and other.trigger != form.trigger
    second = replay("other", other, next_run)
    for port in ports:
        latest = http(port, route=f"/api/v1/jobsets/{PROJECT}/other")["jobset"]["latest"]
        assert latest["id"] == next_run and latest["status"] not in ("failed", "succeeded")
    waiting = snapshot(query)
    assert len(waiting[0]) == 2 and held[0] in waiting[0]
    assert waiting[1:] == initial[1:]
    still_building(1)

    replacement = controller("controller-after-loss")
    request = capacity.wait_for_refusal(work, query, LAUNCH_SCHEMA, next_run, until)
    refused = snapshot(query)
    assert refused[0] == waiting[0] and refused[3:6] == initial[3:6]
    assert all(row in table for row, table in zip(held, refused[:6], strict=True))
    still_building(2)
    until(lambda: release_builder(marker), "the original builder to accept release")

    claim = f"""SELECT convert_from(occurrence, 'UTF8') FROM {LAUNCH_SCHEMA}.launches
                WHERE request_id = {request} AND state = 'claimed' AND quiet_evidence IS NULL"""
    successor = until(lambda: query(claim), "the waiting request to claim a launch")
    new_pid, new_marker = until(lambda: locate_build(successor), "the second builder")
    assert new_pid != pid and not outputs[1].exists()
    capacity.check_reuse(query, LAUNCH_SCHEMA, invocation, request)
    prior, competing = capacity.paired_executions(query, LAUNCH_SCHEMA, held)
    assert prior == settled_execution(held)
    assert check_held(competing, next_run, profiles[1], other.trigger) == successor
    until(lambda: release_builder(new_marker), "the second builder to accept release")
    until(lambda: capacity.paired_executions(query, LAUNCH_SCHEMA, held) == (prior, settled_execution(competing)),
          "both claimed launches to retire with whole-action joins")

    def check_results():
        assert replay(JOBSET, form, invocation) == original
        assert replay("other", other, next_run) == second
        completed(form, invocation, work / "jobs.nix", profiles[0])
        completed(other, next_run, work / "other.nix", profiles[1])
        for path in outputs[:2]:
            assert path.read_text() == "managed build after gateway loss\n"

    check_results()
    launches(2, 2)
    saved = {"rows": snapshot(query)}
    assert all(len(table) == 2 for table in saved["rows"])
    assert all(not row["held"] for row in saved["rows"][-1])
    assert not outputs[2].exists()

    # This third derivation was authorized up front, but has never been built.
    fresh = Form(browser, PROJECT, "fresh", until)
    third = fresh.submit(replay=False)
    assert third not in (invocation, next_run)
    fresh_receipt = replay("fresh", fresh, third)
    until(lambda: query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.slot_grants WHERE NOT held") == "3",
          "the post-recovery launch to retire")
    delta = added_execution(query, saved, third)
    check_execution(delta[:6], third, profiles[2], fresh.trigger, settled=True)
    completed(fresh, third, work / "fresh.nix", profiles[2])
    assert outputs[2].read_text() == "built after replacement\n"
    assert replay("fresh", fresh, third) == fresh_receipt
    check_results()
    assert added_execution(query, saved, third) == delta
    launches(3, 3)
    assert replacement.poll() is None
    live()
    (work / "controller-loss-settled").touch()
