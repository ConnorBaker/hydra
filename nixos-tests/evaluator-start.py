import argparse
import json
import time

import grpc

import jobset_control_pb2 as start_wire
import report_pages_pb2 as page_wire
from jobset_control_pb2_grpc import JobsetEvaluationStub
from report_pages_pb2_grpc import ReportPagesStub


TIMEOUT = 5
INVOCATION = "9007199254740993"
ATTEMPT = "7"
GATED = "gated"
ATTRIBUTED_ATTEMPT = "10"
OPERATION = bytes(range(32))


def start(stub, attempt=ATTEMPT, profile=GATED, expected_binding=b"", operation=b""):
    request = start_wire.StartRequest(
        invocation=INVOCATION, attempt=attempt, profile=profile, expected_binding=expected_binding,
        operation=operation,
    )
    return stub.Start(request, timeout=TIMEOUT)


def match_admission(reply, code, attempt=ATTEMPT, profile=GATED, operation=b""):
    assert (reply.invocation, reply.attempt, reply.profile, reply.admission, reply.operation) == (
        INVOCATION, attempt, profile, code, operation,
    ), reply


def expect_refusal(stub, status, **request):
    try:
        start(stub, **request)
    except grpc.RpcError as refusal:
        assert refusal.code() == status and refusal.details(), refusal
    else:
        raise AssertionError(f"Start accepted forbidden request {request!r}")


def page(reader, attempt=ATTEMPT, begin="0", limit=1):
    request = page_wire.PageRequest(invocation=INVOCATION, attempt=attempt, start=begin, limit=limit)
    reply = reader.ReadPage(request, timeout=TIMEOUT)
    assert (reply.invocation, reply.attempt, reply.start) == (INVOCATION, attempt, begin), reply
    return reply


def await_page(reader, condition, **request):
    observed = None
    deadline = time.monotonic() + 20
    while time.monotonic() < deadline:
        observed = page(reader, **request)
        assert observed.disposition == page_wire.PAGE, observed
        if condition(observed):
            return observed
        time.sleep(0.1)
    raise AssertionError(f"expected page observation not reached: {observed}")


def check_source(observed, arguments, profile=GATED):
    binding = json.loads(observed.source)
    assert (binding["profile"], binding["source"], binding["executable"]) == (
        profile, arguments.source, arguments.executable,
    ), binding
    assert ("releaseGate" in binding["evaluationArgs"]) == (profile == GATED), binding


def check_first_report(observed):
    (entry,) = observed.reports.entries
    assert entry.ordinal == "0", entry
    check_job(json.loads(entry.payload))


def check_job(report):
    assert report["attrPath"] == ["ci", "job"], report
    assert report["drvPath"].startswith("/nix/store/") and report["drvPath"].endswith(".drv"), report
    assert set(report["outputs"]) == {"out", "debug"}, report


def check_active(stub, reader, arguments):
    assert page(reader).disposition == page_wire.UNKNOWN
    expect_refusal(stub, grpc.StatusCode.NOT_FOUND, profile="unknown")
    expect_refusal(stub, grpc.StatusCode.INVALID_ARGUMENT, attempt="07")
    match_admission(start(stub), start_wire.ADMITTED)
    early = await_page(reader, lambda observed: observed.reports.entries or observed.HasField("terminal"))
    assert not early.HasField("terminal"), early
    check_source(early, arguments)
    check_first_report(early)
    match_admission(start(stub), start_wire.EXISTING)
    match_admission(start(stub, expected_binding=early.source), start_wire.EXISTING)
    expect_refusal(stub, grpc.StatusCode.FAILED_PRECONDITION, profile="other")
    assert page(reader) == early
    next_page = page(reader, begin="1")
    assert next_page.disposition == page_wire.PAGE
    assert not next_page.reports.entries and not next_page.HasField("terminal"), next_page


def check_sealed(reader, arguments):
    sealed = await_page(reader, lambda observed: observed.HasField("terminal"), limit=2)
    check_source(sealed, arguments)
    assert [entry.ordinal for entry in sealed.reports.entries] == ["0", "1"], sealed
    check_first_report(page(reader))
    diagnostic = json.loads(sealed.reports.entries[1].payload)
    assert diagnostic["attrPath"] == ["ci", "rejected"] and diagnostic["fatal"] is False, diagnostic
    assert "evaluator start fixture released" in diagnostic["error"], diagnostic
    assert sealed.terminal.report_count == "2", sealed
    assert json.loads(sealed.terminal.outcome) == "completed", sealed
    return sealed.SerializeToString(deterministic=True).hex()


def check_attributed(stub, reader, expected_binding, replayed=False):
    request = dict(attempt=ATTRIBUTED_ATTEMPT, profile="other", expected_binding=expected_binding)
    if not replayed:
        assert page(reader, attempt=ATTRIBUTED_ATTEMPT).disposition == page_wire.UNKNOWN
        expect_refusal(stub, grpc.StatusCode.INVALID_ARGUMENT, **{**request, "expected_binding": b""},
                       operation=OPERATION)
        expect_refusal(stub, grpc.StatusCode.INVALID_ARGUMENT, **request, operation=OPERATION[1:])
        expect_refusal(stub, grpc.StatusCode.FAILED_PRECONDITION,
                       **{**request, "expected_binding": b"other binding"}, operation=OPERATION)
        assert page(reader, attempt=ATTRIBUTED_ATTEMPT).disposition == page_wire.UNKNOWN
        match_admission(start(stub, **request, operation=OPERATION), start_wire.ADMITTED,
                        ATTRIBUTED_ATTEMPT, "other", OPERATION)
    sealed = await_page(reader, lambda observed: observed.HasField("terminal"), attempt=ATTRIBUTED_ATTEMPT, limit=2)
    assert sealed.source == b"\0hydra.jobset-operation.v1" + OPERATION + expected_binding, sealed
    assert sealed.terminal.report_count == "2" and json.loads(sealed.terminal.outcome) == "completed", sealed
    match_admission(start(stub, **request, operation=OPERATION), start_wire.EXISTING,
                    ATTRIBUTED_ATTEMPT, "other", OPERATION)
    expect_refusal(stub, grpc.StatusCode.FAILED_PRECONDITION, **request, operation=OPERATION[::-1])
    expect_refusal(stub, grpc.StatusCode.FAILED_PRECONDITION, **request)
    assert page(reader, attempt=ATTRIBUTED_ATTEMPT, limit=2) == sealed


def check_reconfigured(stub, reader):
    previous = page(reader)
    assert previous.disposition == page_wire.PAGE and previous.HasField("terminal"), previous
    attempt = "9"
    assert page(reader, attempt=attempt).disposition == page_wire.UNKNOWN
    expect_refusal(stub, grpc.StatusCode.FAILED_PRECONDITION, attempt=attempt, expected_binding=previous.source)
    assert page(reader, attempt=attempt).disposition == page_wire.UNKNOWN
    check_attributed(stub, reader, page(reader, attempt="8").source, replayed=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("worker")
    parser.add_argument("phase", choices=["active", "terminal", "replay", "reconfigured"])
    parser.add_argument("source")
    parser.add_argument("executable")
    args = parser.parse_args()
    with grpc.insecure_channel(args.worker) as channel:
        grpc.channel_ready_future(channel).result(timeout=TIMEOUT)
        stub = JobsetEvaluationStub(channel)
        reader = ReportPagesStub(channel)
        if args.phase == "active":
            check_active(stub, reader, args)
            return
        if args.phase == "reconfigured":
            check_reconfigured(stub, reader)
            return
        if args.phase == "replay":
            match_admission(start(stub), start_wire.EXISTING)
            expect_refusal(stub, grpc.StatusCode.FAILED_PRECONDITION, profile="other")
            match_admission(start(stub, attempt="8", profile="other"), start_wire.ADMITTED, "8", "other")
            fresh = await_page(reader, lambda observed: observed.HasField("terminal"), attempt="8", limit=2)
            check_source(fresh, args, profile="other")
            assert fresh.terminal.report_count == "2", fresh
            reports = [json.loads(entry.payload) for entry in fresh.reports.entries]
            named = {tuple(report["attrPath"]): report for report in reports}
            assert set(named) == {("ci", "job"), ("ci", "rejected")}, fresh
            check_job(named["ci", "job"])
            check_attributed(stub, reader, fresh.source)
        print(check_sealed(reader, args))


if __name__ == "__main__":
    main()
