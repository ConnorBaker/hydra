import argparse

import grpc

import completion_pb2 as pb
from completion_pb2_grpc import CompletionStub, DurableCompletionStub

TIMEOUT = 40
GENERATION = {"request_id": 2**64 - 1, "generation": 2**63 + 9}
ORIGINAL_OPERATION = 101
ORIGINAL_CLAIMANT = 19
ORIGINAL_PAYLOAD = "ci.release^out"
REPLACEMENT_OPERATION = 102
REPLACEMENT_CLAIMANT = 29
REPLACEMENT_PAYLOAD = "ci.retry^out"
PREMATURE_OPERATION = 103


def open_connection(address):
    # Give each channel its own connections so the scenario exercises reconnects.
    return grpc.insecure_channel(address, options=(("grpc.use_local_subchannel_pool", 1),))


def assign(stub, request_id):
    return stub.Assign(pb.AssignmentRequest(request_id=request_id), timeout=TIMEOUT).assignment_id


def complete(stub, assignment_id, state):
    return stub.Complete(
        pb.CompletionReport(assignment_id=assignment_id, state=state), timeout=TIMEOUT
    ).state


def check_completion(stub, assignment_id, expected):
    reply = stub.GetCompletion(pb.CompletionRequest(assignment_id=assignment_id), timeout=TIMEOUT)
    assert reply.state == expected, (assignment_id, reply.state, expected)


def require_error(operation, code):
    try:
        operation()
    except grpc.RpcError as error:
        assert error.code() == code, (error.code(), code)
    else:
        raise AssertionError(f"expected a {code} gRPC error")


def check_reconnect(address):
    with open_connection(address) as channel:
        stub = CompletionStub(channel)
        require_error(
            lambda: complete(stub, 0, pb.COMPLETION_STATE_SUCCEEDED), grpc.StatusCode.NOT_FOUND
        )
        first = assign(stub, 11)
        assert 0 < first < 2**32, first
        check_completion(stub, first, pb.COMPLETION_STATE_PENDING)

    with open_connection(address) as channel:
        stub = CompletionStub(channel)
        assert assign(stub, 11) == first
        second = assign(stub, 12)
        assert second not in (0, first)
        require_error(
            lambda: complete(stub, first, pb.COMPLETION_STATE_PENDING),
            grpc.StatusCode.INVALID_ARGUMENT,
        )
        check_completion(stub, first, pb.COMPLETION_STATE_PENDING)
        assert complete(stub, first, pb.COMPLETION_STATE_SUCCEEDED) == pb.COMPLETION_STATE_SUCCEEDED
        assert complete(stub, second, pb.COMPLETION_STATE_FAILED) == pb.COMPLETION_STATE_FAILED

    with open_connection(address) as channel:
        stub = CompletionStub(channel)
        assert assign(stub, 11) == first
        assert complete(stub, first, pb.COMPLETION_STATE_SUCCEEDED) == pb.COMPLETION_STATE_SUCCEEDED
        require_error(
            lambda: complete(stub, first, pb.COMPLETION_STATE_FAILED),
            grpc.StatusCode.FAILED_PRECONDITION,
        )
        check_completion(stub, first, pb.COMPLETION_STATE_SUCCEEDED)
        check_completion(stub, second, pb.COMPLETION_STATE_FAILED)
        for unassigned in (0, 2**32 + first, 2**64 - 1):
            check_completion(stub, unassigned, pb.COMPLETION_STATE_UNKNOWN)

    print("assignment and completion results survived reconnects")


def first_grant(claimant=ORIGINAL_CLAIMANT):
    return pb.GrantRequest(
        **GENERATION, operation_id=ORIGINAL_OPERATION, claimant_id=claimant,
        payload=ORIGINAL_PAYLOAD,
    )


def lose_grant_reply(address):
    with open_connection(address) as channel:
        stub = DurableCompletionStub(channel)
        stub.Reserve(pb.GenerationRequest(**GENERATION), timeout=TIMEOUT)
        require_error(
            lambda: stub.Grant(first_grant(), timeout=TIMEOUT),
            grpc.StatusCode.UNAVAILABLE,
        )
    print("server disconnected before returning the grant reply")


def recover_durable_grant(address):
    generation = pb.GenerationRequest(**GENERATION)
    with open_connection(address) as channel:
        stub = DurableCompletionStub(channel)
        assert stub.Observe(generation, timeout=TIMEOUT).state == pb.COMPLETION_STATE_PENDING
        original_dispatch = stub.GetPendingDispatch(generation, timeout=TIMEOUT)
        assert original_dispatch == pb.DispatchReply(
            operation_id=ORIGINAL_OPERATION, claimant_id=ORIGINAL_CLAIMANT,
            assignment="0", payload=ORIGINAL_PAYLOAD,
        ), original_dispatch
        recovered = stub.Grant(first_grant(), timeout=TIMEOUT)
        assert recovered.HasField("assignment"), recovered
        assert original_dispatch.assignment == recovered.assignment, recovered
        require_error(
            lambda: stub.Grant(first_grant(REPLACEMENT_CLAIMANT), timeout=TIMEOUT),
            grpc.StatusCode.PERMISSION_DENIED,
        )
        changed = first_grant()
        changed.payload = REPLACEMENT_PAYLOAD
        require_error(
            lambda: stub.Grant(changed, timeout=TIMEOUT),
            grpc.StatusCode.FAILED_PRECONDITION,
        )
        premature = pb.GrantRequest(
            **GENERATION, operation_id=PREMATURE_OPERATION,
            claimant_id=REPLACEMENT_CLAIMANT, expected_assignment="1",
            payload=REPLACEMENT_PAYLOAD,
        )
        assert not stub.Grant(premature, timeout=TIMEOUT).HasField("assignment")
        assert stub.GetPendingDispatch(generation, timeout=TIMEOUT) == original_dispatch
        replacement = stub.Grant(
            pb.GrantRequest(
                **GENERATION, operation_id=REPLACEMENT_OPERATION,
                claimant_id=REPLACEMENT_CLAIMANT, expected_assignment=recovered.assignment,
                payload=REPLACEMENT_PAYLOAD,
            ),
            timeout=TIMEOUT,
        )
        assert replacement.HasField("assignment") and replacement.assignment == "1", replacement
        assert stub.Grant(first_grant(), timeout=TIMEOUT) == recovered
        assert not stub.Grant(premature, timeout=TIMEOUT).HasField("assignment")
        replacement_dispatch = stub.GetPendingDispatch(generation, timeout=TIMEOUT)
        assert replacement_dispatch == pb.DispatchReply(
            operation_id=REPLACEMENT_OPERATION, claimant_id=REPLACEMENT_CLAIMANT,
            assignment=replacement.assignment, payload=REPLACEMENT_PAYLOAD,
        ), replacement_dispatch
        for claimant, assignment in (
            (ORIGINAL_CLAIMANT, recovered.assignment),
            (REPLACEMENT_CLAIMANT, recovered.assignment),
            (ORIGINAL_CLAIMANT, replacement.assignment),
        ):
            stale_report = pb.ResolutionRequest(
                **GENERATION, claimant_id=claimant, assignment=assignment,
                state=pb.COMPLETION_STATE_FAILED,
            )
            require_error(
                lambda: stub.Resolve(stale_report, timeout=TIMEOUT),
                grpc.StatusCode.FAILED_PRECONDITION,
            )

        winning_report = pb.ResolutionRequest(
            **GENERATION, claimant_id=REPLACEMENT_CLAIMANT, assignment=replacement.assignment,
            state=pb.COMPLETION_STATE_SUCCEEDED,
        )
        assert stub.Observe(generation, timeout=TIMEOUT).state == pb.COMPLETION_STATE_PENDING
        assert not stub.Resolve(winning_report, timeout=TIMEOUT).replayed

    with open_connection(address) as channel:
        stub = DurableCompletionStub(channel)
        assert stub.Resolve(winning_report, timeout=TIMEOUT).replayed
        assert stub.Observe(generation, timeout=TIMEOUT).state == pb.COMPLETION_STATE_SUCCEEDED
        assert not stub.GetPendingDispatch(generation, timeout=TIMEOUT).HasField("assignment")
        assert stub.Grant(first_grant(), timeout=TIMEOUT) == recovered

    print("grant receipt and dispatch survived restart, and only the replacement committed")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("address")
    scenarios = {
        "reconnect": check_reconnect,
        "lose-grant-reply": lose_grant_reply,
        "recover-durable-grant": recover_durable_grant,
    }
    parser.add_argument("scenario", nargs="?", choices=scenarios, default="reconnect")
    args = parser.parse_args()
    scenarios[args.scenario](args.address)


if __name__ == "__main__":
    main()
