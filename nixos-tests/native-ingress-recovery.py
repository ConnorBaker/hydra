import sys
import time
from pathlib import Path

import grpc

import registry_pb2 as wire
from registry_pb2_grpc import JobsetRunRegistryStub


AUTHORITY = b"shared-trigger-history"
SCOPE = b"\x00\xfffirst-scope"
OTHER_SCOPE = b"\x00\xffsecond-scope"
TRIGGER = b"\xff\x00\x81trigger"
SUBMISSION = b"\x80\x00submission"
BINDING = b"\x00\x01binding\xff"
OTHER_BINDING = b"different resolved input"


def register():
    return wire.Request(
        authority=AUTHORITY, scope=SCOPE, trigger=TRIGGER, submission=SUBMISSION, candidate=BINDING
    )


def lookup(client, scope=SCOPE):
    reply = client.Lookup(wire.Request(authority=AUTHORITY, scope=scope, trigger=TRIGGER), timeout=5)
    assert (reply.authority, reply.scope, reply.result) == (AUTHORITY, scope, wire.OBSERVED)
    return reply.entries


def committed_entry(client):
    (entry,) = lookup(client)
    assert entry.trigger == TRIGGER and entry.submission == SUBMISSION and entry.binding == BINDING
    assert entry.invocation > 0 and entry.attempt == 0
    return entry


def replay(client, request, original):
    reply = client.Register(request, timeout=5)
    assert (reply.authority, reply.scope, reply.result) == (AUTHORITY, SCOPE, wire.REPLAYED)
    assert list(reply.entries) == [original]


def exercise(client, state):
    assert not lookup(client)
    request = register()
    try:
        client.Register(request, timeout=45)
    except grpc.RpcError as error:
        assert error.code() in {grpc.StatusCode.INTERNAL, grpc.StatusCode.UNAVAILABLE}, error
        (state / "lost-reply").write_text(error.code().name)
    else:
        raise AssertionError("the first registration supplied a reply across the injected cut")

    deadline = time.monotonic() + 30
    while not (state / "resume").exists():
        assert time.monotonic() < deadline, "timed out waiting for the listener switch"
        time.sleep(0.05)

    original = wire.Entry.FromString((state / "original").read_bytes())
    replay(client, request, original)
    request.candidate = OTHER_BINDING
    replay(client, request, original)

    request.submission = b"changed submission"
    conflict = client.Register(request, timeout=5)
    assert (conflict.authority, conflict.scope, conflict.result) == (AUTHORITY, SCOPE, wire.CONFLICT)
    assert not conflict.entries

    assert not lookup(client, OTHER_SCOPE)
    request = register()
    request.scope = OTHER_SCOPE
    request.candidate = OTHER_BINDING
    independent = client.Register(request, timeout=5)
    assert (independent.authority, independent.scope, independent.result) == (
        AUTHORITY, OTHER_SCOPE, wire.ACCEPTED
    )
    (other,) = independent.entries
    assert other.invocation != original.invocation and other.binding == OTHER_BINDING
    assert list(lookup(client)) == [original]
    assert list(lookup(client, OTHER_SCOPE)) == [other]

    try:
        client.Lookup(wire.Request(authority=b"foreign", scope=SCOPE, trigger=TRIGGER), timeout=5)
    except grpc.RpcError as error:
        assert error.code() == grpc.StatusCode.FAILED_PRECONDITION, error
    else:
        raise AssertionError("ingress accepted a foreign trigger registry authority")
    (state / "passed").touch()


mode, endpoint, path = sys.argv[1:]
with grpc.insecure_channel(endpoint, options=(("grpc.enable_retries", 0),)) as channel:
    grpc.channel_ready_future(channel).result(timeout=5)
    client = JobsetRunRegistryStub(channel)
    if mode == "ready":
        assert not lookup(client)
    elif mode == "observe":
        Path(path).write_bytes(committed_entry(client).SerializeToString())
    elif mode == "unavailable":
        try:
            client.Register(register(), timeout=5)
        except grpc.RpcError as error:
            assert error.code() == grpc.StatusCode.UNAVAILABLE, error
        else:
            raise AssertionError("the proxy accepted a trigger without a healthy registry listener")
    else:
        assert mode == "exercise"
        exercise(client, Path(path))
