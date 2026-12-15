import sys
from pathlib import Path

import grpc

import registry_pb2 as wire
from registry_pb2_grpc import JobsetRunRegistryStub

endpoint, mode, name = sys.argv[1:]
receipt = Path("/run") / f"receipt-{name}"
request = wire.Request(
    authority=b"shared-trigger-history",
    scope=b"jobset",
    trigger=name.encode(),
    submission=b"submission",
    candidate=b"original",
)
key = wire.Request(authority=request.authority, scope=request.scope, trigger=request.trigger)

with grpc.insecure_channel(endpoint, options=(("grpc.enable_retries", 0),)) as channel:
    client = JobsetRunRegistryStub(channel)

    def lookup():
        reply = client.Lookup(key, timeout=5)
        assert (reply.authority, reply.scope, reply.result) == (key.authority, key.scope, wire.OBSERVED)
        return reply.entries

    def register(expected):
        reply = client.Register(request, timeout=5)
        assert (reply.authority, reply.scope, reply.result) == (key.authority, key.scope, expected)
        return reply.entries

    if mode == "ready":
        assert not lookup()
    elif mode == "unavailable":
        try:
            lookup()
        except grpc.RpcError as error:
            assert error.code() in (grpc.StatusCode.UNAVAILABLE, grpc.StatusCode.DEADLINE_EXCEEDED)
        else:
            raise AssertionError("unexpected decision before promotion")
    elif mode == "lose":
        try:
            client.Register(request, timeout=15)
        except grpc.RpcError as error:
            assert error.code() in (grpc.StatusCode.DEADLINE_EXCEEDED, grpc.StatusCode.UNAVAILABLE)
            Path("/run/lost-reply").touch()
        else:
            raise AssertionError("unexpected reply")
    elif mode in ("save", "fresh"):
        (entry,) = register(wire.ACCEPTED) if mode == "fresh" else lookup()
        assert entry.trigger == key.trigger and entry.submission == request.submission
        assert entry.binding == request.candidate and entry.invocation > 0 and entry.attempt == 0
        assert list(lookup()) == [entry]
        if mode == "fresh":
            for saved in Path("/run").glob("receipt-*"):
                assert entry.invocation != wire.Entry.FromString(saved.read_bytes()).invocation
        receipt.write_bytes(entry.SerializeToString())
    else:
        assert mode == "replay"
        original = wire.Entry.FromString(receipt.read_bytes())
        assert list(lookup()) == [original]
        assert list(register(wire.REPLAYED)) == [original]
        request.candidate = b"replacement"
        assert list(register(wire.REPLAYED)) == [original]
        request.submission = b"different"
        assert not register(wire.CONFLICT)
        assert list(lookup()) == [original]
