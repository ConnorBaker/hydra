import sys

import grpc

import registry_pb2 as wire
from registry_pb2_grpc import JobsetRunRegistryStub


mode, endpoint = sys.argv[1:]
request = wire.Request(authority=b"gateway-api-fixture", scope=b"project", trigger=b"change-1")
with grpc.insecure_channel(endpoint, options=(("grpc.enable_retries", 0),)) as channel:
    client = JobsetRunRegistryStub(channel)
    if mode in {"register", "retained"}:
        if mode == "register":
            assert list(client.Lookup(request, timeout=3).entries) == []
        registration = wire.Request(
            authority=request.authority,
            scope=request.scope,
            trigger=request.trigger,
            submission=b"same request",
            candidate=b"retained binding",
        )
        accepted = client.Register(registration, timeout=3)
        assert accepted.result == (wire.ACCEPTED if mode == "register" else wire.REPLAYED)
        (entry,) = accepted.entries
        assert entry.binding == b"retained binding" and entry.invocation > 0
        replayed = client.Register(registration, timeout=3)
        assert replayed.result == wire.REPLAYED and list(replayed.entries) == [entry]
        if mode == "register":
            assert list(client.Lookup(request, timeout=3).entries) == [entry]
    elif mode == "ready":
        assert client.Lookup(request, timeout=3).result == wire.OBSERVED
    else:
        method = {"filtered": client.Latest, "removed": client.Lookup}[mode]
        try:
            method(request, timeout=3)
        except grpc.RpcError as error:
            assert error.code() == grpc.StatusCode.UNIMPLEMENTED, error
        else:
            raise AssertionError(f"{mode} method unexpectedly reached the registry")
