"""Submit the saved build, then check the entire scoped reply at each cut."""
import json
from pathlib import Path
import sys

import grpc
import build_ingress_pb2 as wire
from build_ingress_pb2_grpc import BuildIngressStub


if not __debug__:
    raise SystemExit("Run with assertions enabled")
_, endpoint, saved, phase, *expected = sys.argv
submission = json.loads(Path(saved).read_text())
identity = wire.Identity(**submission["identity"])
b = submission["build"]
build = wire.BuildSpec(source=b["source"], input_manifest_sha256=bytes.fromhex(b["inputManifestSha256"]),
                       store_dir=b["storeDir"], derivation_path=b["derivationPath"], output_name=b["outputName"],
                       expected_path=b["expectedPath"], policy=b["policy"])
request = wire.SubmitRequest(identity=identity, build=build)
with grpc.insecure_channel(endpoint) as channel:
    client = BuildIngressStub(channel)
    reply = client.Submit(request, timeout=15)
    assert reply.HasField("registered") and reply.request == request, reply
    key = reply.registered
    assert key.request >= 2**63 and key.generation == 0
    query = wire.ObserveRequest(identity=identity, expected_key=key)
    current = wire.Registration(key=key, build=build, decision=wire.Registration.UNKNOWN)
    if phase != "registered":
        assert phase in ("held", "released") and expected == [str(key.request)]
        current.decision = wire.Registration.UNDECIDED if phase == "held" else wire.Registration.SUCCEEDED
        current.grant.CopyFrom(wire.Grant(operation=29, assignment="0", charge_held=phase == "held"))
    answer = client.Observe(query, timeout=15)
    assert answer == wire.ObserveReply(query=query, registered=current), answer
    print(key.request)
