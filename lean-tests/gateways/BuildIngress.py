"""Exercise ad hoc registration and recovery against the headless named queue."""

from contextlib import ExitStack, chdir, contextmanager
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path
from shutil import copyfile
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import grpc
import build_ingress_pb2 as wire
from build_ingress_pb2_grpc import BuildIngressStub


def exercise(headless, tools, executable, stack):
    job = headless.prepare(tools, stack)
    scope = dict(authority="ci", **job.pins)
    identity = wire.Identity(**scope, token="run-1/out")
    digest = sha256(job.drv.read_bytes()).digest()
    build = wire.BuildSpec(source="greeting", input_manifest_sha256=digest, store_dir=str(job.root),
                           derivation_path=str(job.drv), output_name="out", expected_path=str(job.output),
                           policy="default")
    placement = dict(id="one", worker="builder", operation="42", claimant="19", profile="build",
                     targetStore=job.store, demand=[dict(name="jobs", units=1)])
    targets = [
        dict(build=dict(source=build.source, inputManifestSha256=digest.hex(), storeDir=build.store_dir,
                        derivationPath=build.derivation_path, outputName="out", expectedPath=build.expected_path,
                        policy=policy), originStore=job.store, placements=[placement])
        for policy in ("default", "alternative")
    ]

    def configuration(allowed, sqlite):
        queue = json.loads(job.queue.read_text()) | dict(sqlite=sqlite)
        return headless.config("ingress", **scope, queue=queue, targets=allowed)

    @contextmanager
    def start(allowed, sqlite=tools.sqlite):
        config = configuration(allowed, sqlite)
        port = headless.free_port()
        with headless.serve(port, executable, config), grpc.insecure_channel(f"{headless.HOST}:{port}") as channel:
            yield BuildIngressStub(channel)

    registry_path = json.loads(job.queue.read_text())["registrations"]

    def registrations(registry=registry_path):
        # Compare the committed allocator and every immutable row, including frozen evidence.
        return headless.command(tools.sqlite, "-readonly", "-quote", registry,
                                "BEGIN; SELECT * FROM hydra_realization_range; "
                                "SELECT * FROM hydra_realization_intents ORDER BY request_id; COMMIT;")

    def check_scope(call, message):
        for field, value in scope.items():
            changed = ("a" if value[0] != "a" else "b") + value[1:]
            other = wire.Identity(**(scope | {field: changed}), token=identity.token)
            try:
                call(message(other), timeout=10)
            except grpc.RpcError as error:
                assert error.code() == grpc.StatusCode.FAILED_PRECONDITION, error
            else:
                raise AssertionError(f"accepted a different {field}")

    request = wire.SubmitRequest(identity=identity, build=build)
    query = wire.ObserveRequest(identity=identity)
    # Redirect just the registration writer. Keep all read-only checks on
    # the original queue, including the indexed miss before allocation.
    substitute = Path.cwd() / "substitute.sqlite"
    wrapper = Path.cwd() / "switch-sqlite"
    wrapper.write_text(f"""#!{sys.executable}
import os
import sys

args = sys.argv[1:]
db = args.index("--") + 1
if "-readonly" not in args and args[db] == {registry_path!r} and os.path.exists({str(substitute)!r}):
    args[db] = {str(substitute)!r}
    open(args[db] + ".used", "x").close()
os.execv({tools.sqlite!r}, [{tools.sqlite!r}, *args])
""")
    wrapper.chmod(0o700)
    changed_source = "UPDATE hydra_queue_registration_identity SET evaluation = randomblob(32)"
    redirected = Path(str(substitute) + ".used")
    for change in (
        changed_source,
        "UPDATE hydra_realization_range SET last_request = last_request - 1",
        "PRAGMA journal_mode = WAL",
    ):
        copyfile(registry_path, substitute)
        headless.command(tools.sqlite, substitute, "DELETE FROM hydra_queue_ledger_pin; " + change)
        setup = configuration(targets, str(wrapper))
        result = subprocess.run([executable, setup, f"{headless.HOST}:{headless.free_port()}"],
                                capture_output=True, text=True, timeout=15)
        assert result.returncode != 0, result
        redirected.unlink()
        assert headless.command(tools.sqlite, substitute, "SELECT count(*) FROM hydra_queue_ledger_pin") == "0"
        if "WAL" in change:
            assert headless.command(tools.sqlite, substitute, "PRAGMA journal_mode") == "wal"
        substitute.unlink()

    with start(targets, str(wrapper)) as client:
        before = registrations()
        for change in (
            changed_source,
            "UPDATE hydra_queue_registration_identity SET realization = randomblob(32)",
            "UPDATE hydra_queue_ledger_pin SET identity = randomblob(32)",
            "DELETE FROM hydra_queue_ledger_pin",
        ):
            copyfile(registry_path, substitute)
            headless.command(tools.sqlite, substitute, change)
            try:
                client.Submit(request, timeout=10)
            except grpc.RpcError as error:
                assert error.code() == grpc.StatusCode.UNAVAILABLE, error
            else:
                raise AssertionError(f"registered after source change {change}")
            redirected.unlink()
            assert registrations(substitute) == registrations() == before
            substitute.unlink()

        check_scope(client.Submit, lambda other: wire.SubmitRequest(identity=other, build=build))
        destination = wire.SubmitRequest(identity=identity, build=build)
        destination.build.destination = "release-cache"
        unapproved = wire.SubmitRequest(identity=identity, build=build)
        unapproved.build.input_manifest_sha256 = sha256(b"other manifest").digest()
        before = registrations()
        for unsupported in (destination, unapproved):
            reply = client.Submit(unsupported, timeout=10)
            assert reply == wire.SubmitReply(request=unsupported, rejected=wire.Marker()), reply
            assert registrations() == before
        assert client.Observe(query, timeout=10) == wire.ObserveReply(query=query, absent=wire.Marker())
        # Keep the reply only for the test oracle. Recovery has just the original identity.
        first = client.Submit(request, timeout=10)
        saved = registrations()
        assert saved != before

    # A replacement policy cannot rewrite the placement of a replayed request.
    revised = [target | dict(placements=[placement | dict(operation="43")]) for target in targets]
    sibling = wire.Identity(**scope, token="run-2/out")
    second = wire.SubmitRequest(identity=sibling, build=build)
    sibling_query = wire.ObserveRequest(identity=sibling)
    with start(revised) as client:
        check_scope(client.Observe, lambda other: wire.ObserveRequest(identity=other))
        assert client.Observe(sibling_query, timeout=10) == wire.ObserveReply(query=sibling_query, absent=wire.Marker())
        recovered = client.Observe(query, timeout=10)
        key = recovered.registered.key
        assert key.request >= 2**63 and key.generation == 0, recovered
        registration = wire.Registration(key=key, build=build, decision=wire.Registration.UNKNOWN)
        assert recovered == wire.ObserveReply(query=query, registered=registration), recovered
        replay = wire.SubmitReply(request=request, registered=key)
        assert first == replay, first
        assert client.Submit(request, timeout=10) == replay
        changed = wire.SubmitRequest(identity=identity, build=build)
        changed.build.policy = "alternative"
        assert client.Submit(changed, timeout=10) == wire.SubmitReply(request=changed, conflict=wire.Marker())
        for other in (wire.Key(request=key.request, generation=1), wire.Key(request=key.request ^ 1)):
            wrong = wire.ObserveRequest(identity=identity, expected_key=other)
            assert client.Observe(wrong, timeout=10) == wire.ObserveReply(query=wrong, key_mismatch=wire.Marker())

        receipt = headless.admit(job, str(key.request))
        assert receipt["operation"] == placement["operation"], receipt
        query.expected_key.CopyFrom(key)
        registration.decision = wire.Registration.UNDECIDED
        registration.grant.CopyFrom(wire.Grant(operation=int(receipt["operation"]), assignment=receipt["assignment"],
                                               charge_held=True))
        held = client.Observe(query, timeout=10)
        assert held == wire.ObserveReply(query=query, registered=registration), held

    # Corrupt just the winner's claimant in the returned page. The indexed
    # receipt for the unmodified request still matches the same assignment.
    altered = Path.cwd() / "alter-winner"
    altered.write_text(f"""#!{sys.executable}
import subprocess
import sys

result = subprocess.run([{tools.sqlite!r}, *sys.argv[1:]], stdout=subprocess.PIPE)
old = b"42:19:{receipt['assignment']}:1"
changed = b"42:20:{receipt['assignment']}:1"
sys.stdout.buffer.write(result.stdout.replace(old, changed))
sys.exit(result.returncode)
""")
    altered.chmod(0o700)
    with start(revised, str(altered)) as client:
        try:
            client.Observe(query, timeout=10)
        except grpc.RpcError as error:
            assert error.code() == grpc.StatusCode.UNAVAILABLE, error
        else:
            raise AssertionError("accepted a mismatched winner claimant")
    with start(revised) as client:
        assert client.Observe(query, timeout=10) == held
        assert client.Submit(request, timeout=10) == replay
        assert registrations() == saved

    # Finish without the ingress. Removing targets cannot erase an earlier registration.
    headless.execute(tools, job)
    with start([]) as client:
        registration.decision = wire.Registration.SUCCEEDED
        registration.grant.charge_held = False
        terminal = client.Observe(query, timeout=10)
        assert terminal == wire.ObserveReply(query=query, registered=registration), terminal
        assert client.Submit(request, timeout=10) == replay
        # The same previously rejected requests now conflict even with no approvals.
        for unsupported in (destination, unapproved):
            reply = client.Submit(unsupported, timeout=10)
            assert reply == wire.SubmitReply(request=unsupported, conflict=wire.Marker()), reply
            assert registrations() == saved
        # The fresh token has no prior binding and can retry after a policy change.
        assert client.Submit(second, timeout=10) == wire.SubmitReply(request=second, rejected=wire.Marker())
        assert client.Observe(sibling_query, timeout=10) == wire.ObserveReply(query=sibling_query, absent=wire.Marker())
        assert registrations() == saved
        assert job.held() == 0

    # Exercise the direct issuer's SQLite registration read only. This foreground
    # worker has no managed transcript. Stop at an intentionally wrong assignment
    # before the command can open an execution boundary or a retention registry.
    queue = json.loads(job.queue.read_text())
    ledger = dict(backend="named-sqlite", durableLaunches=True, database=queue["ledger"],
                  pool=queue["pool"], resourceLimits=queue["resourceLimits"],
                  claimant="19", executable=tools.sqlite)
    boundary = Path.cwd() / "unused-boundary"
    registry = Path.cwd() / "unused-retention"
    order = Path.cwd() / "order.json"
    worker = headless.config("issuer", ledger=ledger, nix=tools.nix, nixStore=tools.nixStore,
                             managedNix=dict(directory=str(boundary)))
    issue = dict(**scope, token=identity.token, request=str(key.request), generation=str(key.generation),
                 operation=receipt["operation"], assignment=str(int(receipt["assignment"]) + 1),
                 build=targets[0]["build"], source="unused", receiver="release", directory="/dest")
    original = headless.config("unused-receipt")
    for allowed, inputs, reason in (
        ([], issue, "direct build is no longer approved"),
        (targets, issue | dict(build=targets[1]["build"]), "direct registration or approved target changed"),
        (revised, issue, "direct registration or approved target changed"),
        (targets, issue, "direct delivery grant differs from observed submission"),
    ):
        config = headless.config("issuer-ingress", **scope, queue=queue, targets=allowed)
        command = [tools.worker, "--issue-direct", worker, registry, config,
                   headless.config("issue", **inputs), original, order]
        result = subprocess.run(command, capture_output=True, text=True, timeout=30)
        assert result.returncode != 0 and reason in result.stderr, result
        assert not any(path.exists() for path in (order, order.with_suffix(".json.direct"), boundary, registry))
        assert registrations() == saved

    # Let SQLite finish an empty indexed lookup, then hold its output until
    # another listener commits the same build with different placement bytes.
    # Both listeners are authorized. Only the first commit chooses the offers.
    delay = Path.cwd() / "delay-lookup"
    missed = Path.cwd() / "missed"
    resume = Path.cwd() / "resume"
    reread = Path.cwd() / "reread"
    delay.write_text(f"""#!{sys.executable}
from pathlib import Path
import subprocess
import sys
import time

args = sys.argv[1:]
sql = sys.stdin.buffer.read() if "-readonly" in args else None
result = subprocess.run([{tools.sqlite!r}, *args], input=sql, stdout=subprocess.PIPE)
if result.returncode == 0 and sql and b"WHERE invocation = '0' AND attempt_number = '0'" in sql:
    if result.stdout.strip():
        Path({str(reread)!r}).touch()
    else:
        Path({str(missed)!r}).touch()
        deadline = time.monotonic() + 20
        while not Path({str(resume)!r}).exists():
            if time.monotonic() > deadline:
                raise TimeoutError("competing registration")
            time.sleep(0.02)
sys.stdout.buffer.write(result.stdout)
sys.exit(result.returncode)
""")
    delay.chmod(0o700)
    with start(revised, str(delay)) as slow, start(targets) as client:
        pending = slow.Submit.future(second, timeout=35)
        try:
            deadline = time.monotonic() + 10
            while not missed.exists():
                if time.monotonic() > deadline or pending.done():
                    raise AssertionError("expected an indexed miss before registration")
                time.sleep(0.02)
            assert registrations() == saved
            created = client.Submit(second, timeout=10)
            assert created.HasField("registered") and created.registered != key, created
            committed = registrations()
            assert committed != saved
        finally:
            resume.touch()
        assert pending.result() == created == wire.SubmitReply(request=second, registered=created.registered)
        assert reread.exists() and registrations() == committed

    # A distinct approved build has the same derivation and output but a
    # different policy. Neither fresh registration inherits the old grant.
    third = wire.SubmitRequest(identity=wire.Identity(**scope, token="run-3/out"), build=changed.build)
    assert third.build.expected_path == build.expected_path and third.build.policy != build.policy
    with start(targets) as client:
        alternative = client.Submit(third, timeout=10)
        assert alternative.HasField("registered") and alternative.registered not in (key, created.registered)
    with start([]) as client:
        check_scope(client.Observe, lambda other: wire.ObserveRequest(identity=other, expected_key=key))
        for who, crossed in ((identity, created.registered), (sibling, key)):
            wrong = wire.ObserveRequest(identity=who, expected_key=crossed)
            assert client.Observe(wrong, timeout=10) == wire.ObserveReply(query=wrong, key_mismatch=wire.Marker())
        pending = wire.ObserveRequest(identity=sibling, expected_key=created.registered)
        unassigned = wire.Registration(key=created.registered, build=build, decision=wire.Registration.UNKNOWN)
        assert client.Observe(pending, timeout=10) == wire.ObserveReply(query=pending, registered=unassigned)
        different = wire.ObserveRequest(identity=third.identity, expected_key=alternative.registered)
        distinct = wire.Registration(key=alternative.registered, build=third.build, decision=wire.Registration.UNKNOWN)
        assert client.Observe(different, timeout=10) == wire.ObserveReply(query=different, registered=distinct)
        assert client.Observe(query, timeout=10) == terminal
        print(f"Recovered request {key.request} and verified assignment {receipt['assignment']} after restart.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    _, example, tools_path, ingress = sys.argv
    helpers = SimpleNamespace(**run_path(example))
    binaries = SimpleNamespace(**json.loads(Path(tools_path).read_text()))
    with TemporaryDirectory() as directory, chdir(directory), ExitStack() as services:
        exercise(helpers, binaries, ingress, services)
