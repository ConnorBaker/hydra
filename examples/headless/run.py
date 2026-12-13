"""Submit one trusted, pre-evaluated greeting to a disposable headless queue."""
from contextlib import ExitStack, chdir, contextmanager
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from types import SimpleNamespace
from urllib.parse import quote, urlencode

HOST = "127.0.0.1"


def free_port():
    with socket.socket() as sock:
        sock.bind((HOST, 0))
        return sock.getsockname()[1]


@contextmanager
def serve(port, *args):
    # The readiness probe closes before exchanging gRPC messages.
    with open(f"service-{port}.log", "w+") as log, subprocess.Popen(
        [*args, f"{HOST}:{port}"], stderr=log,
    ) as process:
        try:
            for _ in range(200):
                if process.poll() is not None:
                    raise RuntimeError(f"{args[0]} exited during startup")
                try:
                    with socket.create_connection((HOST, port), timeout=0.5):
                        break
                except OSError:
                    time.sleep(0.05)
            else:
                raise TimeoutError(args[0])
            yield
        except Exception:
            log.seek(0)
            print(log.read(), file=sys.stderr)
            raise
        finally:
            process.terminate()
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()


def command(*args):
    return subprocess.check_output(args, text=True, timeout=60).strip()


def config(name, **values):
    path = Path.cwd() / f"{name}.json"
    path.write_text(json.dumps(values))
    return path


def prepare(tools, stack):
    work = Path.cwd()
    # DerivationEvidence reserves both delimiters in a named Nix installable.
    if "#" in str(work) or "^" in str(work):
        raise SystemExit("Choose a TMPDIR without # or ^ in the derivation path")
    os.environ.clear()
    os.environ.update(HOME=str(work), TMPDIR=str(work), NIX_CONF_DIR=str(work / "conf"),
                      NIX_USER_CONF_FILES="", NIX_CONFIG="""experimental-features = nix-command
build-users-group =
max-jobs = 1
builders =
plugin-files =
substituters =
substitute = false
use-cgroups = false
sandbox = false
""")
    root = work / "store"
    store = "local?" + urlencode(dict(store=root, state=work / "state", log=work / "log"), quote_via=quote, safe="/")

    # The CI caller evaluates outside Hydra. Both sides see this same store.
    job = work / "greeting.nix"
    job.write_text(f"""
      derivation {{
        name = "greeting";
        system = "{tools.system}";
        builder = "{tools.bash}";
        args = [ "-ec" ''echo 'Hello from Hydra!' > "$out"'' ];
      }}
    """)
    link = work / "greeting.drv"
    command(tools.nixInstantiate, "--store", store, "--eval-store", store, "--add-root", link, job)
    drv = link.resolve(strict=True)
    output = Path(command(tools.nixStore, "--store", store, "--query", "--outputs", drv))
    print("Evaluated", Path(drv).name)

    registry = work / "registrations.sqlite"
    ledger = str(work / "ledger.sqlite")
    pool = dict(pool="ci", resourceLimits=[dict(name="jobs", maximum=1)])
    planner = free_port()
    stack.enter_context(serve(planner, tools.scheduler))
    worker = free_port()
    queue = config("queue", **pool, sqlite=tools.sqlite, ledger=ledger, registrations=str(registry),
                   reportAuthority="headless", evaluationScopes=[],
                   remotePlanner=dict(host=HOST, port=planner, timeoutMs=10000),
                   realizationWorkers=[dict(host=HOST, port=worker, claimant="19")])

    def reconcile():
        lines = command(tools.scheduler, "reconcile", queue, "--once").splitlines()
        return list(map(json.loads, lines))

    reconcile()  # Establish the named history before any worker can claim a grant.
    pins = json.loads(command(tools.scheduler, "named-pins", queue))
    authority = config("authority", **pins, ledger=dict(
        **pool, backend="named-sqlite", database=ledger, executable=tools.sqlite,
        claimant="19", durableLaunches=True))
    auth = free_port()
    while auth == worker:
        auth = free_port()
    stack.enter_context(serve(auth, tools.worker, "--serve-named-authority", authority))

    # Only this fixed foreground build runs in the private store.
    settings = config("worker", nix=tools.nix, nixStore=tools.nixStore,
                      namedAuthority=dict(**pins, host=HOST, port=auth, claimant="19", trustDirectSuccess=True),
                      launchScopes=[dict(key="build", originStore=store, targetStore=store,
                                         storeDir=str(root), systems=[tools.system])])
    stack.enter_context(serve(worker, tools.worker, settings))

    def held():
        plan, = reconcile()
        assert plan["readyRequests"] == 0 and plan["selections"] == []
        resource, = plan["resources"]
        assert resource["name"] == "jobs"
        return int(resource["held"])

    return SimpleNamespace(queue=queue, pins=pins, registry=registry, store=store, root=root, drv=drv,
                           output=output, reconcile=reconcile, held=held)


def admit(job, request):
    plan, receipt = job.reconcile()
    selection, = plan["selections"]
    assert plan["event"] == "planning" and plan["mode"] == "remote"
    assert selection["request"] == request and selection["machine"] == "builder" and selection["operation"] == "42"
    assert receipt["event"] == "admission" and receipt["status"] == "grantReceipt"
    assert receipt["request"] == request and receipt["operation"] == selection["operation"]
    assert selection["kind"] == "realization" and selection["generation"] == receipt["generation"] == "0"
    assert job.held() == 1 and not job.output.exists()
    print(f"Planner selected {selection['machine']}. Request {request} holds one slot.")

    return receipt


def execute(tools, job):
    for _ in range(100):
        command(tools.scheduler, "execute-realizations", job.queue, "--once")
        if job.held() == 0:
            break
        time.sleep(0.1)
    else:
        raise TimeoutError("Waiting for capacity release")
    command(tools.nixStore, "--store", job.store, "--verify-path", job.output)
    assert job.output.read_bytes() == b"Hello from Hydra!\n"
    print(job.output.read_text().strip())
    print("Verified the output and observed the released slot.")


def demo(tools, stack):
    job = prepare(tools, stack)

    def register():
        return command(tools.register, tools.sqlite, job.registry, job.drv, job.output, job.root, job.store)

    request = register()
    admit(job, request)
    execute(tools, job)
    assert register() == request and job.held() == 0
    print("Retry returned the same request with no new placement.")


if __name__ == "__main__":
    if len(sys.argv) != 1 or not __debug__:
        raise SystemExit("Run the headless example without arguments and with assertions enabled")
    tools = SimpleNamespace(**json.loads(Path(os.environ["HYDRA_HEADLESS_TOOLS"]).read_text()))
    with TemporaryDirectory() as directory, chdir(directory), ExitStack() as stack:
        demo(tools, stack)
