# Keep the same rendered Form objects, including the exact request bytes,
# across the writer crash and eventual rejoin. The driver controls each cut.
import sys
import time
from pathlib import Path


def signal(name, value):
    tmp = Path("/run/response")
    tmp.write_text(json.dumps(value))
    tmp.rename("/run/" + name)


def wait(name):
    while not Path("/run/" + name).exists():
        time.sleep(0.1)


def render(name):
    return Form(sys.argv[1], "demo", name, lambda page, _: page())


original = render("original")
with socket.create_connection(original.endpoint, timeout=12) as channel:
    channel.sendall(original.request)
    signal("submitted", original.trigger)
    # The driver confirms the committed row and HAProxy's 303 before we
    # close without reading the redirect or learning the run number.
    wait("discard")
signal("discarded", True)
wait("retry")
signal("retried", original.submit(replay=True))
wait("submit-fresh")
fresh = render("fresh")
signal("accepted", [fresh.trigger, fresh.submit(replay=False)])
wait("rejoined")
signal("replayed", [form.submit(replay=True) for form in (original, fresh)])
