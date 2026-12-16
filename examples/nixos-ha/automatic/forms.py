# Keep the same rendered Form objects, including the exact request bytes,
# across the writer crash and eventual rejoin. The driver controls each cut.
import sys
import time
from pathlib import Path
from urllib.error import URLError


def signal(name, value):
    tmp = Path("/run/response")
    tmp.write_text(json.dumps(value))
    tmp.rename("/run/" + name)


def wait(name):
    while not Path("/run/" + name).exists():
        time.sleep(0.1)


def initial_page(page, label):
    # Only the initial HTML GET can be repeated. HTTP status, redirect,
    # decoding and form validation failures must reach the driver.
    try:
        return page()
    except (TimeoutError, URLError) as error:
        if isinstance(error, URLError) and not isinstance(error.reason, TimeoutError):
            raise
        print(f"Timeout fetching {label}, retrying the GET once", flush=True)
        return page()


def render(name, until=lambda page, _: page()):
    return Form(sys.argv[1], "demo", name, until)


if sys.argv[2:] == ["--preflight"]:
    original = render("original", initial_page)
    signal("rendered", original.trigger)
    wait("submit-original")
elif len(sys.argv) == 2:
    original = render("original")
else:
    raise ValueError("expected an origin and optional --preflight")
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
