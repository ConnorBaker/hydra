drivers = ("reconcile", "execute-evaluations", "execute-realizations")
interval = 50  # milliseconds between completed sweeps


def start_live_driver(machine, driver):
    machine.succeed(shlex.join(["systemd-run", "--unit", f"live-{driver}", tools["scheduler"],
                                driver, f"{state}/queue.json"]))
    machine.wait_for_unit(f"live-{driver}.service", timeout=timeout)
