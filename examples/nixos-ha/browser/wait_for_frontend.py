def wait_for_frontend(edge, probe=None):
    units = ["hydra-browser.service", "haproxy.service"]
    if probe:
        units.append("keepalived.service")
    try:
        # Keepalived may still be waiting for its startup timer.
        for service in units:
            edge.wait_until_succeeds(f"systemctl is-active --quiet {service}", timeout=timeout)
        for port in (3004, 3003):
            edge.wait_for_open_port(port, timeout=timeout)
        if probe:
            edge.wait_until_succeeds(shlex.join([
                "runuser", "-u", "hydra-vrrp", "--", probe,
            ]), timeout=timeout)
    except Exception:
        print(edge.execute("systemctl status --no-pager " + shlex.join(units))[1])
        print(edge.execute("ip -4 addr show dev eth1")[1])
        raise
