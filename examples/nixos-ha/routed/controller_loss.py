def survivors():
    def services(host, *units):
        ids = host.succeed("cat /proc/sys/kernel/random/boot_id").strip()
        for service in units:
            active = host.succeed(f"systemctl is-active {service}").strip()
            invocation = host.succeed(f"systemctl show -P InvocationID {service}").strip()
            assert active == "active" and len(invocation) == 32
            ids += "/" + invocation
        return ids

    def database_role(host, standby):
        identity = host.succeed(sql("SELECT system_identifier, timeline_id, pg_is_in_recovery() "
                                    "FROM pg_control_system(), pg_control_checkpoint()")).strip()
        assert identity.endswith("|t" if standby else "|f"), identity
        return services(host, "postgresql.service"), identity

    return (
        services(frontend, "hydra-browser.service", "haproxy.service"),
        services(machine, "haproxy.service", unit),
        database_role(primary, False), database_role(replica, True),
        database_role(routes, False), database_role(routesreplica, True),
    )


before_loss = survivors()


def finish_controller_loss(state):
    try:
        machine.wait_until_succeeds(
            f"test x$(systemctl show -P SubState {unit}) = xexited",
            timeout=timedelta(seconds=240),
        )
        machine.succeed(f"test x$(systemctl show -P Result {unit}) = xsuccess")
        machine.succeed(f"test -f {state}/controller-loss-settled")
        assert survivors() == before_loss
    finally:
        print(machine.succeed(f"journalctl --no-pager -u {unit}"))
