route_boot = "cat /proc/sys/kernel/random/boot_id"
route_fence = "/run/hydra-primary-fenced"
promotion_unit = "hydra-promote-standby.service"
old_reader = shlex.join([
    f"{pg}/psql", "-XAtqw", "--dbname",
    f"host={route_ip} user=hydra_route_reader dbname=hydra_route connect_timeout=3",
    "-c", "SELECT system_identifier FROM pg_control_system()",
])
pending_rows = """
    SELECT json_build_array(
      (SELECT row_to_json(r) FROM hydra_promotion_route.routes r),
      (SELECT row_to_json(o) FROM hydra_promotion_route.operations o))
"""


def start_route_pair():
    routes.succeed("touch /run/hydra-primary-enabled", "systemctl start postgresql.target")
    routes.wait_for_unit("postgresql-setup.service", timeout=timeout)
    routesreplica.succeed("systemctl start hydra-seed-standby.service",
                          "systemctl start postgresql.target", timeout=timeout)
    routesreplica.wait_for_unit("postgresql-setup.service", timeout=timeout)
    sync = sql("SELECT EXISTS (SELECT 1 FROM pg_stat_replication "
               f"WHERE client_addr = '{standby_ip}' AND application_name = 'hydra_standby' "
               "AND state = 'streaming' AND sync_state = 'sync')")
    routes.wait_until_succeeds(f'test "$({sync})" = t', timeout=timeout)
    return machine.succeed(old_reader).strip(), routes.succeed(route_boot).strip()


def attest(cluster, position):
    routesreplica.succeed(f"umask 077; printf 'CLUSTER=%s\\nCUTOFF=%s\\n' {cluster} {position} > {route_fence}")


def deny_promotion(missing=False):
    routesreplica.fail(f"systemctl start {promotion_unit}", timeout=timeout)
    result = routesreplica.succeed(f"systemctl show -p Result --value {promotion_unit}").strip()
    assert result == ("resources" if missing else "exit-code"), result
    routesreplica.succeed(f"systemctl reset-failed {promotion_unit}")
    assert routesreplica.succeed(route_sql("SELECT pg_is_in_recovery()")).strip() == "t"


def before_route_cut(identity, cutoff):
    assert identity == route_identity and identity.isdigit()
    pending = routes.succeed(route_sql(pending_rows))
    routesreplica.fail(f"test -e {route_fence}")
    deny_promotion(missing=True)
    routes.crash()
    attest(identity, cutoff)
    deny_promotion()
    return pending


def promote_route(identity, cutoff):
    assert routesreplica.succeed(route_sql(pending_rows)) == pending_before_cut
    routesreplica.succeed(f"rm {route_fence}")
    deny_promotion(missing=True)
    attest(identity, "malformed")
    deny_promotion()
    attest(0, cutoff)
    deny_promotion()
    attest(identity, cutoff)
    routesreplica.succeed(f"systemctl start {promotion_unit}", f"rm {route_fence}", timeout=timeout)


def restart_old_route(data):
    routes.start()
    routes.wait_for_unit("multi-user.target", timeout=timeout)
    assert routes.succeed(route_boot).strip() != initial_route_boot
    routes.succeed(f"test -s {data}/PG_VERSION", "test ! -e /run/hydra-primary-enabled",
                   "systemctl start postgresql.service")
    routes.fail("systemctl is-active --quiet postgresql.service")
    control = routes.succeed(shlex.join([*as_postgres, "env", "LC_ALL=C", f"{pg}/pg_controldata", data]))
    identifier, = [line.split(":", 1)[1].strip() for line in control.splitlines()
                   if line.startswith("Database system identifier:")]
    assert identifier == route_identity
    machine.fail(old_reader, timeout=timeout)
