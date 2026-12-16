
device = "/dev/disk/by-id/virtio-application"
state = tools["state"]


def mount_volume(host):
    host.succeed(f"test ! -e {state}/receiver && test ! -e {state}/gateway.json")
    host.succeed(f"mount {device} {state}")
    uuid = host.succeed(f"blkid -p -s UUID -o value {device}").strip()
    assert uuid
    return uuid


def bind_application(host):
    # Keep the frontend origin and the SQL client's authorized address together.
    host.succeed(f"ip address add {app_address}/32 dev eth1")
    for peer in (*dbs.values(), evaluator):
        peer.succeed(f"ip neighbour flush to {app_address} dev eth1")
    host.succeed("systemctl start haproxy")
    host.wait_for_unit("haproxy.service", timeout=timeout)
    cmd = shlex.join([tools["psql"], "-XAtqw", "service=writer", "-c", "SELECT inet_client_addr()"])
    host.wait_until_succeeds(
        f'test "$(PGSERVICEFILE={tools["services"]} {cmd})" = {app_address}', timeout=timeout)


with subtest("Provision one exclusive application volume and address, leaving the spare off"):
    assert not spare.booted
    primary.wait_for_unit("multi-user.target", timeout=timeout)
    primary.succeed(f"mkfs.ext4 -q {device}")
    volume = mount_volume(primary)
    primary.succeed(f"chmod 0700 {state}")
    bind_application(primary)
