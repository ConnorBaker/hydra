"""Move one block image after the old VM exits, without transferring its root."""

queue_root = "/var/lib/hydra-queue"
queue_device = "/dev/disk/by-id/virtio-warm-queue"


def mount_queue(guest):
    guest.succeed(f"mkdir {queue_root} && mount {queue_device} {queue_root}")
    identity = guest.succeed(f"blkid -p -s UUID -o value {queue_device}").strip()
    assert identity
    return identity


def bind_address(guest):
    # Workers retain the original authority address in their mounted config.
    guest.succeed(f"ip address add {tools['server']}/32 dev eth1")
    for peer in hosts:
        peer.succeed(f"ip neighbour flush to {tools['server']} dev eth1")


with subtest("Keep both named histories on one exclusive data disk"):
    assert queue_host is kube2 and not kube4.booted
    queue_host.succeed(f"mkfs.ext4 -q {queue_device}")
    queue_uuid = mount_queue(queue_host)
    bind_address(queue_host)


def relocate_queue(old):
    with subtest("Transfer the retained disk and authority address to a cold host"):
        assert old is kube2 and not old.booted and old.process is not None and old.process.poll() is not None
        assert not kube4.booted
        # The pinned VM launcher preserves empty0.qcow2 when present.
        source = old.state_dir / "empty0.qcow2"
        target = kube4.state_dir / "empty0.qcow2"
        assert source.is_file() and not target.exists()
        original = source.stat()
        source.rename(target)
        moved = target.stat()
        assert not source.exists() and (moved.st_dev, moved.st_ino) == (original.st_dev, original.st_ino)
        kube4.start()
        kube4.wait_for_unit("multi-user.target", timeout=timeout)
        kube4.succeed("test $(hostname) = kube4 && test ! -e /var/lib/hydra-web")
        assert mount_queue(kube4) == queue_uuid
        bind_address(kube4)
        return kube4
