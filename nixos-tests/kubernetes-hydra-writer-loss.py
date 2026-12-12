with subtest("Crash the verified writer while a descendant remains in the other worker's unit"):
    former = servers[before[1]]
    assert check_early(live) == live["early"]
    assert postgres_quorum_ready(observer) == before
    former.crash()
    after = postgres_recover(observer, before)
    assert cluster_ip(observer, "hydra-db-rw") == database_ip
    promoted = postgres_writer_ip(observer, after)
    for lane in lanes:
        assert web.query(lane, "SELECT host(inet_server_addr()) WHERE NOT pg_is_in_recovery()") == promoted
    assert web.execution(live) == live["early"][2]
    assert web.execution(finished) == settled
    replay(live)
    assert check_early(live) == live["early"]
    replay(finished)
    assert web.execution(finished) == settled
    finished["browser"].wait_for_result(finished["early"][0]["invocation"], evaluation="succeeded")

with subtest("Settle the original charged attempt on the promoted database before writer rejoin"):
    final = settle(live)
    former.start()
    former.wait_for_unit("k3s.service", timeout=timeout)
    postgres_rejoin(observer, before, after)
    for lane in lanes:
        replay(lane)
        assert web.execution(lane) == (final if lane is live else settled)
        lane["browser"].wait_for_result(lane["early"][0]["invocation"], evaluation="succeeded")
