with subtest("Check both receiving stores against the pre-loss witnesses before the first submission"):
    offline_origin()
    for lane in lanes:
        host = servers[lane["node"]]
        baseline, text_input = witnesses[lane["node"]]
        profile = lane["realization"]
        assert cache_closure(host, "local", profile["derivationPath"]) == baseline
        assert _worker_invalid(host, settings, text_input, profile["outputPath"]) == {profile["outputPath"]}
        host.succeed(f"test ! -e {settings['state']}/build-invocations")
    source_elapsed("two verified staged closures and ready web lanes")


for lane in lanes:
    with subtest(f"Submit {lane['name']} and replay the receipt with one active charge"):
        submit_lane(lane)
        replay(lane)
        assert check_early(lane) == lane["early"]
        source_elapsed(lane["name"] + " charged build and receipt replay")
        lane["retired"] = settle(lane)
        offline_origin()
        source_elapsed(lane["name"] + " settled")


with subtest("Replay the original and fresh submissions after both settle"):
    assert lanes[0]["early"][0]["invocation"] != lanes[1]["early"][0]["invocation"]
    assert lanes[0]["early"][3]["operation"] != lanes[1]["early"][3]["operation"]
    for lane in lanes:
        replay(lane)
        receipt, grant, execution, attempt, intent = lane["early"]
        closed = check_evaluator_journal(kube4, seeded["profiles"], lane["name"], terminal=True)
        assert check_registration(lane, receipt, grant, closed) == intent
        assert web.execution(lane) == lane["retired"]
        run = lane["browser"].wait_for_result(receipt["invocation"], evaluation="succeeded")
        assert run["status"] == "succeeded"
        host = servers[lane["node"]]
        assert len(host.succeed(f"cat {settings['state']}/build-invocations").splitlines()) == 1
        host.succeed(join([settings["nixStore"], "--store", "local", "--verify-path", lane["realization"]["outputPath"]]))
    offline_origin()
    source_elapsed("both final replays and verified outputs")
