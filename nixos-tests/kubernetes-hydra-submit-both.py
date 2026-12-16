with subtest("Submit both public forms and hold each physical attempt after the Nix process exits"):
    for lane in lanes:
        pass  # @submitLane@
    assert lanes[0]["early"][0]["invocation"] != lanes[1]["early"][0]["invocation"]
    if split_evaluation:
        assert lanes[0]["early"][3]["operation"] != lanes[1]["early"][3]["operation"]
        for lane in lanes:
            evaluator = evaluator_hosts[lane["name"]]
            output = lane["realization"]["outputPath"]
            assert _worker_invalid(evaluator, settings, output) == {output}
            attempts = evaluator.succeed(join([
                settings["sqlite"], "-readonly", "-cmd", ".timeout 5000", settings["evaluatorJournal"],
                "SELECT invocation FROM hydra_eval_attempts",
            ]))
            assert attempts.splitlines() == [lane["early"][3]["invocation"]]
            assert active_producers(lane)
