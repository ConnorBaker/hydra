"""Interrupt a named evaluator after append and issue a distinct guarded replacement."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, suppress
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import tempfile


def scenario(work, limit, common, listener, rows, lean, test, evaluator, sqlite, bash, scheduler):
    work.mkdir()
    wait = common["await_observation"]
    gate = work / "gate"
    old_gate = work / "old-gate"
    os.mkfifo(old_gate)
    os.mkfifo(gate)
    launches = work / "launches"
    producer = work / "producer"
    # Each producer is one foreground bash process. The fresh producer can only
    # produce the second report after both distinct capacity holds are verified.
    producer.write_text(
        f"#!{bash}\n"
        'set -eu\n'
        'printf "%s\\n" "$$" >> "$HYDRA_FIXTURE/launches"\n'
        'gate=old-gate\n'
        'if [[ -e "$HYDRA_FIXTURE/replacement" ]]; then gate=gate; fi\n'
        'exec 3<> "$HYDRA_FIXTURE/$gate"\n'
        'printf "%s\\n" \'{"attrPath":["first"],"drvPath":"/nix/store/one.drv","outputs":{"out":null}}\'\n'
        'IFS= read -r -t 90 _ <&3\n'
        'if [[ $gate == old-gate ]]; then printf "%s" "$$" > "$HYDRA_FIXTURE/stopped"; exit 1; fi\n'
        'printf "%s\\n" \'{"attrPath":["last"],"drvPath":"/nix/store/two.drv","outputs":{"out":null}}\'\n'
    )
    producer.chmod(0o700)
    target = listener(common, evaluator, sqlite, work, "journal")
    ledger = work / "ledger.sqlite"
    queue = work / "queue.json"
    route = {"authority": target.authority, "claimant": "17", "host": "127.0.0.1",
             "port": target.port, "enablePrelaunch": True, "trustDirectSuccess": True}
    settings = {"sqlite": sqlite, "ledger": str(ledger), "pool": "recovery",
                "registrations": str(work / "registrations.sqlite"),
                "resourceLimits": [{"name": "cpu", "maximum": limit}], "evaluationScopes": [],
                "evaluators": [route]}
    queue.write_text(json.dumps(settings))

    def phase(name):
        subprocess.run([lean, "-DwarningAsError=true", "--run", test, name, sqlite, str(work),
                        target.authority, str(target.port), str(limit)], check=True, timeout=20)

    def advance(command="execute-evaluations"):
        subprocess.run([scheduler, command, queue, "--once"], check=True, timeout=15)

    def attempt(number):
        return rows(target.journal, "SELECT source,next_ordinal,outcome FROM hydra_eval_attempts "
                                    f"WHERE invocation='91' AND number='{number}'")

    def reports(number):
        return rows(target.journal, "SELECT ordinal,report FROM hydra_eval_reports "
                                    f"WHERE invocation='91' AND number='{number}' ORDER BY ordinal")

    def grant(assignment):
        [(descriptor,)] = rows(ledger, "SELECT descriptor FROM hydra_resource_reserved_grants "
                                       f"WHERE request_id='91' AND assignment='{assignment}'")
        return descriptor.decode()

    def replace(file, accepted=True, reason=None):
        result = subprocess.run([scheduler, "replace-evaluation", queue, file], capture_output=True,
                                text=True, timeout=15)
        if accepted:
            assert result.returncode == 0, result.stderr
            assert result.stdout.strip() == "1", result.stdout
        else:
            assert result.returncode > 0, f"unexpected replacement from {file.read_text()}"
            if reason is not None:
                assert reason in result.stderr, result.stderr

    def cleanup():
        for path in [gate, old_gate]:
            with suppress(OSError):
                common["release"](path)

    with ExitStack() as stack:
        log = stack.enter_context((work / "evaluator.log").open("w"))
        process = target.serve(stack, log)
        stack.callback(cleanup)
        advance("reconcile")
        phase("seed")
        original = grant(0)
        request = {"request": 91, "generation": 0, "operation": 41, "claimant": 17,
                   "expected": None, "descriptor": original, "assignment": 0,
                   "nextAttempt": 2, "nextOperation": 42, "nextToken": [12] * 32}
        valid = work / "replace.json"
        valid.write_text(json.dumps(request))
        replace(valid, accepted=False, reason="original open attributed journal")
        advance()

        wait(lambda: len(reports(1)) == 1, "first commit before evaluator loss")
        prior = attempt(1), reports(1)
        assert prior[0][0][1:] == ("1", None) and prior[1][0][0] == "0"
        first = launches.read_text().splitlines()
        assert len(first) == 1
        process.kill()
        assert process.wait(timeout=10) == -signal.SIGKILL
        # The separate producer is still blocked. The controller has no
        # evidence of its eventual exit, so it must retain the charge.
        def stop_old():
            common["unblock"](old_gate)
            stopped = work / "stopped"
            wait(lambda: stopped.exists() and stopped.read_text() == first[0], "old producer exit")

        replace(valid, accepted=False)  # Transport loss proves nothing about the journal.
        target.serve(stack, log)
        stack.callback(cleanup)
        advance()  # Exact retry of the original Start does not rerun the producer.
        assert launches.read_text().splitlines() == first

        invalid = work / "invalid.json"

        def refuse(**updates):
            invalid.write_text(json.dumps(request | updates))
            replace(invalid, accepted=False)

        queue.write_text(json.dumps(settings | {"evaluators": [route | {"enablePrelaunch": False}]}))
        replace(valid, accepted=False)
        queue.write_text(json.dumps(settings))
        refuse(descriptor=original.replace("gated", "other"))
        refuse(expected=0)
        refuse(assignment=1)
        refuse(nextAttempt=1)
        refuse(nextToken=[11] * 32)
        refuse(nextOperation=41)
        if limit == 2:
            replace(valid, accepted=False, reason="insufficient capacity for both evaluator attempts")
            phase("old")
            stop_old()
            assert not attempt(2) and prior == (attempt(1), reports(1))
            return

        # Two callers present the same immutable request. Both must recover
        # assignment one even though only one can win the replacement.
        with ThreadPoolExecutor(max_workers=2) as callers:
            list(callers.map(replace, [valid, valid]))
        fresh = grant(1)
        (work / "replacement").write_text(fresh)
        assert json.loads(fresh)["demand"] == json.loads(original)["demand"]
        assert not attempt(2) and launches.read_text().splitlines() == first
        refuse(nextToken=[13] * 32)
        refuse(nextAttempt=3, nextOperation=43, nextToken=[13] * 32)
        advance()
        wait(lambda: len(reports(2)) == 1, "fresh work before successor completion")
        replace(valid)
        advance()
        phase("open")
        assert prior == (attempt(1), reports(1))

        stop_old()
        common["unblock"](gate)
        wait(lambda: attempt(2)[0][1:] == ("2", b'"completed"'), "successful fresh completion")
        advance()
        replace(valid)
        phase("done")
        latest = launches.read_text().splitlines()
        assert len(latest) == 2 and latest[:1] == first
        assert prior == (attempt(1), reports(1)) and grant(0) == original and grant(1) == fresh
        assert rows(ledger, "SELECT state,winning_operation FROM hydra_resource_reserved_requests") == [
            ("succeeded", "42")]
        assert rows(ledger, "SELECT operation,slot_held FROM hydra_resource_reserved_grants "
                           "WHERE assignment IS NOT NULL ORDER BY assignment") == [("41", 1), ("42", 0)]
        assert [json.loads(report)["attrPath"] for _, report in reports(2)] == [["first"], ["last"]]


def main(helpers, lean, test, evaluator, sqlite, bash, scheduler, prelaunch):
    common = runpy.run_path(helpers)
    shared = runpy.run_path(prelaunch)
    work = Path(tempfile.mkdtemp(prefix="recovery-", dir=os.environ["TMPDIR"])).resolve()
    print(work, flush=True)
    for limit in [2, 4]:
        scenario(work / f"limit-{limit}", limit, common, shared["Listener"], shared["rows"],
                 lean, test, evaluator, sqlite, bash, scheduler)
    print("guarded replacement preserved interrupted reports and charges through fresh success")


if __name__ == "__main__":
    main(*sys.argv[1:])
