"""Interrupt a named evaluator after append and issue a distinct guarded replacement."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, suppress
import json
import os
from pathlib import Path
import runpy
import signal
import socket
import subprocess
import sys
import tempfile


def scenario(work, limit, common, listener, rows, lean, test, evaluator, sqlite, bash, scheduler, *, lose_journal,
             late=False, trust_old=True):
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
        'if [[ $gate == old-gate && ! -e "$HYDRA_FIXTURE/late" ]]; then printf "%s" "$$" > "$HYDRA_FIXTURE/stopped"; exit 1; fi\n'
        'drv=two; if [[ $gate == old-gate ]]; then drv=late; fi\n'
        'printf \'{"attrPath":["last"],"drvPath":"/nix/store/%s.drv","outputs":{"out":null}}\\n\' "$drv"\n'
    )
    if late:
        (work / "late").touch()
    producer.chmod(0o700)
    target = listener(common, evaluator, sqlite, work, "journal")
    current = target
    ledger = work / "ledger.sqlite"
    queue = work / "queue.json"
    route = {"authority": target.authority, "claimant": "17", "host": "127.0.0.1",
             "port": target.port, "enablePrelaunch": True, "trustDirectSuccess": trust_old}
    settings = {"sqlite": sqlite, "ledger": str(ledger), "pool": "recovery",
                "registrations": str(work / "registrations.sqlite"),
                "resourceLimits": [{"name": "cpu", "maximum": limit}], "evaluationScopes": [],
                "evaluators": [route]}
    registrations = settings["registrations"]
    placement = {"id": "local", "worker": "builder", "operation": "51", "claimant": "19",
                 "profile": "build", "targetStore": "local", "demand": [{"name": "cpu", "units": 1}]}
    settings["materialization"] = {"reportPage": 1, "selections": [
        {"authority": target.authority, "profile": "gated", "originStore": "local",
         "storeDir": "/nix/store", "name": [name], "output": "out", "placements": [placement]}
        for name in ("first", "last")]}
    queue.write_text(json.dumps(settings))

    def checkpoint():
        assert rows(ledger, "SELECT operation FROM hydra_resource_reserved_grants "
                            "WHERE assignment IS NOT NULL AND expected IS NULL") == [("41",)]
        assert rows(ledger, "SELECT * FROM hydra_queue_report_cursor") == [("91", "0", "41", "1", None, None)]
        return (rows(ledger, "SELECT * FROM hydra_queue_report_rows"),
                rows(registrations, "SELECT request_id,evidence FROM hydra_realization_intents"))

    def phase(name):
        subprocess.run([lean, "-DwarningAsError=true", "--run", test, name, sqlite, str(work),
                        target.authority, current.authority, str(current.port), str(limit)], check=True, timeout=20)

    def advance(command="execute-evaluations", *, unreachable=False):
        args = [scheduler, command, queue, "--once"]
        if current is target and not unreachable:
            subprocess.run(args, check=True, timeout=15)
            return
        # The original report remains unavailable. A failed pass must
        # still advance independent work, including the successor.
        result = subprocess.run(args, capture_output=True, text=True, timeout=15)
        assert result.returncode > 0 and "evaluation reports 91:0:41:" in result.stderr, result
        if unreachable:
            assert "91:0:42:" not in result.stderr, result
            assert "held evaluation 91:0:41:" in result.stderr, result
            return
        assert "wrong evaluator authority" in result.stderr, result
        if not (work / "replacement").exists():
            assert "held evaluation 91:0:41:" in result.stderr, result

    def attempt(number, source=None):
        return rows((source or current).journal, "SELECT source,next_ordinal,outcome FROM hydra_eval_attempts "
                                                 f"WHERE invocation='91' AND number='{number}'")

    def reports(number, source=None):
        return rows((source or current).journal, "SELECT ordinal,report FROM hydra_eval_reports "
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
        # Fixture-only registration for report attribution. The grant is
        # seeded independently in Lean, bypassing placement and ingress.
        subprocess.run([sqlite, registrations, "INSERT INTO hydra_jobset_runs "
                        "(invocation, scope, trigger, submission, binding) VALUES "
                        "(91, CAST('[]' AS BLOB), CAST('trigger' AS BLOB), "
                        "CAST('submission' AS BLOB), CAST('{}' AS BLOB))"], check=True)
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
        advance()
        saved = checkpoint()
        [(_, evidence)] = saved[1]
        citation = json.loads(evidence)["headlessReport"]
        assert citation["authority"] == target.authority and citation["attempt"] == "1"
        assert citation["name"] == ["first"] and citation["operation"] == "41"
        if late:
            # Keep the predecessor and its foreground producer live. Only
            # the scheduler loses its route, through a reserved closed port.
            other = listener(common, evaluator, sqlite, work, "other", exclude=(target.port,))
            assert other.authority != target.authority
            other.serve(stack, log)
            stack.callback(cleanup)
            new_route = route | {"authority": other.authority, "port": other.port, "trustDirectSuccess": True}
            state = "SELECT state,winning_operation FROM hydra_resource_reserved_requests"
            slots = ("SELECT operation,assignment,slot_held FROM hydra_resource_reserved_grants "
                     "ORDER BY operation")
            with socket.socket() as closed:
                closed.bind(("127.0.0.1", 0))
                missing = route | {"port": closed.getsockname()[1]}
                queue.write_text(json.dumps(settings | {"evaluators": [missing, new_route]}))
                replace(valid, accepted=False)
                request["nextAt"] = {"authority": other.authority, "attempt": request.pop("nextAttempt")}
                valid.write_text(json.dumps(request))
                replace(valid)
                fresh = grant(1)
                (work / "replacement").write_text(fresh)
                advance(unreachable=True)
                wait(lambda: len(reports(2, other)) == 1, "successor report during predecessor outage")
                assert rows(ledger, state) == [("pending", "42")]
                assert rows(ledger, slots) == [("41", "0", 1), ("42", "1", 1)]
                assert rows(ledger, "SELECT operation,resource,units FROM hydra_resource_reserved_charges "
                                    "ORDER BY operation") == [("41", b"cpu", 2), ("42", b"cpu", 2)]
                assert (attempt(1), reports(1)) == prior and checkpoint() == saved
                common["unblock"](old_gate)
                wait(lambda: attempt(1)[0][1:] == ("2", b'"completed"'), "delayed predecessor success")
                advance(unreachable=True)
                assert rows(ledger, slots) == [("41", "0", 1), ("42", "1", 1)]
                assert checkpoint() == saved

            # The original seal can settle only its own physical charge. It
            # must not decide the replacement, still blocked after one report.
            queue.write_text(json.dumps(settings | {"evaluators": [route, new_route]}))
            advance()
            assert rows(ledger, state) == [("pending", "42")]
            assert rows(ledger, slots) == [("41", "0", int(not trust_old)), ("42", "1", 1)]
            assert attempt(2, other)[0][1:] == ("1", None)
            common["unblock"](gate)
            wait(lambda: attempt(2, other)[0][1:] == ("2", b'"completed"'), "successor success")
            advance()
            replace(valid)
            advance()
            assert rows(ledger, state) == [("succeeded", "42")]
            assert rows(ledger, slots) == [("41", "0", int(not trust_old)), ("42", "1", 0)]
            assert grant(0) == original and grant(1) == fresh
            latest = launches.read_text().splitlines()
            assert len(latest) == 2 and latest[:1] == first
            assert bytes.fromhex(citation["binding"]) == prior[0][0][0]
            assert rows(ledger, "SELECT * FROM hydra_queue_report_cursor") == [
                ("91", "0", "41", "2", "2", b'"completed"')]
            assert rows(ledger, "SELECT operation,ordinal,report FROM hydra_queue_report_rows ORDER BY ordinal") == [
                ("41", ordinal, report) for ordinal, report in reports(1)]
            [(first_id, first_evidence), (_, last)] = rows(registrations, "SELECT request_id,evidence "
                                                  "FROM hydra_realization_intents ORDER BY request_id")
            assert [(first_id, first_evidence)] == saved[1]
            assert json.loads(last)["headlessReport"] == citation | {
                "name": ["last"], "ordinal": "1", "derivation": "/nix/store/late.drv"}
            assert json.loads(reports(2, other)[1][1])["drvPath"] == "/nix/store/two.drv"
            return

        process.kill()
        assert process.wait(timeout=10) == -signal.SIGKILL
        # The separate producer is still blocked. The controller has no
        # evidence of its eventual exit, so it must retain the charge.
        def stop_old():
            common["unblock"](old_gate)
            stopped = work / "stopped"
            wait(lambda: stopped.exists() and stopped.read_text() == first[0], "old producer exit")

        replace(valid, accepted=False)  # Transport loss proves nothing about the journal.
        if lose_journal:
            stop_old()
            # Discard SQLite history, including any uncheckpointed writes.
            # Reusing the filename and routing the old label to the new
            # listener must not confer the old authority.
            target.journal.unlink()
            for suffix in ("-wal", "-shm", "-journal"):
                Path(str(target.journal) + suffix).unlink(missing_ok=True)
            current = listener(common, evaluator, sqlite, work, "journal", exclude=(target.port,))
            assert current.authority != target.authority
            current.reject(current.settings | {"prelaunchAuthority": target.authority}, b"journal_authority_mismatch")
            stale = route | {"port": current.port}
            settings["evaluators"] = [stale, stale | {"authority": current.authority}]
            queue.write_text(json.dumps(settings))
        process = current.serve(stack, log)
        stack.callback(cleanup)
        advance()
        assert launches.read_text().splitlines() == first
        assert checkpoint() == saved
        if lose_journal:
            assert not attempt(1) and not reports(1)
            replace(valid, accepted=False)
            request["nextAt"] = {"authority": current.authority, "attempt": request.pop("nextAttempt")}
            valid.write_text(json.dumps(request))

        invalid = work / "invalid.json"

        def refuse(reason=None, attempt=None, **updates):
            if attempt is not None:
                if lose_journal:
                    updates["nextAt"] = request["nextAt"] | {"attempt": attempt}
                else:
                    updates["nextAttempt"] = attempt
            invalid.write_text(json.dumps(request | updates))
            replace(invalid, accepted=False, reason=reason)

        disabled = settings["evaluators"].copy()
        disabled[0] = disabled[0] | {"enablePrelaunch": False}
        queue.write_text(json.dumps(settings | {"evaluators": disabled}))
        replace(valid, accepted=False, reason="a protected evaluator requires an authority-bound adapter")
        queue.write_text(json.dumps(settings))
        if lose_journal:
            exclusive = "provide exactly one of nextAttempt or nextAt"
            refuse(nextAttempt=2, reason=exclusive)
            refuse(nextAt=None, reason=exclusive)
            refuse(nextAt={"authority": target.authority, "attempt": 2}, reason="distinct journal authority")
            stale, fresh_route = settings["evaluators"]
            wrong = [stale, fresh_route | {"claimant": "18"}]
            queue.write_text(json.dumps(settings | {"evaluators": wrong}))
            replace(valid, accepted=False, reason="original claimant")
            queue.write_text(json.dumps(settings))
            # Another writer has claimed attempt three on the successor.
            subprocess.run([sqlite, current.journal, "INSERT INTO hydra_eval_attempts "
                            "(invocation, number, source) VALUES ('91', '3', CAST('other' AS BLOB))"], check=True)
            refuse(attempt=3, reason="replacement attempt is not unused")
        refuse(descriptor=original.replace("gated", "other"))
        refuse(expected=0)
        refuse(assignment=1)
        refuse(attempt=1)
        refuse(nextToken=[11] * 32)
        refuse(nextOperation=41)
        state = "SELECT state,winning_operation FROM hydra_resource_reserved_requests"
        assert rows(ledger, state) == [("pending", "41")]
        expected_prior = ([], []) if lose_journal else prior
        if limit == 2:
            replace(valid, accepted=False, reason="insufficient capacity for both evaluator attempts")
            phase("old")
            assert checkpoint() == saved
            if not lose_journal:
                stop_old()
            assert not attempt(2) and launches.read_text().splitlines() == first
            assert (attempt(1), reports(1)) == expected_prior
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
        refuse(attempt=3, nextOperation=43, nextToken=[13] * 32)
        advance()
        wait(lambda: len(reports(2)) == 1, "fresh work before successor completion")
        replace(valid)
        advance()
        phase("open")
        assert rows(ledger, state) == [("pending", "42")]
        assert expected_prior == (attempt(1), reports(1))
        assert checkpoint() == saved

        if not lose_journal:
            stop_old()
        common["unblock"](gate)
        wait(lambda: attempt(2)[0][1:] == ("2", b'"completed"'), "successful fresh completion")
        advance()
        replace(valid)
        phase("done")
        assert checkpoint() == saved
        latest = launches.read_text().splitlines()
        assert len(latest) == 2 and latest[:1] == first
        assert expected_prior == (attempt(1), reports(1)) and grant(0) == original and grant(1) == fresh
        assert rows(ledger, state) == [("succeeded", "42")]
        assert rows(ledger, "SELECT operation,slot_held FROM hydra_resource_reserved_grants "
                           "WHERE assignment IS NOT NULL ORDER BY assignment") == [("41", 1), ("42", 0)]
        if lose_journal:
            common["stop"](process)
            replace(valid)  # Both listeners offline, only the durable receipt remains.
        assert [json.loads(report)["attrPath"] for _, report in reports(2)] == [["first"], ["last"]]


def main(helpers, lean, test, evaluator, sqlite, bash, scheduler, prelaunch):
    common = runpy.run_path(helpers)
    shared = runpy.run_path(prelaunch)
    work = Path(tempfile.mkdtemp(prefix="recovery-", dir=os.environ["TMPDIR"])).resolve()
    print(work, flush=True)
    for lose_journal in (False, True):
        for limit in (2, 4):
            name = "lost" if lose_journal else "retained"
            scenario(work / f"{name}-{limit}", limit, common, shared["Listener"], shared["rows"],
                     lean, test, evaluator, sqlite, bash, scheduler, lose_journal=lose_journal)
    for trust in (False, True):
        scenario(work / f"late-{trust}", 4, common, shared["Listener"], shared["rows"],
                 lean, test, evaluator, sqlite, bash, scheduler, lose_journal=False, late=True, trust_old=trust)
    print("checked evaluator replacement with retained, unreachable and lost journals")


if __name__ == "__main__":
    main(*sys.argv[1:])
