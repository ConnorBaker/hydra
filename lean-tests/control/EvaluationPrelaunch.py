"""Race a previously authorized Start against a superseded assignment's prelaunch RPC."""

from contextlib import ExitStack, closing, suppress
import json
import os
from pathlib import Path
import re
import runpy
import sqlite3
import subprocess
import sys
import tempfile


def rows(path, query):
    with closing(sqlite3.connect(f"file:{path}?mode=ro", uri=True)) as db:
        return db.execute(query).fetchall()


class Listener:
    """Provision once, then restart on the same port with the returned authority."""

    def __init__(self, common, evaluator, sqlite, work, name, *, legacy=False, exclude=()):
        self.common = common
        self.evaluator = evaluator
        self.work = work
        self.journal = work / f"{name}.sqlite"
        self.config = work / f"{name}.json"
        self.port = common["allocate_port"]()
        while self.port in exclude:
            self.port = common["allocate_port"]()
        self.settings = {
            "sqlite": sqlite, "iets": str(work / "producer"), "journal": str(self.journal),
            "profiles": [{"key": "gated", "source": "gate"}],
        }
        self.config.write_text(json.dumps(self.settings))
        if not legacy:
            result = subprocess.run([evaluator, "--provision-journal", self.config], check=True,
                                    text=True, stdout=subprocess.PIPE, timeout=10)
            self.authority = result.stdout.strip()
            assert re.fullmatch(r"hydra-journal-v1:[a-f0-9]{64}", self.authority)
            self.settings["prelaunchAuthority"] = self.authority
            self.config.write_text(json.dumps(self.settings))

    def serve(self, stack, log):
        process = subprocess.Popen([self.evaluator, self.config, f"127.0.0.1:{self.port}"],
                                   stdout=log, stderr=subprocess.STDOUT,
                                   env=os.environ | {"HYDRA_FIXTURE": str(self.work)})
        stack.callback(self.common["stop"], process)
        self.common["await_server"](process, self.port)
        return process

    def reject(self, settings, reason, *, provision=False):
        config = self.work / "refuse.json"
        config.write_text(json.dumps(settings))
        args = (["--provision-journal", config] if provision
                else [config, f"127.0.0.1:{self.port}"])
        result = subprocess.run([self.evaluator, *args], capture_output=True, timeout=5)
        assert result.returncode > 0 and reason in result.stderr, (args, result.stderr)


def main(helpers, lean, test, evaluator, sqlite, bash, scheduler):
    common = runpy.run_path(helpers)
    wait = common["await_observation"]
    work = Path(tempfile.mkdtemp(prefix="prelaunch-", dir=os.environ["TMPDIR"])).resolve()
    print(work, flush=True)
    producer = work / "producer"
    launches = work / "launches"
    gate = work / "gate"
    os.mkfifo(gate)
    producer.write_text(
        f"#!{bash}\n"
        'set -eu\n'
        'printf "%s\\n" "$$" >> "$HYDRA_FIXTURE/launches"\n'
        'exec 3<> "$HYDRA_FIXTURE/gate"\n'
        'IFS= read -r -t 45 _ <&3\n'
        'printf "%s\\n" \'{"attrPath":["ready"],"drvPath":"/nix/store/ready.drv","outputs":{"out":null}}\'\n'
    )
    producer.chmod(0o700)
    primary = Listener(common, evaluator, sqlite, work, "journal")
    other = Listener(common, evaluator, sqlite, work, "other", exclude=(primary.port,))
    assert primary.authority != other.authority
    legacy = Listener(common, evaluator, sqlite, work, "legacy", legacy=True,
                      exclude=(primary.port, other.port))
    unqualified = dict(primary.settings)
    del unqualified["prelaunchAuthority"]
    primary.reject(unqualified, b"already exists", provision=True)
    primary.reject(unqualified, b"journal_authority_mismatch")
    primary.reject(primary.settings | {"prelaunchAuthority": other.authority}, b"journal_authority_mismatch")
    journal = primary.journal
    journal.rename(work / "saved")
    primary.reject(primary.settings, b"unable to open database")
    assert not journal.exists(), "listener silently recreated a missing history"
    (work / "saved").rename(journal)

    def args(phase):
        return [lean, "-DwarningAsError=true", "--run", test, phase, sqlite, str(work),
                str(producer), primary.authority, str(primary.port), other.authority,
                str(other.port), str(legacy.port)]

    def phase(name):
        subprocess.run(args(name), check=True, timeout=20)

    def sweep(name, command, *, local=None, batch=1, refusal=None):
        queue = work / f"{name}.json"
        queue.write_text(json.dumps({
            "sqlite": sqlite, "ledger": str(work / f"{name}.sqlite"),
            "registrations": str(work / f"{name}-registrations.sqlite"),
            "pool": "prelaunch", "resourceLimits": [{"name": "cpu", "maximum": 3}],
            "evaluationScopes": [], "evaluationBatch": batch,
            "evaluators": [{"authority": primary.authority, "claimant": "17",
                            "host": "127.0.0.1", "port": primary.port, "enablePrelaunch": True,
                            **({"prelaunchJournal": str(local)} if local else {})}],
        }))
        result = subprocess.run([scheduler, command, queue, "--once"], capture_output=True, text=True, timeout=15)
        if refusal:
            assert result.returncode > 0 and refusal in result.stderr, result
            assert rows(work / f"{name}.sqlite",
                        "SELECT operation,slot_held FROM hydra_resource_reserved_grants ORDER BY operation") == [
                            ("41", 1), ("42", 1)], "a failed check released a hold"
        else:
            assert result.returncode == 0, result

    def cleanup():
        with suppress(OSError):
            common["release"](gate)

    with ExitStack() as stack:
        log = stack.enter_context((work / "evaluator.log").open("w"))

        process = primary.serve(stack, log)
        other.serve(stack, log)
        legacy.serve(stack, log)
        sweep("delayed", "reconcile")
        delayed = subprocess.Popen(args("delay"))
        stack.callback(common["stop"], delayed)

        def authorized():
            if delayed.poll() is not None:
                raise RuntimeError(f"Start stopped before authorization with status {delayed.returncode}")
            return (work / "authorized").exists()

        wait(authorized, "authorized Start")
        phase("cut")
        common["stop"](process)
        process = primary.serve(stack, log)
        stack.callback(cleanup)
        phase("replay")
        # A positive mismatch blocks even a live RPC. Visit both grants so
        # the next bounded pass wraps to the superseded operation.
        sweep("delayed", "execute-evaluations", local=other.journal, batch=2,
              refusal="unexpected evaluator journal identity")
        sweep("ordinary", "reconcile")
        phase("ordinary")
        common["stop"](process)
        original = journal.read_bytes()
        sweep("ordinary", "execute-evaluations", local=journal, batch=2, refusal="held evaluation 63:0:41:")
        # Only the original refusal can be recovered without the listener.
        sweep("delayed", "execute-evaluations", local=journal)
        assert original == journal.read_bytes(), "recovery mutated the evaluator journal"
        primary.serve(stack, log)
        (work / "deliver").touch()
        assert delayed.wait(timeout=10) == 0
        assert not launches.exists(), "a delayed Start launched a superseded producer"

        for target in [other, legacy]:
            assert not rows(target.journal, "SELECT invocation FROM hydra_eval_attempts"), "wrong target mutated"

        sweep("unused", "reconcile")
        phase("unused")
        missing = work / "absent.sqlite"
        sweep("unused", "execute-evaluations", local=missing)
        assert not missing.exists(), "optional observation created a journal"
        phase("verify-unused")

        sweep("ordinary", "execute-evaluations", local=journal)
        assert rows(work / "ordinary.sqlite",
                    "SELECT operation,slot_held FROM hydra_resource_reserved_grants ORDER BY operation") == [
                        ("41", 1), ("42", 1)], "an ordinary zero-report seal passed for a prelaunch receipt"
        phase("alias")

        for name, target in [("other", other), ("legacy", legacy)]:
            phase(name)
            common["unblock"](gate)
            wait(lambda: rows(target.journal, "SELECT invocation, outcome FROM hydra_eval_attempts")
                 == [("62", b'"completed"')], f"{name} listener accepted its matching Start")

        # Both alternate journals now contain a successful terminal with the
        # exact same attempt and source as the producer about to block on A.
        sweep("started", "reconcile")
        phase("start")
        wait(lambda: len(launches.read_text().splitlines()) == 3, "control producer")
        queue = work / "started.json"
        data = json.loads(queue.read_text())
        route = data["evaluators"][0]
        data["evaluationBatch"] = 2
        for target, enabled in [(other, True), (legacy, False)]:
            query = "SELECT source FROM hydra_eval_attempts WHERE invocation='62' AND number='1'"
            assert rows(journal, query) == rows(target.journal, query)
            data["evaluators"] = [route | {"enablePrelaunch": enabled, "port": target.port,
                                          "trustDirectSuccess": True}]
            queue.write_text(json.dumps(data))
            result = subprocess.run([scheduler, "execute-evaluations", queue, "--once"],
                                    capture_output=True, text=True, timeout=15)
            assert result.returncode > 0, "misrouted consumer accepted a foreign terminal"
            assert rows(target.journal, "SELECT number FROM hydra_eval_attempts") == [("1",)]
            assert rows(work / "started.sqlite",
                        "SELECT operation,slot_held FROM hydra_resource_reserved_grants ORDER BY operation") == [
                            ("41", 1), ("42", 1)]
        common["unblock"](gate)
        wait(lambda: rows(journal, "SELECT next_ordinal,outcome IS NOT NULL FROM hydra_eval_attempts "
                                   "WHERE invocation='62' AND number='1'") == [("1", 1)],
             "control producer completion")
        phase("finish")
        assert len(launches.read_text().splitlines()) == 3, "expected one launch per listener"

    print("protected authority routing, prelaunch replay, delayed Start, ordinary seal and Start-first races passed")


if __name__ == "__main__":
    main(*sys.argv[1:])
