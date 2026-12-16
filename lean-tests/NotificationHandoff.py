"""Controlled replacement of writers behind ordinary build notifications."""
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import runpy
import socket
import sqlite3
import sys


def raw(path, query):
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as db:
        return db.execute(query).fetchall()


class Handoff:
    def __init__(self, promotion, psql):
        self.promotion, self.bin = promotion, Path(psql).parent
        self.remote = False

    def prepare(self, work, remote, pg_source, services, tool):
        self.work, self.remote, self.pg_source = work, remote, pg_source
        self.services, self.tool = services, tool
        self.sqlite = ["sender"]
        if not pg_source:
            self.sqlite.append("registry")
        if not remote:
            self.sqlite.append("inbox")
            return
        root = work.parent / ("source" if pg_source else "mixed")
        root.mkdir()
        self.spec = {"root": str(root), "pg": str(self.bin)}
        self.promotion["setup_primary"](self.spec)
        self.promotion["query"](self.spec, "primary", "CREATE DATABASE inbox")
        self.promotion["setup_standby"](self.spec)
        self.route("primary")

    def stop(self):
        if self.remote:
            self.promotion["stop_servers"](self.spec)
            self.remote = False

    def route(self, writer):
        config = self.services.with_suffix(".new")
        address = Path(self.spec["root"]) / (writer + "-socket")
        config.write_text("".join(
            f"[{service}]\nhost={address}\nport=5432\nuser=postgres\ndbname={db}\noptions=-clock_timeout=2s\n"
            for service, db in (("inbox", "inbox"), ("source", "postgres"))))
        config.replace(self.services)

    def query(self, service, statement):
        # Decode bytea only. Preserve the original JSON, including its encoding.
        data = self.tool(self.bin / "psql", "-XAt", "-v", "ON_ERROR_STOP=1", "service=" + service, "-c",
                         f"SELECT row_to_json(r) FROM ({statement}) r")
        return [tuple(bytes.fromhex(x[2:]) if isinstance(x, str) and x.startswith("\\x") else x
                      for x in json.loads(line).values()) for line in data.splitlines()]

    def source(self, statement):
        return self.query("source", statement)

    def registrations(self):
        return self.source("SELECT invocation, scope, trigger_id, submission, binding "
                           "FROM hydra_jobset_run_registry.runs ORDER BY invocation")

    def namespace(self):
        return self.source("SELECT encode(identity,'hex'),binding FROM hydra_notification_source.publisher")

    def intents(self):
        return self.source("SELECT request_id - 9223372036854775808 AS biased, invocation::text, attempt::text, "
                           "name, selection, ordinal, evidence FROM hydra_realization_registration.bindings "
                           "ORDER BY request_id")

    def decisions(self):
        if self.pg_source:
            return self.source("SELECT request_id::text,generation::text,state,assignment::text "
                               "FROM hydra_completion.authorized_requests ORDER BY request_id")
        return raw(self.work / "registry", "SELECT request_id,generation,state,assignment "
                   "FROM hydra_authorized_requests ORDER BY request_id")

    def journals(self):
        fields = "scope,id,destination,payload,receipt"
        sent = raw(self.work / "sender", f"SELECT {fields} FROM hydra_notifications ORDER BY id")
        received = (self.query("inbox", f"SELECT {fields} FROM hydra_notifications.entries ORDER BY id")
                    if self.remote else raw(self.work / "inbox", f"SELECT {fields} FROM hydra_notifications ORDER BY id"))
        return sent, received

    def capture(self, namespace, registrations, intents):
        sent, received = self.journals()
        assert len(sent) == len(received) == 2 and sent[0][-1] and sent[1][-1] is None
        for outbox, inbox in zip(sent, received):
            assert json.loads(outbox[0]) == ["build-decisions-v1", [namespace()[0][0], json.loads(inbox[2])]]
            assert inbox[0] == b"build-decisions-v1" and inbox[-1] is None
            assert outbox[1:4] == inbox[1:4]
        self.before = (namespace(), registrations(), intents(), self.decisions(), sent, received)
        self.effects = self.work / "effects"
        assert not self.effects.exists()

    def replace(self, port):
        with socket.socket() as probe:
            assert probe.connect_ex(("127.0.0.1", port)) != 0
        retired = self.work / "retired"
        retired.mkdir()
        # Only the gateway wrote the local databases. Its process has exited.
        # SQLite backup includes committed WAL. Retire the entire original file set.
        for name in self.sqlite:
            source, successor = self.work / name, self.work / (name + ".copy")
            with closing(sqlite3.connect(source.as_uri() + "?mode=ro", uri=True)) as db, \
                    closing(sqlite3.connect(successor)) as target:
                db.backup(target)
                assert target.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
            for suffix in ("", "-wal", "-shm", "-journal"):
                path = self.work / (name + suffix)
                if path.exists():
                    path.rename(retired / path.name)
            assert (retired / name).is_file() and not source.exists()
            successor.rename(source)
            assert not source.samefile(retired / name)
        self.retired = {path: sha256(path.read_bytes()).digest() for path in retired.iterdir()}
        if self.remote:
            query = self.promotion["query"]
            watermark = query(self.spec, "primary", "SELECT pg_current_wal_flush_lsn()")
            caught = f"SELECT pg_is_in_recovery() AND pg_last_wal_replay_lsn() >= '{watermark}'::pg_lsn"
            self.promotion["wait_for"]("protected notification prefix", lambda: query(
                self.spec, "replica", caught) == "t")
            self.promotion["pg"](self.spec, "pg_ctl", "-D", Path(self.spec["root"]) / "primary",
                                 "-w", "-t", "15", "-m", "immediate", "stop")
            assert self.promotion["sql"](self.spec, "primary", "SELECT 1", check=False).returncode
            assert query(self.spec, "replica", caught) == "t"
            assert query(self.spec, "replica", "SELECT pg_promote(true, 10)") == "t"
            self.route("replica")
            assert self.source("SELECT pg_is_in_recovery() AS recovering, "
                               "current_setting('transaction_read_only') AS ro") == [(False, "off")]
            print(f"Stopped primary, promoted after WAL replay through {watermark}", flush=True)

    def verify(self, namespace, registrations, intents, recovered):
        assert all(sha256(path.read_bytes()).digest() == digest for path, digest in self.retired.items())
        if self.remote:
            assert not (Path(self.spec["root"]) / "primary/postmaster.pid").exists()
        sent, received = self.journals()
        old_namespace, old_runs, old_intents, old_decisions, old_sent, old_received = self.before
        assert namespace() == old_namespace and registrations()[:1] == old_runs
        assert intents()[:2] == old_intents and self.decisions()[:2] == old_decisions
        assert received[:2] == old_received and sent[0] == old_sent[0]
        assert sent[1][:-1] == old_sent[1][:-1]
        if not recovered:
            assert sent == old_sent and received == old_received
            return
        assert sent[1][-1] is not None
        if len(sent) == 2:
            self.second = sent[1][-1]
            assert not self.effects.exists()
        else:
            assert len(sent) == 4 and sent[1][-1] == self.second

    def consume(self):
        # This consumer selects just the delayed sibling. Neither a deposit
        # nor its acknowledgement executes this separate subscriber action.
        _, received = self.journals()
        with self.effects.open("xb") as effect:
            effect.write(received[1][1])
        self.check_effect()

    def check_effect(self):
        _, received = self.journals()
        assert self.effects.read_bytes() == self.before[-1][1][1] == received[1][1]
        assert self.effects.read_bytes() != received[0][1] and all(row[-1] is None for row in received)


if __name__ == "__main__":
    promotion, paired, *args = sys.argv[1:]
    runpy.run_path(paired)["fixture"](*args, handoff=Handoff(runpy.run_path(promotion), args[4]))
