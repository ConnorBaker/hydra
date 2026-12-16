"""Controlled writer switch for the paired native publication VM."""
from contextlib import closing
from hashlib import sha256
from pathlib import Path
import shutil
import socket
import sqlite3
import subprocess
import sys

import PostgresPromotion as pg


# Run the two private clusters as the guest's postgres user. Neither is
# the NixOS default cluster. Their sockets are in distinct private directories.
def postgres(spec, action):
    if action == "start":
        pg.setup_primary(spec)
        pg.setup_standby(spec)
    elif action == "replace":
        cutoff = pg.query(spec, pg.OLD, "SELECT pg_current_wal_flush_lsn()")
        replayed = f"SELECT pg_is_in_recovery() AND pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn"
        pg.wait_for("managed completion WAL", lambda: pg.query(spec, pg.NEW, replayed) == "t")
        pg.pg(spec, "pg_ctl", "-D", Path(spec["root"]) / pg.OLD, "-w", "-t", "15", "-m", "immediate", "stop")
        assert pg.sql(spec, pg.OLD, "SELECT 1", check=False).returncode
        assert pg.query(spec, pg.NEW, replayed) == "t"
        assert pg.query(spec, pg.NEW, "SELECT pg_promote(true, 10)") == "t"
        print(f"Promoted after replay of protected managed result through {cutoff}", flush=True)
    elif action == "check":
        assert pg.sql(spec, pg.OLD, "SELECT 1", check=False).returncode
        assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "f"
    elif action == "stop":
        pg.stop_servers(spec)
    else:
        raise ValueError(action)


class Replacement:
    def __init__(self, settings, backend, cleanup):
        self.work = Path(settings["work"])
        self.sqlite = backend == "sqlite"
        if not self.sqlite:
            self.home = Path("/run/paired-history")
            self.home.mkdir(mode=0o700)
            shutil.chown(self.home, user="postgres", group="postgres")
            self.pg = settings["pg"]
            self.service = self.work / "service.conf"
            settings["service"] = str(self.service)
            cleanup.callback(self.control, "stop")
            self.control("start")
            self.route(pg.OLD)

    def control(self, action):
        subprocess.run([sys.executable, __file__, str(self.home), self.pg, action],
                       user="postgres", group="postgres", extra_groups=[], cwd=self.home,
                       env={"TMPDIR": str(self.home), "HOME": str(self.home), "PATH": "/run/current-system/sw/bin"},
                       check=True, timeout=90)

    def route(self, writer):
        stage = self.service.with_suffix(".new")
        stage.write_text(f"[paired]\nhost={self.home}/{writer}-socket\nport=5432\nuser=postgres\ndbname=postgres\n")
        stage.replace(self.service)

    def replace(self, ledger):
        # The fixture has one controller, worker and gateway. All have
        # stopped after commitment and before any publication.
        for port in (20070, 20090):
            with socket.socket() as probe:
                assert probe.connect_ex(("127.0.0.1", port)) != 0
        if self.sqlite:
            database = ledger.database
            successor = self.work / "replacement"
            retired = self.work / "retired"
            retired.mkdir()
            with closing(sqlite3.connect(database.as_uri() + "?mode=ro", uri=True)) as old, \
                    closing(sqlite3.connect(successor)) as new:
                old.backup(new)
                assert new.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
            for suffix in ("", "-wal", "-shm", "-journal"):
                path = database.with_name(database.name + suffix)
                if path.exists():
                    path.rename(retired / path.name)
            assert not database.exists()
            self.saved = {p: sha256(p.read_bytes()).digest() for p in retired.iterdir()}
            successor.rename(database)
            assert not database.samefile(retired / database.name)
        else:
            self.control("replace")
            self.route(pg.NEW)
        self.check()

    def check(self):
        if self.sqlite:
            assert all(sha256(p.read_bytes()).digest() == original for p, original in self.saved.items())
        else:
            self.control("check")


if __name__ == "__main__":
    root, binaries, operation = sys.argv[1:]
    postgres({"root": root, "pg": binaries}, operation)
