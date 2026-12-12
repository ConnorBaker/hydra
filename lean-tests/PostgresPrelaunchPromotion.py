"""Recover both journal admission decisions on a synchronously replicated writer."""

import os
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path
from types import SimpleNamespace


def run(pg, lean, driver, pg_bin, drop_reply, root):
    spec = {"pg": pg_bin, "root": root}
    old, new = pg.OLD, pg.NEW
    psql = Path(pg_bin) / "psql"

    def journal(node, phase, client=psql):
        env = dict(os.environ, PGHOST=str(root / f"{node}-socket"), PGPORT="5432",
                   PGDATABASE="postgres", PGUSER=pg.ROLE, PGCONNECT_TIMEOUT="5",
                   PGOPTIONS="-c default_transaction_isolation=serializable -c synchronous_commit=off")
        subprocess.run([lean, "-DwarningAsError=true", "--run", driver, phase, client],
                       env=env, check=True, timeout=40)

    def history(node):
        return pg.query(spec, node, """
            SELECT invocation, number, encode(source, 'hex'), next_ordinal,
                   prelaunch, COALESCE(encode(outcome, 'hex'), '-')
            FROM hydra_evaluation_journal.attempts ORDER BY invocation, number
        """)

    try:
        pg.setup_primary(spec)
        pg.sql(spec, old, f"GRANT CREATE ON DATABASE postgres TO {pg.ROLE}")
        pg.setup_standby(spec)
        journal(old, "seed")
        seeded = history(old)
        initial = pg.query(spec, old, "SELECT pg_current_wal_flush_lsn()")
        pg.wait_for("initial journal replicated", lambda: pg.query(spec, new,
                    f"SELECT pg_last_wal_replay_lsn() >= '{initial}'::pg_lsn") == "t")
        assert history(new) == seeded

        # Pause replay while both replies are dropped. The standby can
        # receive the protected WAL before either decision becomes visible.
        pg.sql(spec, new, "SELECT pg_wal_replay_pause()")
        pg.wait_for("paused replay", lambda: pg.query(spec, new,
                    "SELECT pg_get_wal_replay_pause_state()") == "paused")
        journal(old, "lose-reply", drop_reply)
        expected = history(old)
        # This fixture controls every writer. Both journal clients have exited.
        cutoff = pg.query(spec, old, "SELECT pg_current_wal_flush_lsn()")
        pg.install_fence({**spec, "fence_position": pg.lsn(cutoff)})
        pg.wait_for("received but unapplied journal decisions", lambda: pg.query(spec, new, f"""
            SELECT pg_last_wal_receive_lsn() >= '{cutoff}'::pg_lsn
               AND pg_last_wal_replay_lsn() < '{cutoff}'::pg_lsn
        """) == "t")
        assert len(expected.splitlines()) == len(seeded.splitlines()) + 2
        assert history(new) == seeded
        pg.pg(spec, "pg_ctl", "-D", root / old, "-w", "-m", "immediate", "stop")
        assert pg.sql(spec, old, "SELECT 1", check=False).returncode != 0

        pg.sql(spec, new, "SELECT pg_wal_replay_resume()")
        pg.wait_for("applied journal decisions", lambda: pg.query(spec, new,
                    f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn") == "t")
        assert history(new) == expected
        assert pg.query(spec, new, "SELECT pg_promote(true, 10)") == "t"
        assert pg.query(spec, new, "SELECT pg_is_in_recovery()") == "f"
        journal(new, "recover")

        # A cached endpoint remains unusable by the journal role after restart.
        pg.pg(spec, "pg_ctl", "-D", root / old, "-w", "-l", root / f"{old}.log", "start")
        assert pg.query(spec, old, "SELECT 1") == "1"
        refused = pg.sql(spec, old, "SELECT hydra_evaluation_journal.begin_attempt(9, 9, '')",
                         pg.ROLE, check=False)
        assert refused.returncode != 0 and "pg_hba.conf rejects connection" in refused.stderr
        print("Both lost journal replies recovered after promotion. The old writer rejected the journal role.")
    except BaseException:
        pg.print_logs(root)
        raise
    finally:
        pg.stop_servers(spec)


if __name__ == "__main__":
    fixture, lean, driver, pg_bin, drop_reply = sys.argv[1:]
    with tempfile.TemporaryDirectory(prefix="pgj-", dir=os.environ["TMPDIR"]) as work:
        run(SimpleNamespace(**runpy.run_path(fixture)), lean, driver, pg_bin, drop_reply, Path(work).resolve())
