"""Check a SQLite shell's batch transaction semantics with Hydra's client options."""

from pathlib import Path
import subprocess
import sys
import tempfile


def check(sqlite, directory, mode):
    database = directory / f"{mode}.sqlite"

    def run(sql, *, create=False):
        # Match Hydra.Completion.SQLiteHistory.query, including the initial PRAGMAs.
        args = [sqlite, "-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
                "-cmd", ".timeout 5000"]
        if not create:
            args.append("-ifexists")
        args.extend(["--", database])
        batch = "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;\n" + sql
        if mode == "argv":
            args.append(batch)
        return subprocess.run(args, input=batch if mode == "stdin" else None,
                              text=True, capture_output=True, timeout=10)

    def expect(sql, expected, *, create=False):
        reply = run(sql, create=create)
        if reply.returncode or reply.stderr.strip() or reply.stdout.strip() != expected:
            raise RuntimeError(f"{mode} expected {expected!r}, got {reply!r}")

    expect("CREATE TABLE claims (id TEXT PRIMARY KEY) STRICT;", "", create=True)
    read = "SELECT id FROM claims ORDER BY id;"
    expect("BEGIN IMMEDIATE; INSERT INTO claims VALUES ('kept'); COMMIT;", "")
    expect(read, "kept")

    # Keep the transaction on one line. Splitting statements across stdin
    # lines can mask a shell that continues to COMMIT after an error.
    failed = run("BEGIN IMMEDIATE; INSERT INTO claims VALUES ('partial'); "
                 "SELECT 'acquired'; INSERT INTO claims VALUES ('kept'); COMMIT;")
    if (failed.returncode <= 0 or "UNIQUE constraint failed" not in failed.stderr
            or failed.stdout.strip() != "acquired"):
        raise RuntimeError(f"{mode} expected a duplicate key after the first insert, got {failed!r}")
    # A nonzero status alone cannot establish that the earlier insert rolled back.
    expect(read, "kept")


def main(sqlite):
    failures = []
    with tempfile.TemporaryDirectory(prefix="hydra-sqlite-") as root:
        for mode in ("argv", "stdin"):
            try:
                check(sqlite, Path(root), mode)
            except (OSError, RuntimeError, subprocess.TimeoutExpired) as error:
                failures.append(str(error))
    if failures:
        raise SystemExit("\n".join(failures))
    print("SQLite commit and rollback verified for argv and single-line stdin batches")


if __name__ == "__main__":
    if len(sys.argv) != 2 or not Path(sys.argv[1]).is_absolute():
        raise SystemExit("usage: SQLiteTransactions.py /absolute/path/to/sqlite3")
    main(sys.argv[1])
