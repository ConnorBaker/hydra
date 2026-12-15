#!/usr/bin/env python3
"""Compare four JSONL streams of the same scope for one release revision.

Exit 0 means complete runs agree on segmented names, jobs and diagnostic
statuses. Exit 1 indicates contradictory observations or malformed input.
Exit 2 means coverage remains unknown. Diagnostic wording, report order
and warning attachments are separate observations. Never infer attachments
from stderr. Difference records cite one-based lines in the original files.
"""

import argparse
import hashlib
import json
import math
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path


RUNS = ("1-iets", "2-nix-eval-jobs", "3-nix-eval-jobs", "4-iets")
JOBS = (("hello", "x86_64-linux"), ("coreutils", "x86_64-linux"),
        ("ivm", "x86_64-linux"), ("tarball",))
FAILURE = ("AAAAAASomeThingsFailToEvaluate",)


def unique_fields(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON object member")
    return result


def invalid_constant(value):
    raise ValueError(f"invalid JSON constant {value}")


def decode(data):
    result = json.loads(data.decode("utf-8"), object_pairs_hook=unique_fields,
                        parse_constant=invalid_constant)
    # Python accepts unpaired escaped surrogates, which are not Unicode scalars.
    if b"\\u" in data:
        json.dumps(result, ensure_ascii=False).encode("utf-8")
    return result


def strings(value):
    return isinstance(value, list) and all(isinstance(s, str) for s in value)


def store_path(value):
    return isinstance(value, str) and value.startswith("/nix/store/")


@dataclass(slots=True)
class Report:
    line: int
    system: str | None
    drv: str | None
    outputs: dict | None
    fatal: bool | None
    error: str | None
    warnings: list[str] | None


def parse(data, line):
    row = decode(data)
    if not isinstance(row, dict) or not strings(row.get("attrPath")) or not row["attrPath"]:
        raise ValueError("invalid attrPath")
    if "warnings" in row and not strings(row["warnings"]):
        raise ValueError("invalid warnings")
    if "system" in row and not isinstance(row["system"], str):
        raise ValueError("invalid system")
    if "error" in row:
        if (not isinstance(row["error"], str) or not isinstance(row.get("fatal"), bool)
                or "drvPath" in row or "outputs" in row):
            raise ValueError("invalid diagnostic")
    else:
        if ("fatal" in row or "system" not in row
                or not store_path(row.get("drvPath")) or not row["drvPath"].endswith(".drv")
                or not isinstance(row.get("outputs"), dict) or not row["outputs"]
                or any(v is not None and not store_path(v) for v in row["outputs"].values())):
            raise ValueError("invalid job")
    return tuple(row["attrPath"]), Report(
        line, row.get("system"), row.get("drvPath"), row.get("outputs"),
        row.get("fatal"), row.get("error"), row.get("warnings"))


def add_windows(visibility, samples, end, elapsed):
    """A row's byte count includes its newline. Unobserved crossings stay null."""
    if (not isinstance(samples, list) or type(elapsed) not in (int, float)
            or not 0 <= elapsed < math.inf):
        return
    # The lower bound starts at the previous size read. Adjacent windows
    # can overlap, but two intervening reads cannot run concurrently.
    previous = low = high = prior_high = 0
    for sample in samples:
        if not isinstance(sample, list) or len(sample) != 3:
            return
        size, lower, upper = sample
        if not (type(size) is int and previous < size <= end and type(lower) in (int, float)
                and type(upper) in (int, float) and low <= lower <= upper <= elapsed and high <= upper
                and prior_high <= lower):
            return
        previous, low, prior_high, high = size, lower, high, upper
    for observation in visibility.values():
        if observation is not None:
            observation["sizeWindowSeconds"] = next(
                ([lo, hi] for size, lo, hi in samples if size >= observation["endBytes"]), None)


def read_run(directory, log, targets=()):
    name = directory.name
    counts = Counter()
    systems = Counter()
    rows = {}
    digest = hashlib.sha256()
    complete = False
    revision = None
    scope = None
    samples = elapsed = None
    visibility = {"firstKnownOut": None, "hello": None, "firstSelectedOut": None}
    end = 0
    try:
        status = decode((directory / "status.json").read_bytes())
        if (not isinstance(status, dict) or status.get("provider") != name.split("-", 1)[1]
                or not isinstance(status.get("complete"), bool)
                or not isinstance(status.get("revision"), str) or not status["revision"]
                or "exit" not in status or (status["exit"] is not None and type(status["exit"]) is not int)):
            raise ValueError("invalid status")
        if status.get("scope", "full") not in ("full", "controls"):
            raise ValueError("invalid scope")
        scope = status.get("scope", "full")
        revision = status["revision"]
        samples, elapsed = status.get("sizeWindows"), status.get("elapsed")
        complete = status["complete"] and status["exit"] == 0
    except FileNotFoundError:
        counts["missingStatus"] += 1
    except ValueError as e:
        log(run=name, issue=str(e))
        counts["malformed"] += 1

    path = directory / "reports.jsonl"
    if not path.exists():
        complete = False
        counts["missingStream"] += 1
    else:
        with path.open("rb") as stream:
            for n, data in enumerate(stream, 1):
                digest.update(data)
                end += len(data)
                counts["lines"] += 1
                try:
                    key, report = parse(data, n)
                except ValueError as e:
                    partial = (not complete and not data.endswith(b"\n")
                               and isinstance(e, (json.JSONDecodeError, UnicodeDecodeError)))
                    issue = "partialTail" if partial else "malformed"
                    counts[issue] += 1
                    log(run=name, line=n, issue=issue, detail=str(e))
                    continue
                if key in rows:
                    counts["duplicates"] += 1
                    log(run=name, attrPath=key, issue="duplicate", lines=[rows[key].line, n])
                    continue
                rows[key] = report
                if report.warnings is not None:
                    counts["warningFields"] += 1
                    counts["warnings"] += len(report.warnings)
                if report.error is None:
                    if data.endswith(b"\n") and report.system == "x86_64-linux" and report.outputs.get("out"):
                        for field, matches in (("firstKnownOut", True), ("hello", key == JOBS[0]),
                                               ("firstSelectedOut", key in targets)):
                            if matches and visibility[field] is None:
                                visibility[field] = dict(
                                    attrPath=list(key), line=n, endBytes=end,
                                    sha256=hashlib.sha256(data).hexdigest(),
                                    sizeWindowSeconds=None)
                    counts["jobs"] += 1
                    counts["outputs"] += len(report.outputs)
                    counts["nullOutputs"] += sum(v is None for v in report.outputs.values())
                    systems[report.system] += 1
                else:
                    counts["diagnostics"] += 1
                    counts["fatal"] += report.fatal
                    if complete and report.fatal:
                        log(run=name, line=n, issue="fatal diagnostic in completed run")
                        counts["failedControls"] += 1

    add_windows(visibility, samples, end, elapsed)
    if scope == "controls" and rows.keys() - {*JOBS, FAILURE}:
        log(run=name, issue="unexpected report outside control selection")
        counts["failedControls"] += 1
    if complete:
        for key in (*JOBS, FAILURE):
            if key not in rows or (rows[key].error is not None) != (key == FAILURE):
                log(run=name, attrPath=key, issue="missing or wrong control report")
                counts["failedControls"] += 1
    invalid = bool(counts["malformed"] or counts["duplicates"] or counts["failedControls"])
    selected = visibility["firstSelectedOut"]
    if selected is not None:
        # Report-file availability and wrapper wait use one monotonic clock.
        # A partial stream can witness a row without witnessing completion.
        crossing = selected["sizeWindowSeconds"] if complete and not invalid else None
        selected["remainingRunSeconds"] = (
            [elapsed - crossing[1], elapsed - crossing[0]] if crossing is not None else None)
    return rows, dict(revision=revision, complete=complete, invalid=invalid, keys=len(rows),
                      scope=scope, visibility=visibility,
                      counts=counts, systems=systems, sha256=digest.hexdigest() if path.exists() else None)


def compare(left, right, runs, log):
    a, sa = runs[left]
    b, sb = runs[right]
    counts = Counter()
    mismatch = False
    for key in sorted(a.keys() | b.keys()):
        x, y = a.get(key), b.get(key)
        fields = []
        if x is None or y is None:
            missing = sa if x is None else sb
            # A missing observation is evidence of a difference only in a complete stream.
            known = missing["complete"] and not missing["invalid"]
            mismatch |= known
            fields.append("missing" if known else "unobserved")
            counts["rightOnly" if x is None else "leftOnly"] += 1
        else:
            counts["common"] += 1
            counts["samePosition"] += x.line == y.line
            if x.system != y.system:
                fields.append("system")
            if (x.error is None) != (y.error is None):
                fields.append("kind")
            elif x.error is None:
                if x.drv != y.drv:
                    fields.append("drvPath")
                if x.outputs != y.outputs:
                    fields.append("outputs")
                    if x.outputs.keys() != y.outputs.keys():
                        fields.append("outputNames")
                counts["matchingJobs"] += not fields
            elif x.fatal != y.fatal:
                fields.append("fatal")
            else:
                counts["matchingDiagnosticStatuses"] += not fields
            mismatch |= bool(fields)
            if x.error is not None and y.error is not None and x.error != y.error:
                fields.append("diagnosticText")
            if x.warnings != y.warnings:
                fields.append("warnings")
        if fields:
            counts.update(fields)
            log(pair=[left, right], attrPath=key, fields=fields,
                lines=[x.line if x else None, y.line if y else None])
    return dict(pair=[left, right], counts=counts, mismatch=mismatch)


def revision_changes(earlier, current, revision, scope):
    # Within each release all four streams agreed on these fields. Reopen
    # only one stream and check that it is the one previously compared.
    previous = decode((earlier / "comparison/summary.json").read_bytes())
    if not previous["agrees"] or previous.get("scope", "full") != scope:
        return None
    name = RUNS[0]
    before, info = read_run(earlier / name, lambda **entry: None)
    recorded = previous["runs"][name]
    if (info["sha256"] != recorded["sha256"] or info["revision"] != recorded["revision"]
            or info["scope"] != scope or not info["complete"] or info["invalid"]
            or info["revision"] == revision):
        return None
    changes = []
    for key in sorted(before.keys() | current.keys()):
        old, new = before.get(key), current.get(key)
        if old is None or new is None:
            changes.append(dict(attrPath=key, fields=["added" if old is None else "removed"]))
            continue
        fields = []
        for field, a, b in (("system", old.system, new.system), ("fatal", old.fatal, new.fatal),
                            ("drvPath", old.drv, new.drv), ("outputs", old.outputs, new.outputs)):
            if a != b:
                fields.append(field)
        if fields:
            change = dict(attrPath=key, fields=fields, lines=[old.line, new.line])
            if "outputs" in fields:
                a, b = old.outputs or {}, new.outputs or {}
                change["outputNames"] = sorted(k for k in a.keys() | b.keys()
                                               if k not in a or k not in b or a[k] != b[k])
            changes.append(change)
    return dict(earlier=info["revision"], later=revision, run=name,
                common=len(before.keys() & current.keys()), changes=changes)


def main(directory, earlier=None, release_jobs=()):
    targets = {(job, "x86_64-linux") for job in release_jobs}
    output = directory / "comparison"
    output.mkdir(exist_ok=True)
    with (output / "differences.jsonl").open("w") as stream:
        def log(**entry):
            print(json.dumps(entry), file=stream)

        runs = {name: read_run(directory / name, log, targets) for name in RUNS}
        summaries = {name: info for name, (_, info) in runs.items()}
        revisions = {s["revision"] for s in summaries.values()} - {None}
        scopes = {s["scope"] for s in summaries.values()} - {None}
        pairs = []
        if len(revisions) > 1:
            log(issue="mixed revisions")
        elif len(scopes) > 1:
            log(issue="mixed scopes")
        else:
            pairs = [compare(a, b, runs, log) for a, b in combinations(RUNS, 2)]

    invalid = len(revisions) > 1 or len(scopes) > 1 or any(s["invalid"] for s in summaries.values())
    incomplete = any(not s["complete"] for s in summaries.values())
    mismatch = any(pair["mismatch"] for pair in pairs)
    code = 1 if invalid or mismatch else 2 if incomplete else 0
    scope = next(iter(scopes)) if len(scopes) == 1 else None
    result = dict(scope=scope, releaseTargets=sorted(targets), runs=summaries, pairs=pairs,
                  invalid=invalid, incomplete=incomplete,
                  mismatch=mismatch, agrees=code == 0, exit=code)
    if earlier and code == 0:
        result["revisionChanges"] = revision_changes(earlier, runs[RUNS[0]][0], summaries[RUNS[0]]["revision"], scope)
    (output / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    return code


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--earlier", type=Path, help="previously compared release directory")
    parser.add_argument("--release-job", action="append", default=[],
                        help="track the first concrete out among these x86_64-linux package names")
    args = parser.parse_args()
    raise SystemExit(main(args.directory, args.earlier, args.release_job))
