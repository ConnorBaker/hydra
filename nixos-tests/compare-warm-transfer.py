"""Compare two successful warm-transfer VM tests. HTTP measurements require both complete build logs."""

import argparse
import hashlib
import json
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON field")
    return result


def canonical(value):
    return json.dumps(value, sort_keys=True, allow_nan=False)


def controls(path, locality):
    raw = path.read_bytes()
    data = json.loads(raw, object_pairs_hook=unique)
    require(type(data["version"]) is int and data["version"] == 1 and
            data.pop("locality") is locality, f"{path}: wrong version or arm")
    require(data.pop("phaseAdvice") == ("changed" if locality else None), f"{path}: wrong advice")
    selected = data.pop("selected")
    require(all(type(data[k]) is str and data[k] for k in
                ("drv", "input", "output", "scheduler", "image", "evaluator")), f"{path}: missing identifier")
    require(len(data["sources"]) == 3 and all(s["source"] and s["evaluationArgs"] for s in data["sources"])
            and data["selection"] == {"name": ["ci", "job"], "output": "out"}, f"{path}: unexpected job")
    drv, text = data["drv"], data["input"]
    require(data["gaps"] == [sorted([drv, text]), [drv]] and
            set(data["sizes"]) == {drv, text} < data["closure"].keys() and
            all(url.startswith("nar/") for url in data["closure"].values()) and
            all(type(n) is int and n > 0 for n in data["sizes"].values()), f"{path}: wrong inventory")
    require(data["outputSha256"] == hashlib.sha256(b"reuse\n").hexdigest(), f"{path}: wrong output")
    offers = data["offers"]
    workers = ["hydra-worker-a", "hydra-worker-b"]
    require([o["worker"] for o in offers] == workers, f"{path}: wrong offer order")
    resources = data["resources"]
    require(sorted(r["name"] for r in resources) == sorted([*workers, "eval", "eval2"]) and
            all(r["limit"] == "1" and r["held"] == "0" for r in resources), f"{path}: capacity")
    winner = offers[int(locality)]
    require(selected == {
        "request": str(2**63 + 2), "generation": "0", "kind": "realization",
        "machine": winner["worker"], "alternative": winner["id"], "operation": winner["operation"],
        "charges": [str(int(r["name"] == winner["worker"])) for r in resources],
    }, f"{path}: unexpected decision")
    header = {"version": 1, "locality": locality, "drv": drv, "transferSha256": hashlib.sha256(raw).hexdigest()}
    missing = sum(data["sizes"][p] for p in data["gaps"][int(locality)])
    return data, header, {"selected": selected, "missingNarSize": missing}


def measurements(path, header):
    marker = b"HYDRA_WARM_COMPARISON "
    with path.open("rb") as stream:
        hits = [line.partition(marker)[2] for line in stream if marker in line]
    require(len(hits) == 1, f"{path}: expected one comparison record")
    report = json.loads(hits[0], object_pairs_hook=unique)
    require(canonical({k: report.pop(k) for k in header}) == canonical(header), f"{path}: mismatched record")
    kinds = ("archive", "metadata", "failed")
    fields = {k + m for k in kinds for m in ("Bytes", "Responses")}
    require(set(report) == {"initial", "planning", "execution"}, f"{path}: unexpected phases")
    for pair in report.values():
        require(type(pair) is list and len(pair) == 2, f"{path}: expected both workers")
        for row in pair:
            require(set(row) == fields and all(type(n) is int and n >= 0 for n in row.values()),
                    f"{path}: invalid counts")
            for k in kinds:
                require(row[k + "Responses"] or not row[k + "Bytes"], f"{path}: bytes without response")
    require(all(r["archiveResponses"] >= 2 and r["archiveBytes"] for r in report["initial"]) and
            report["initial"][1]["failedResponses"], f"{path}: missing initial control")
    for probe in report["planning"]:
        require((not probe["archiveResponses"] and probe["metadataBytes"]) if header["locality"]
                else not any(probe.values()), f"{path}: unexpected probe")
    winner = int(header["locality"])
    active = report["execution"][winner]
    require(active["archiveResponses"] >= 2 - winner and active["archiveBytes"] and
            not any(report["execution"][1 - winner].values()),
            f"{path}: inconsistent archive transfer")
    # Compare only job three. The earlier withheld archive is a separate control.
    third = [*report["planning"], *report["execution"]]
    report["third"] = {k: sum(row[k] for row in third) for k in fields}
    report["third"]["totalBytes"] = sum(report["third"][k + "Bytes"] for k in kinds)
    return report


def compare(reference, locality, logs=None):
    plain, first, a = controls(reference, False)
    local, second, b = controls(locality, True)
    fields = {"version", "sources", "selection", "scheduler", "evaluator", "image", "offers",
              "resources", "drv", "input", "output", "outputSha256", "sizes", "closure", "gaps"}
    require(set(plain) == set(local) == fields, "incomplete or unknown comparison controls")
    for field in sorted(fields):
        require(canonical(plain[field]) == canonical(local[field]), f"mismatched {field}")
    result = {"drv": plain["drv"], "output": plain["output"], "reference": a, "locality": b}
    if logs is not None:
        a["http"], b["http"] = (measurements(path, header) for path, header in zip(logs, [first, second], strict=True))
        result["thirdLocalityMinusReference"] = {
            k: v - a["http"]["third"][k] for k, v in b["http"]["third"].items()
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("locality", type=Path)
    parser.add_argument("--logs", type=Path, nargs=2, metavar=("REFERENCE_LOG", "LOCALITY_LOG"))
    args = parser.parse_args()
    print(json.dumps(compare(args.reference, args.locality, args.logs), indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError, AttributeError) as error:
        raise SystemExit(f"Cannot compare: {error}") from error
