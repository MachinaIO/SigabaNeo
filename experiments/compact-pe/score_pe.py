#!/usr/bin/env python3
"""Score a GrowingBranchingPE submission report in the order used by NanoClimb.

Run on the JSON from `sigaba graph report --submission ...`. The report supplies
the work of each algorithm, including its loops and glue, and the cost of each
implementation at its largest use. Compare rates as (polynomial, logarithmic)
exponents. This tool gives no proof verdict.
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path

PROBLEM = "AdvancedCryptography.PE.BranchingProgram.Growing.GrowingBranchingPE"
PRIORITY = ("enc", "dec", "keyGen", "setup", "uniqueIR")
Rate = tuple[int, int]


def rate(obj: dict, label: str) -> Rate:
    d, e = obj.get("d"), obj.get("e")
    if type(d) is not int or type(e) is not int or d < 0 or e < 0:
        raise ValueError(f"missing or invalid work order for {label}")
    return d, e


def pack(rates: list[Rate]) -> int:
    """Pack five 10-bit fields exactly into a NanoClimb binary64 score."""
    if len(rates) != len(PRIORITY):
        raise ValueError("expected five orders")
    value = 0
    for d, e in rates:
        if not (0 <= d < 64 and 0 <= e < 16):
            raise ValueError(f"order {(d, e)} is outside the exact packing range")
        value = 1024 * value + 16 * d + e
    return value


def score(report: dict) -> dict:
    if report.get("schema") != "sigaba-graph-report/3" or report.get("errors") != []:
        raise ValueError("expected an error-free sigaba-graph-report/3")
    declaration = report.get("submission", {})
    if declaration.get("problem") != PROBLEM or not declaration.get("theorem"):
        raise ValueError("expected a submission for GrowingBranchingPE")
    work = {}
    for algorithm in report["algorithms"]:
        name = algorithm["name"]
        if name in work:
            raise ValueError(f"duplicate algorithm {name}")
        work[name] = rate(algorithm["metrics"]["work"]["order"], name)
    if not {*PRIORITY[:-1], "Sim"} <= work.keys():
        raise ValueError("missing a PE algorithm or the simulator")

    # A report groups by IR name. Merge aliases by the definition hash, including
    # IRs reached through subgraphs or used only by Sim. The direct 'uses' list
    # omits calls inside subgraphs. The orderAtUse field includes those calls.
    names: dict[str, set[str]] = {}
    hashes: dict[str, str] = {}
    costs: dict[str, Rate] = {}
    for ir in report["irs"]:
        name, key = ir["name"], ir["hash"]
        if not key or hashes.setdefault(name, key) != key:
            raise ValueError(f"missing or inconsistent IR identity for {name}")
        names.setdefault(key, set()).add(name)
        if not ir["implementations"]:
            raise ValueError(f"no implementation of {name}")
        for impl in ir["implementations"]:
            cost = rate(impl["orderAtUse"], name)
            costs[key] = max(costs.get(key, cost), cost)
    if not costs:
        raise ValueError("no IR costs in the report")

    # Keep the entire formal sum. For a fixed graph, the asymptotic order
    # of this finite sum of nonnegative costs is its leading order.
    terms = Counter(costs.values())
    rates = [work[name] for name in PRIORITY[:-1]] + [max(terms)]
    return {
        "submission": declaration["theorem"],
        "problem": PROBLEM,
        "score": pack(rates),
        "order": list(PRIORITY),
        "rates": [list(r) for r in rates],
        "uniqueIRCount": len(costs),
        "uniqueIRSum": [{"d": d, "e": e, "count": terms[d, e]}
                        for d, e in sorted(terms, reverse=True)],
        "uniqueIRs": [{"hash": key, "names": sorted(names[key]), "rate": list(costs[key])}
                      for key in sorted(costs)],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    try:
        result = score(json.loads(args.report.read_bytes()))
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
