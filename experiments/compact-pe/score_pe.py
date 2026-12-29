#!/usr/bin/env python3
"""Reproduce the archived five-field asymptotic scores from a legacy circuit report."""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path

Rate = tuple[int, int]


def rate(obj: dict, label: str) -> Rate:
    d, e = obj.get("d"), obj.get("e")
    if type(d) is not int or type(e) is not int or d < 0 or e < 0:
        raise ValueError(f"missing or invalid work order for {label}")
    return d, e


def pack(rates: list[Rate]) -> int:
    """Pack five 10-bit fields exactly into a NanoClimb binary64 score."""
    if len(rates) != 5:
        raise ValueError("expected five orders")
    value = 0
    for d, e in rates:
        if not (0 <= d < 64 and 0 <= e < 16):
            raise ValueError(f"order {(d, e)} is outside the exact packing range")
        value = 1024 * value + 16 * d + e
    return value


def score(report: dict, *, problem: str, order: list[str]) -> dict:
    if len(order) != 5 or len(set(order)) != 5 or order[-1] != "uniqueComponent":
        raise ValueError("the archive uses four algorithms followed by uniqueComponent")
    if report.get("schema") != "sigaba-circuit-report/3" or report.get("errors") != []:
        raise ValueError("expected an error-free sigaba-circuit-report/3")
    declaration = report.get("submission", {})
    if declaration.get("problem") != problem or not declaration.get("theorem"):
        raise ValueError(f"expected a submission for {problem}")
    work = {}
    for algorithm in report["algorithms"]:
        name = algorithm["name"]
        if name in work:
            raise ValueError(f"duplicate algorithm {name}")
        work[name] = rate(algorithm["metrics"]["work"]["order"], name)
    if not set(order[:-1]) <= work.keys():
        raise ValueError("missing a ranked algorithm")

    # A report groups by Component name. Merge aliases by the definition hash, including
    # Components reached through subcircuits or used only by Sim. The direct 'uses' list
    # omits calls inside subcircuits. The orderAtUse field includes those calls.
    names: dict[str, set[str]] = {}
    hashes: dict[str, str] = {}
    costs: dict[str, Rate] = {}
    for component in report["components"]:
        name, key = component["name"], component["hash"]
        if not key or hashes.setdefault(name, key) != key:
            raise ValueError(f"missing or inconsistent Component identity for {name}")
        names.setdefault(key, set()).add(name)
        if not component["implementations"]:
            raise ValueError(f"no implementation of {name}")
        for impl in component["implementations"]:
            cost = rate(impl["orderAtUse"], name)
            costs[key] = max(costs.get(key, cost), cost)
    if not costs:
        raise ValueError("no Component costs in the report")

    # Keep the entire formal sum. For a fixed circuit, the asymptotic order
    # of this finite sum of nonnegative costs is its leading order.
    terms = Counter(costs.values())
    rates = [work[name] for name in order[:-1]] + [max(terms)]
    return {
        "submission": declaration["theorem"],
        "problem": problem,
        "score": pack(rates),
        "order": order,
        "rates": [list(r) for r in rates],
        "uniqueIRCount": len(costs),
        "uniqueIRSum": [{"d": d, "e": e, "count": terms[d, e]}
                        for d, e in sorted(terms, reverse=True)],
        "uniqueComponents": [{"hash": key, "names": sorted(names[key]), "rate": list(costs[key])}
                      for key in sorted(costs)],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--problem", required=True)
    parser.add_argument("--order", required=True)
    args = parser.parse_args()
    try:
        result = score(json.loads(args.report.read_bytes()), problem=args.problem,
                       order=args.order.split(","))
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
