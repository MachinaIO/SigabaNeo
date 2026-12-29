"""Choose exact Sigaba costs and give each observed vector a stable NanoClimb label."""

import argparse
from contextlib import closing
import json
import sqlite3
from pathlib import Path

from sigaba_project import lean_name, module_name


class Once(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest) is not None:
            raise argparse.ArgumentError(self, "specify this option only once")
        setattr(namespace, self.dest, values)


def add_objective(parser):
    parser.add_argument("--problem", required=True, action=Once, help="fully qualified DSL problem")
    parser.add_argument("--order", required=True, action=Once,
                        help="comma-separated algorithm names in priority order, optionally including "
                             "gateKinds (NAND) or uniqueComponent (registry steps)")
    parser.add_argument("--kappa", required=True, action=Once, type=int,
                        help="positive index for comparing exact cost functions")


def objective(args):
    order = [x.strip() for x in args.order.split(",")]
    if len(order) != len(set(order)) or any(not x or ":" in x or not x.isprintable() for x in order):
        raise ValueError("--order expects distinct algorithm names or metrics")
    if args.kappa <= 0:
        raise ValueError("--kappa must be positive")
    return dict(problem=lean_name(args.problem), order=order, kappa=args.kappa)


def probe(module, submission, objective):
    names = json.dumps(objective["order"], ensure_ascii=False)
    return (f"import {module_name(module)}\nimport SigabaNeoStd.Circuit.ExactReport\n"
            "set_option maxRecDepth 12000 in\nset_option maxHeartbeats 4000000 in\n"
            f"#submission_cost {lean_name(submission)} at {int(objective['kappa'])} only {names}\n")


def rank(cache: Path, values: list[int]) -> float:
    """Assign immutable ordered labels. A binary64 cannot pack arbitrary integer tuples."""
    # Length-prefixed big-endian integers sort numerically, even beyond binary64 precision.
    key = bytearray()
    for x in values:
        if type(x) is not int or x < 0:
            raise ValueError("expected nonnegative integer step counts")
        n = (x.bit_length() + 7) // 8
        key.extend(n.to_bytes(4, "big"))
        key.extend(x.to_bytes(n, "big"))
    path = cache / "ranks.sqlite3"
    initial = not (cache / "task.json").exists()
    try:
        uri = path.resolve().as_uri() + ("?mode=rwc" if initial else "?mode=rw")
        with closing(sqlite3.connect(uri, uri=True, timeout=30)) as db, db:
            db.execute("BEGIN IMMEDIATE")
            if initial:
                db.execute("CREATE TABLE IF NOT EXISTS ranks (key BLOB PRIMARY KEY, label REAL UNIQUE)")
            row = db.execute("SELECT label FROM ranks WHERE key=?", (key,)).fetchone()
            if row:
                return row[0]
            lo = db.execute("SELECT label FROM ranks WHERE key<? ORDER BY key DESC LIMIT 1", (key,)).fetchone()
            hi = db.execute("SELECT label FROM ranks WHERE key>? ORDER BY key LIMIT 1", (key,)).fetchone()
            if not lo and not hi and not initial:
                raise ValueError("empty score registry")
            if lo and hi:
                label = (lo[0] + hi[0]) / 2
            elif lo:
                label = lo[0] + 2**20
            elif hi:
                label = hi[0] - 2**20
            else:
                label = 0.0
            # NanoClimb 0.4 requires an absolute improvement greater than 1e-9.
            if (lo and label <= lo[0] + 1e-9) or (hi and label >= hi[0] - 1e-9):
                raise ValueError("NanoClimb score precision exhausted between two labels")
            db.execute("INSERT INTO ranks VALUES (?,?)", (key, label))
            return label
    except sqlite3.Error as exc:
        raise ValueError(f"cannot access score registry: {exc}") from exc


def score(report, *, problem, order, kappa, cache):
    if report.get("schema") != "sigaba-exact-cost/1" or report.get("errors") != []:
        raise ValueError(f"expected a valid exact cost report, errors: {report.get('errors')}")
    if type(report.get("kappa")) is not int or report["kappa"] != kappa:
        raise ValueError(f"expected costs at kappa={kappa}")
    decl = report["submission"]
    if decl["problem"] != problem or not decl["theorem"]:
        raise ValueError(f"expected a submission for {problem}")
    metric = "gateKinds" if report.get("unit") == "NAND" else "uniqueComponent"
    costs = {}
    for row in report["algorithms"]:
        name = row["name"]
        if not name or name == metric or name in costs:
            raise ValueError(f"ambiguous algorithm name: {name!r}")
        costs[name] = row["work"]
    if metric in order:
        costs[metric] = report[metric]
    if missing := set(order) - costs.keys():
        raise ValueError(f"missing algorithms: {sorted(missing)}")
    values = [costs[name] for name in order]
    return dict(submission=decl["theorem"], problem=problem, order=order, kappa=kappa,
                values=values, score=rank(cache, values))
