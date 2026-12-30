"""Choose exact Sigaba costs and give each observed vector a stable NanoClimb label."""

import argparse
from contextlib import closing
import json
import sqlite3
from pathlib import Path

from sigaba_circuit import asymptotic_key, costs_before, parse_order, score as submitted_score
from sigaba_project import lean_name, module_name


class Once(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest) is not None:
            raise argparse.ArgumentError(self, "specify this option only once")
        setattr(namespace, self.dest, values)


def add_objective(parser):
    parser.add_argument("--problem", required=True, action=Once, help="fully qualified DSL problem")
    parser.add_argument("--order", required=True, action=Once,
                        help="comma-separated algorithm names in priority order")


def objective(args):
    return dict(problem=lean_name(args.problem), order=parse_order(args.order))


def probe(module, submission, objective):
    if set(objective) != {"problem", "order"}:
        raise ValueError("unexpected scoring objective, start a new run")
    names = json.dumps(objective["order"], ensure_ascii=False)
    return (f"import {module_name(module)}\nimport SigabaNeoStd.Circuit.ExactReport\n"
            "set_option maxRecDepth 12000 in\nset_option maxHeartbeats 4000000 in\n"
            f"#nand_cost {lean_name(submission)} only {names}\n")


def _order_key(values, parameters):
    if not isinstance(values, (list, tuple)) or not values:
        raise ValueError("expected a nonempty cost vector")
    return tuple(asymptotic_key(x, parameters) for x in values)


def rank(cache: Path, values: list | tuple, parameters: dict | None = None) -> float:
    """Assign an immutable label in the exact order of the observed vectors."""
    # SQLite sees only a canonical encoding. Comparisons use arbitrary-precision
    # integers and Fractions, including during insertion between existing rows.
    key = json.dumps(values, separators=(",", ":"), sort_keys=True)
    keys = {key: _order_key(values, parameters)}
    scope = json.dumps([len(values), parameters], separators=(",", ":"), sort_keys=True)

    def decode(text):
        if text not in keys:
            keys[text] = _order_key(json.loads(text), parameters)
        return keys[text]

    def compare(left, right):
        a, b = decode(left), decode(right)
        return (a > b) - (a < b)

    path = cache / "ranks.sqlite3"
    initial = not (cache / "task.json").exists()
    try:
        uri = path.resolve().as_uri() + ("?mode=rwc" if initial else "?mode=rw")
        with closing(sqlite3.connect(uri, uri=True, timeout=30)) as db, db:
            db.create_collation("nand_order", compare)
            db.execute("BEGIN IMMEDIATE")
            if initial:
                db.execute("CREATE TABLE IF NOT EXISTS ranks ("
                           "key TEXT COLLATE nand_order PRIMARY KEY, label REAL UNIQUE)")
                db.execute("CREATE TABLE IF NOT EXISTS scope (id INTEGER PRIMARY KEY, parameters TEXT)")
                db.execute("INSERT OR IGNORE INTO scope VALUES (1, ?)", (scope,))
            if db.execute("SELECT parameters FROM scope WHERE id=1").fetchone() != (scope,):
                raise ValueError("changed public parameters or algorithm count in score registry")
            row = db.execute("SELECT label FROM ranks WHERE key=?", (key,)).fetchone()
            if row:
                return row[0]
            lo = db.execute("SELECT label,key FROM ranks WHERE key<? ORDER BY key DESC LIMIT 1", (key,)).fetchone()
            hi = db.execute("SELECT label,key FROM ranks WHERE key>? ORDER BY key LIMIT 1", (key,)).fetchone()
            if not lo and not hi and not initial:
                raise ValueError("empty score registry")
            # A lexicographic sort only proposes neighbors. Admit the candidate
            # when the first differing order proves each adjacent comparison.
            if ((lo and not costs_before(decode(lo[1]), keys[key]))
                    or (hi and not costs_before(keys[key], decode(hi[1])))):
                raise ValueError("inconclusive comparison of named powers at the same order")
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


def score(report, *, problem, order, cache):
    result = submitted_score(report, order)
    if result["problem"] != problem:
        raise ValueError(f"expected a submission for {problem}")
    return dict(result, score=rank(cache, result["values"], result.get("parameters")))
