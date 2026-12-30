"""`sigaba circuit`: reports, web pages, Component diffs and scores of implementation circuits.

The report is computed by Lean (`SigabaNeoStd.Circuit.Report`) from the implementation's Lean data;
this module only lays it out. It rebuilds Lean imports in the caller's Lake project with
`lake build` and executes Lean without the isolation of `sigaba verify`. It gives no proof verdict.
"""

from __future__ import annotations

import argparse
import difflib
from fractions import Fraction
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from sigaba_runtime import Failure

if hasattr(sys, "get_int_max_str_digits") and 0 < sys.get_int_max_str_digits() < 100_000:
    sys.set_int_max_str_digits(100_000)

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
METRICS = ("work", "latency", "componentSum")
PAPER_FIELDS = ("arguments", "draws", "equations", "outputs", "inputs")
SCHEMA = "sigaba-circuit-report/3"
EXACT_SCHEMA = "sigaba-exact-cost/1"
ASYMPTOTIC_SCHEMA = "sigaba-asymptotic-cost/1"
METRIC_LABELS = {"work": "W (work)", "latency": "L (latency)", "componentSum": "S (Component sum)"}


class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise Failure("usage", message)


def _project(path: Path | None) -> Path:
    start = (path or Path.cwd()).resolve()
    for d in (start, *start.parents):
        if (d / "lakefile.toml").is_file() or (d / "lakefile.lean").is_file():
            return d
    raise Failure("usage", f"no Lake project at or above {start}")


def generate(project: Path, module: str, implementation: str, timeout: float, *,
             submission: bool = False, exact: bool = False, step_index: int | None = None,
             defer_steps: bool = False, nand: bool = False, steps: bool = False) -> dict:
    """Ask Lean to resolve a circuit directly or from a closed submission theorem."""
    kind = "submission" if submission else "implementation"
    for value, what in ((module, "module"), (implementation, kind)):
        if not NAME.fullmatch(value):
            raise Failure("usage", f"expected a Lean name for --{what}")
    if step_index is not None and (not exact or type(step_index) is not int or step_index < 0):
        raise Failure("usage", "a source step index must be a nonnegative integer")
    if sum((nand, steps, defer_steps)) > 1:
        raise Failure("usage", "choose one cost mode")
    if (nand or steps or defer_steps) and not exact:
        raise Failure("usage", "cost modes require a cost report")
    if nand and not submission:
        raise Failure("usage", "--nand requires --submission")
    submitted = exact and submission and not (steps or defer_steps)
    if submitted and step_index is not None:
        raise Failure("usage", "NAND scoring requires a certified cost function")
    schema = ASYMPTOTIC_SCHEMA if submitted else EXACT_SCHEMA if exact else SCHEMA
    if defer_steps and step_index is None:
        raise Failure("usage", "--defer-steps requires a source step index")
    if shutil.which("lake") is None:
        raise Failure("environment", "lake is not on PATH")
    with tempfile.TemporaryDirectory(prefix="sigaba-circuit-") as tmp:
        script = Path(tmp) / "Report.lean"
        support = "ExactReport" if exact else ("SubmissionReport" if submission else "Report")
        if submitted:
            command = "#nand_cost"
        elif submission and steps:
            command = "#submission_steps"
        else:
            op = "terms" if defer_steps else "cost" if exact else "report"
            command = ("#submission_" if submission else "#circuit_") + op
        at = "" if step_index is None else f" at {step_index}"
        # Checking the definitional equality of a large reduced circuit consumes extra heartbeats.
        script.write_text(f"import {module}\nimport SigabaNeoStd.Circuit.{support}\n"
                          f"set_option maxRecDepth 12000 in\nset_option maxHeartbeats 4000000 in\n"
                          f"{command} {implementation}{at}\n")
        try:
            # Imports load compiled modules. A source edit must invalidate an old
            # document even if the caller omitted a separate development build.
            deadline = time.monotonic() + timeout
            build = subprocess.run(["lake", "build", "+" + module, "+SigabaNeoStd.Circuit." + support],
                                   cwd=project, capture_output=True, text=True, timeout=timeout)
            if build.returncode:
                detail = (build.stdout + build.stderr).strip()[-2000:]
                raise Failure("report", f"could not build the selected modules:\n{detail}")
            run = subprocess.run(["lake", "env", "lean", str(script)], cwd=project, text=True,
                                 capture_output=True, timeout=max(0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired as e:
            raise Failure("report", "timed out while generating the report") from e
    for line in reversed(run.stdout.splitlines() if run.returncode == 0 else []):
        if line.startswith("{"):
            try:
                report = json.loads(line)
            except ValueError:
                continue
            if isinstance(report, dict) and report.get("schema") == schema:
                if submission:
                    decl = report.get("submission", {})
                    if decl.get("theorem") != implementation or decl.get("module") != module:
                        raise Failure("report", "select the module declaring the submission theorem")
                if exact and not report.get("errors") and report.get("kappa") != step_index:
                    raise Failure("report", "unexpected index in exact cost report")
                if submitted and ("kappa" in report or report.get("unit") != "NAND"
                                  or report.get("backend") != "submitted"):
                    raise Failure("report", "expected the submitted NAND circuits")
                if exact and not submitted and report.get("unit") != "programSteps":
                    raise Failure("report", "expected source program steps")
                return report
    detail = (run.stderr or run.stdout).strip()[-2000:]
    raise Failure("report", f"Lean did not produce a report:\n{detail}")


# ---------------------------------------------------------------------- exact work


def _formula(expr: dict) -> str | int:
    """Pretty-print the Lean expression, folding literal additions and products."""
    op = expr["k"]
    if op == "const":
        return expr["n"]
    if op == "kappa":
        return "κ"
    if op == "var":
        return expr["x"]
    if op == "steps":
        fn = expr["lean"] or f"{expr['component']}.{expr['impl']}"
        args = ", ".join(str(_formula(p)) for p in expr["params"])
        return f"{fn}.steps([{args}])"
    if op == "sum":
        return f"Σ({expr['i']} < {_formula(expr['n'])}, {_formula(expr['body'])})"
    a = _formula(expr["a"])
    if op == "clog2":
        return f"⌈log₂({a})⌉"
    if op == "pow2":
        return f"2^({a})"
    if op == "nthRoot":
        return f"nthRoot({expr['q']}, {a})"
    b = _formula(expr["b"])
    if op == "add":
        if isinstance(a, int) and isinstance(b, int):
            return a + b
        return a if b == 0 else b if a == 0 else f"({a} + {b})"
    if op == "mul":
        if a == 0 or b == 0:
            return 0
        if isinstance(a, int) and isinstance(b, int):
            return a * b
        return a if b == 1 else b if a == 1 else f"({a} * {b})"
    raise Failure("report", f"unknown exact cost operation {op!r}")


def cost_text(report: dict) -> str:
    if report["errors"]:
        return "\n".join(report["errors"])
    if report.get("schema") == ASYMPTOTIC_SCHEMA:
        lines = ["NAND for all sufficiently large κ, L = ⌈log₂(κ + 2)⌉"]
        params = report["submission"].get("parameters")
        if params:
            lines.append(f"Public dimensions from {params['declaration']} in {params['module']}")
        lines.extend(f"{row['name']}.work(κ) = {_asymptotic_formula(row['terms'], params)}"
                     for row in report["algorithms"])
        return "\n".join(lines)
    lines = ["unit = programSteps"] + [f"{s['name']} = {_formula(s['expr'])}" for s in report["sizes"]]
    lines.append(f"descriptionLength = {report['descriptionLength']}")
    for row in report["algorithms"]:
        name = row["name"]
        if "deferred" in row:
            d = row["deferred"]
            lines.append(f"{name}.work({report['kappa']}) = {d['glue']}")
            for t in d["calls"]:
                fn = t["lean"] or f"{t['component']}.{t['impl']}"
                lines.append(f"  + {t['count']} * {fn}.steps({t['params']})")
            continue
        lines.append(f"{name}.work(κ) = {_formula(row['workExpr'])}")
        lines.append(f"{name}.programCost(κ) = 1 + descriptionLength + "
                     f"{_formula(row['inputBitsExpr'])} + {name}.work(κ)")
        if "kappa" in report:
            lines.append(f"{name} at κ = {report['kappa']}    work = {row['work']}    "
                         f"programCost = {row['programCost']}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------- diff


def _rows(report: dict, key: str) -> list[dict]:
    if key == "parameters":
        paper = report.get("paper", {})
        return [dict(paper["header"], formulas=paper["parameters"], fixed=paper["fixedSizes"])] \
            if "header" in paper else []
    if key == "paper":
        return [dict(name=p["algorithm"], **p) for p in report.get("paper", {}).get("pages", [])]
    return list(report.get(key, []))


def _impls(item: dict) -> list:
    """Compare implementation declarations even when their labels and orders stay fixed."""
    return [(i.get("impl"), i.get("lean"), i.get("source"), i.get("costExpr"))
            for i in item.get("implementations", [])]


def _cost_text(item: dict) -> str:
    return "; ".join(f"{i.get('impl') or '-'}: {i.get('cost', {}).get('latex')}"
                     for i in item.get("implementations", []))


def diff_items(old: list[dict], new: list[dict], *, compare_impl: bool) -> list[dict]:
    """Classify items by hash: new, semantics changed, implementation changed, renamed, removed,
    unchanged, duplicate."""
    old_by_hash: dict[str, list[dict]] = {}
    for item in old:
        old_by_hash.setdefault(item["hash"], []).append(item)
    old_names = {item["name"]: item for item in old}
    new_names = {item["name"] for item in new}
    new_hashes = {item["hash"] for item in new}
    out = []
    for item in new:
        same = old_by_hash.get(item["hash"], [])
        entry = {"name": item["name"], "hash": item["hash"]}
        if same:
            match = next((o for o in same if o["name"] == item["name"]), same[0])
            changed_impl = compare_impl and _impls(match) != _impls(item)
            if match["name"] != item["name"]:
                entry.update(status="renamed", previous=match["name"])
            elif changed_impl:
                entry.update(status="implementation", previous=match["name"])
            else:
                entry.update(status="unchanged")
            if changed_impl:
                entry["costBefore"] = _cost_text(match)
                entry["costAfter"] = _cost_text(item)
        elif item["name"] in old_names:
            entry.update(status="semantics", previous=item["name"],
                         before=old_names[item["name"]].get("source", ""),
                         after=item.get("source", ""))
        else:
            entry.update(status="new")
        out.append(entry)
    for item in old:
        if item["hash"] not in new_hashes and item["name"] not in new_names:
            out.append({"name": item["name"], "hash": item["hash"], "status": "removed"})
    counts: dict[str, list[str]] = {}
    for item in new:
        counts.setdefault(item["hash"], []).append(item["name"])
    for h, names in counts.items():
        if len(names) > 1:
            out.append({"name": ", ".join(names), "hash": h, "status": "duplicate"})
    return out


def _review_lines(item: dict, section: str) -> list[str]:
    if section == "parameters":
        aliases = [f'{x["name"]} {x["symbol"]["latex"]}' for x in item["fixed"]]
        return aliases + [row["latex"] for row in item["formulas"]] + item["source"].splitlines()
    if section == "definitions":
        return item["source"].splitlines()
    if section == "paper":
        layout = item["layout"]
        lines = [f"{name} {item[name]}" for name in ("positive", "interactive", "model", "draw")]
        for key in PAPER_FIELDS:
            lines.extend(key + " " + row["latex"] for row in layout[key])
        for d in item["definitions"]:
            lines.extend([d["name"], *d["source"].splitlines()])
        return lines
    if section == "sizes":
        return [item["math"]["latex"]]
    lines = [f"{key} {', '.join(item[key])}" for key in ("inputs", "outputs", "sizeParams", "bufParams")
             if key in item]
    for line in item["lines"]:
        lines.append("  " * line["depth"] + line["kind"] + " " + line["math"]["latex"])
    return lines


def _source_changes(old: dict, new: dict) -> list[dict]:
    """Text changes complement semantic Component hashes, including edits inside helpers."""
    changes = []
    for section in ("sizes", "algorithms", "subcircuits", "definitions", "parameters", "paper"):
        before, after = ({x["name"]: _review_lines(x, section) for x in _rows(r, section)}
                         for r in (old, new))
        for name in sorted(before.keys() | after.keys()):
            if before.get(name) == after.get(name):
                continue
            status = "added" if name not in before else "removed" if name not in after else "changed"
            patch = difflib.unified_diff(before.get(name, []), after.get(name, []),
                                         "before/" + name, "after/" + name, lineterm="")
            changes.append(dict(section=section, name=name, status=status, patch="\n".join(patch)))
    return changes


def diff(old: dict | None, new: dict) -> dict:
    """Compare the Components of two reports. The hash of a Component covers the definitions it uses."""
    components = diff_items(_rows(old or {}, "components"), _rows(new, "components"), compare_impl=True)
    review = [e for e in components if e["status"] in ("new", "semantics")]
    return {"components": components, "toReview": len(review),
            "sourceChanges": _source_changes(old, new) if old is not None else []}


# ---------------------------------------------------------------------------- score


def parse_order(order: str) -> list[str]:
    names = [name.strip() for name in order.split(",")]
    if len(names) != len(set(names)) or any(not x or ":" in x or not x.isprintable() for x in names):
        raise ValueError("--order expects distinct algorithm names")
    return names


def parameter_rates(params: dict | None) -> dict[str, tuple[int, int]]:
    """Only rates are read here. The corresponding functions stay in the frozen Lean module."""
    if params is None:
        return {}
    if (not isinstance(params, dict) or set(params) != {"declaration", "module", "rates"}
            or not isinstance(params["rates"], list)
            or any(not isinstance(params[key], str) or not params[key] for key in ("declaration", "module"))):
        raise ValueError("malformed public NAND parameters")
    rates = {}
    for item in params["rates"]:
        if not isinstance(item, dict) or set(item) != {"name", "kappa", "log"}:
            raise ValueError("malformed parameter rate")
        name = item["name"]
        d, e = item["kappa"], item["log"]
        if (not isinstance(name, str) or not name or name in rates
                or any(type(n) is not int or n < 0 for n in (d, e))):
            raise ValueError("invalid or duplicate parameter rate")
        rates[name] = d, e
    return rates


def asymptotic_key(terms: list, parameters: dict | None = None) -> tuple:
    """Mirror Circuit.Asymptotic.Key, retaining the exact bases at each order.

    This canonical order proposes a sort. A comparison between different
    named products at the same order must also pass the dominance check.
    """
    rates = parameter_rates(parameters)
    if not isinstance(terms, list):
        raise ValueError("missing asymptotic terms")
    result = []
    for term in terms:
        fields = {"roots", "logSquared", "kappa", "log", "coefficient"}
        if not isinstance(term, dict) or set(term) not in (fields, fields | {"variables"}):
            raise ValueError("invalid asymptotic term")
        degrees = term["logSquared"], term["kappa"], term["log"]
        coefficient = term["coefficient"]
        if (any(type(n) is not int or n < 0 for n in degrees)
                or type(coefficient) is not int or coefficient <= 0
                or not isinstance(term["roots"], list)):
            raise ValueError("invalid exponent or coefficient")
        factors = []
        for power in term["roots"]:
            if (not isinstance(power, list) or len(power) != 3
                    or any(type(x) is not int or x <= 0 for x in power)):
                raise ValueError("invalid rational power")
            p, q, n = power
            exponent = Fraction(p, q)
            if exponent.denominator != q or (factors and exponent >= factors[-1][0]):
                raise ValueError("expected decreasing reduced rational powers")
            factors.append((exponent, n))
        base = (tuple(factors), *degrees)
        quasi, d, e = degrees
        variables = []
        if "variables" in term:
            if not isinstance(term["variables"], list) or not term["variables"]:
                raise ValueError("expected nonempty named powers")
            for pair in term["variables"]:
                if (not isinstance(pair, list) or len(pair) != 2
                        or not isinstance(pair[0], str) or pair[0] not in rates
                        or type(pair[1]) is not int or pair[1] <= 0
                        or (variables and variables[-1][0] <= pair[0])):
                    raise ValueError("expected distinct decreasing powers of known parameters")
                name, count = pair
                variables.append((name, count))
                d += count * rates[name][0]
                e += count * rates[name][1]
        key = ((base[0], quasi, d, e), base, tuple(variables))
        if result and key >= result[-1][0]:
            raise ValueError("expected distinct decreasing monomials")
        result.append((key, coefficient))
    return tuple(result)


def costs_before(left: tuple, right: tuple) -> bool:
    """Check adjacent vectors as in Asymptotic.Key.before and Key.less."""
    if len(left) != len(right):
        raise ValueError("incompatible cost vectors")
    for a, b in zip(left, right):
        if a == b:
            continue
        # Discard every exactly matching term, then compare all coefficients
        # at the first remaining order. Terms of smaller order cannot decide it.
        i = 0
        while i < min(len(a), len(b)) and a[i] == b[i]:
            i += 1
        order = max(row[i][0][0] for row in (a, b) if i < len(row))
        higher = {key: count for key, count in b[i:] if key[0] == order}
        return all(count <= higher.get(key, 0) for key, count in a[i:] if key[0] == order)
    return True


def _asymptotic_formula(terms: list, parameters: dict | None = None) -> str:
    def power(base, n):
        return base if n == 1 else f"{base}^{n}"

    def multiple(base, n):
        return base if n == 1 else f"{n}·{base}"

    result = []
    for (_, (roots, quasi, d, e), variables), coefficient in asymptotic_key(terms, parameters):
        exp = [multiple(f"⌊κ^({r})⌋", n) for r, n in roots]
        if quasi:
            exp.append(multiple("L²", quasi))
        factors = [f"2^({' + '.join(exp)})"] if exp else []
        if d:
            factors.append(power("κ", d))
        if e:
            factors.append(power("L", e))
        factors.extend(power(name, n) for name, n in variables)
        if coefficient != 1 or not factors:
            factors.insert(0, str(coefficient))
        result.append("·".join(factors))
    return " + ".join(result) or "0"


def score(report: dict, order: list[str]) -> dict:
    """Project certified NAND formulas in the requested algorithm order."""
    if (not isinstance(report, dict) or report.get("schema") != ASYMPTOTIC_SCHEMA
            or report.get("unit") != "NAND" or report.get("backend") != "submitted"
            or report.get("errors") != []):
        raise ValueError("expected a certified asymptotic NAND cost report")
    decl = report.get("submission")
    if (not isinstance(decl, dict) or not isinstance(decl.get("theorem"), str)
            or not decl["theorem"] or not decl.get("problem")):
        raise ValueError("missing submission identity")
    if "kappa" in report or decl.get("certificate") != decl["theorem"] + ".nandCosts":
        raise ValueError("expected a cost theorem for this submission and no fixed index")
    if not order or len(order) != len(set(order)):
        raise ValueError("expected a nonempty order without duplicates")
    if not isinstance(report.get("algorithms"), list):
        raise ValueError("missing algorithm rows")
    parameters = decl.get("parameters")
    if "parameters" in decl and parameters is None:
        raise ValueError("malformed public NAND parameters")
    costs = {}
    for row in report["algorithms"]:
        if not isinstance(row, dict):
            raise ValueError("malformed algorithm row")
        name = row.get("name")
        if not isinstance(name, str) or not name or name in costs:
            raise ValueError(f"ambiguous algorithm name: {name!r}")
        if "work" in row:
            raise ValueError("unexpected pointwise count in asymptotic report")
        asymptotic_key(row.get("terms"), parameters)
        costs[name] = row["terms"]
    if missing := set(order) - costs.keys():
        raise ValueError(f"missing algorithms: {sorted(missing)}")
    result = dict(submission=decl["theorem"], problem=decl["problem"], order=order,
                  values=[costs[name] for name in order])
    if parameters is not None:
        result["parameters"] = parameters
    return result


# ---------------------------------------------------------------------------- page

STYLE = """
:root{--bg:#fbfbfa;--fg:#1d1d1f;--muted:#5f6368;--line:#dcdcd8;--card:#ffffff;
--accent:#2f5d8a;--par:#e7f1e8;--par-edge:#3c7d48;--seq:#eef1f7;--warn:#9a5b00;--bad:#a33;
--good:#2b6e3a}
@media (prefers-color-scheme:dark){:root:not([data-theme=light]){--bg:#17181a;--fg:#e8e8e6;
--muted:#a0a3a8;--line:#34363a;--card:#1f2124;--accent:#8cb4dd;--par:#1f3324;--par-edge:#6cbf7c;
--seq:#232833;--warn:#e0a84a;--bad:#e57f7f;--good:#7fcf8f}}
:root[data-theme=dark]{--bg:#17181a;--fg:#e8e8e6;--muted:#a0a3a8;--line:#34363a;--card:#1f2124;
--accent:#8cb4dd;--par:#1f3324;--par-edge:#6cbf7c;--seq:#232833;--warn:#e0a84a;--bad:#e57f7f;
--good:#7fcf8f}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--fg);font:15px/1.55 system-ui,-apple-system,
"Segoe UI",sans-serif}
header,main,footer{max-width:1040px;margin:0 auto;padding:0 16px}
header{padding-top:28px}
h1{font-size:1.6rem;margin:0 0 4px}
h2{font-size:1.2rem;margin:32px 0 10px;padding-bottom:4px;border-bottom:1px solid var(--line)}
h3{font-size:1rem;margin:20px 0 8px}
nav{display:flex;flex-wrap:wrap;gap:6px 14px;margin:12px 0 0;font-size:.9rem}
a{color:var(--accent)}
.muted{color:var(--muted)}
.card{background:var(--card);border:1px solid var(--line);border-radius:8px;padding:12px 14px;
margin:10px 0;overflow-x:auto}
table{border-collapse:collapse;width:100%;font-size:.92rem}
th,td{text-align:left;padding:6px 8px;border-bottom:1px solid var(--line);vertical-align:top}
th{font-weight:600;color:var(--muted)}
.code{font-size:.95rem}
.code .ln{display:flex;gap:10px;align-items:baseline;padding:1px 0}
.code .no{color:var(--muted);min-width:2.2em;text-align:right;font-variant-numeric:tabular-nums;
font-size:.8rem}
.code .kw{font-weight:600}
pre.lean{margin:0;font:13px/1.45 ui-monospace,SFMono-Regular,Menlo,monospace;white-space:pre}
.blk-parallel{border-left:3px solid var(--par-edge);background:var(--par);border-radius:4px}
.blk-loop{border-left:3px solid var(--muted);background:var(--seq);border-radius:4px}
.tag{display:inline-block;font-size:.75rem;padding:0 6px;border-radius:9px;border:1px solid
var(--line);color:var(--muted)}
.st-new,.st-semantics{color:var(--warn);font-weight:600}
.st-removed{color:var(--muted)}
.st-duplicate{color:var(--bad);font-weight:600}
.ok{color:var(--good);font-weight:600}.bad{color:var(--bad);font-weight:600}
math{font-size:1.02em}
.paper{max-width:54rem;margin:1.7rem auto 3rem;font:1.1rem/1.62 "STIX Two Text",Georgia,serif}
.paper article{padding:1.3em 0 .75em;border-bottom:1px solid var(--line)}
.paper h3{display:inline;font:700 1.05em/1.55 Georgia,serif;margin-right:.45em}
.paper p,.paper .step{margin:.55em 0}.paper .signature{font:1.02em/1.5 system-ui,sans-serif}
.paper .equation{overflow-x:auto;text-align:center;padding:.4em 0;font-size:1.05em;line-height:2.2}
.paper .equation .sep{margin-right:1.1em}.paper math{white-space:nowrap;vertical-align:middle}
.paper .legend{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(21rem,100%),1fr));
 gap:.22rem 1.8rem;font-size:.92em;padding:.8em 0;border-block:1px solid var(--line)}
.paper details{margin:.6em 0;font:1rem/1.5 system-ui,sans-serif}
.paper summary{color:var(--accent);cursor:pointer}.paper h4{margin-bottom:.3em}
input{font:inherit;padding:4px 6px;width:9em;background:var(--card);color:var(--fg);
border:1px solid var(--line);border-radius:4px}
details summary{cursor:pointer}
.steps{max-height:24rem;overflow:auto;line-height:1.65}
"""

CALC = """
(function(){
function nthRoot(q,x){
  if(q===0n)return 1n;
  if(q===1n||x<=1n)return x;
  const bits=BigInt(x.toString(2).length);
  if(q>=bits)return 1n;
  let lo=1n,hi=1n<<((bits+q-1n)/q);
  while(lo+1n<hi){
    const m=(lo+hi)>>1n;
    if(m**q<=x)lo=m;else hi=m;
  }
  return lo;
}
function ev(nodes,k){
  const v=[];
  for(const [op,a,b] of nodes){
    switch(op){
      case "const": v.push(BigInt(a)); break;
      case "kappa": v.push(k); break;
      case "var": v.push(0n); break; // Size.evalK uses the zero environment.
      case "add": v.push(v[a]+v[b]); break;
      case "mul": v.push(v[a]*v[b]); break;
      case "nthRoot": v.push(nthRoot(BigInt(b),v[a])); break;
      case "clog2": v.push(v[a]<=1n?0n:BigInt((v[a]-1n).toString(2).length)); break;
      case "pow2": if(v[a]>4096n)throw "too large"; v.push(2n**v[a]); break;
      default: throw "unknown operation";
    }
  }
  return v[v.length-1];
}
function fmt(v){return v.toLocaleString("en-US");}
const inp=document.getElementById("kappa");if(!inp)return;
function upd(){let k;if(/^[1-9][0-9]*$/.test(inp.value))k=BigInt(inp.value);
document.querySelectorAll("[data-expr]").forEach(function(el){try{
el.textContent=k===undefined?"—":fmt(ev(JSON.parse(el.dataset.expr),k));}catch(_){el.textContent="—";}});}
inp.addEventListener("input",upd);upd();})();
"""

STATUS_TEXT = {
    "new": "new: read the meaning",
    "semantics": "meaning changed: compare",
    "implementation": "implementation only",
    "renamed": "renamed",
    "removed": "removed",
    "unchanged": "unchanged",
    "duplicate": "duplicate meaning: merge",
}


def _m(x: dict | None) -> str:
    """MathML generated by Lean (already escaped)."""
    return (x or {}).get("mathml", "")


def _anchor(kind: str, name: str) -> str:
    return kind + "-" + re.sub(r"[^A-Za-z0-9_]", "_", name)


def _lines(lines: list[dict], targets: dict[str, str]) -> str:
    out, stack = [], []
    for k, line in enumerate(lines, 1):
        kind = line["kind"]
        if kind in ("end", "endif"):
            if stack:
                stack.pop()
                out.append("</div>")
            continue
        label = {"parallel": "parallel for", "loop": "for", "until": "repeat", "if": "if",
                 "else": "else", "abort": "abort", "return": "return", "input": "input",
                 "require": "require", "output": "output", "note": "note"}.get(kind, "")
        links = " ".join(f'<a class="tag" href="#{targets[n]}">{html.escape(n)}</a>'
                         for n in line.get("links", []) if n in targets)
        pad = f'style="padding-left:{line["depth"] * 1.4}em"'
        body = (f'<span class="kw">{label}</span> ' if label else "") + \
            (_m(line["math"]) if kind not in ("else", "abort") else "")
        out.append(f'<div class="ln" {pad}><span class="no">{k}</span><span>{body} {links}</span></div>')
        if kind in ("parallel", "loop", "until", "if"):
            css = "blk-parallel" if kind == "parallel" else "blk-loop"
            out.append(f'<div class="{css}">')
            stack.append(kind)
    out.extend("</div>" for _ in stack)
    return '<div class="code">' + "".join(out) + "</div>"


def _lean(source: str) -> str:
    """Lean source, escaped."""
    return f'<pre class="lean">{html.escape(source or "")}</pre>'


def _rate(r: dict | None) -> str:
    return _m((r or {}).get("math"))


def _cost_nodes(expr: dict) -> list[tuple]:
    """Share identical Size subtrees. Children precede parents and the root is last."""
    indices: dict[tuple, int] = {}

    def visit(e: dict) -> int:
        op = e["k"]
        if op == "const":
            # Decimal strings reach BigInt without rounding through a JSON number.
            node = (op, str(e["n"]))
        elif op == "kappa":
            node = (op,)
        elif op == "var":
            node = (op, e["x"])
        elif op in ("add", "mul"):
            node = (op, visit(e["a"]), visit(e["b"]))
        elif op == "nthRoot":
            node = (op, visit(e["a"]), str(e["q"]))
        elif op in ("clog2", "pow2"):
            node = (op, visit(e["a"]))
        else:
            raise Failure("report", f"unknown size operation {op!r}")
        return indices.setdefault(node, len(indices))

    visit(expr)
    return list(indices)


def _cost_cell(nodes: list[tuple]) -> str:
    payload = json.dumps(nodes, separators=(",", ":"))
    return f"<td><span data-expr='{html.escape(payload)}'>—</span></td>"


def _cost_formula(metric: dict, nodes: list[tuple]) -> str:
    """Keep short Lean formulas intact and split long ones at shared subexpressions."""
    formula = _m(metric["math"])
    if len(formula) <= 65536:
        return formula

    def ref(i: int) -> str:
        return f"<msub><mi>t</mi><mn>{i}</mn></msub>"

    rows = []
    for i, node in enumerate(nodes):
        op = node[0]
        if op == "const":
            rhs = f"<mn>{html.escape(node[1])}</mn>"
        elif op == "kappa":
            rhs = "<mi>κ</mi>"
        elif op == "var":
            rhs = f"<mi>{html.escape(node[1])}</mi>"
        elif op in ("add", "mul"):
            symbol = "+" if op == "add" else "·"
            rhs = f"{ref(node[1])}<mo>{symbol}</mo>{ref(node[2])}"
        elif op == "nthRoot":
            rhs = f"<mi>nthRoot</mi><mo>(</mo><mn>{html.escape(node[2])}</mn><mo>,</mo>{ref(node[1])}<mo>)</mo>"
        elif op == "pow2":
            rhs = f"<msup><mn>2</mn>{ref(node[1])}</msup>"
        else:
            rhs = f"<mo>⌈</mo><msub><mi>log</mi><mn>2</mn></msub>{ref(node[1])}<mo>⌉</mo>"
        rows.append(f"<div><math>{ref(i)}<mo>=</mo>{rhs}</math></div>")
    return (f'<p>Result <math>{ref(len(nodes) - 1)}</math></p>'
            f'<div class="steps">{"".join(rows)}</div>')


def _paper_evidence(report: dict) -> dict:
    """Ordered formula strings emitted independently by the replay checker."""
    pages = []
    for p in _pages(report):
        page = {k: p[k] for k in ("algorithm", "positive", "interactive")}
        page.update({k: [f["latex"] for f in p["layout"][k]]
                     for k in PAPER_FIELDS})
        pages.append(page)
    paper = report["paper"]
    evidence = dict(mode=paper["mode"], pages=pages)
    if paper["mode"] == "equations":
        evidence["parameters"] = [f["latex"] for f in paper["parameters"]]
        evidence["fixedSizes"] = [[d["name"], d["symbol"]["latex"]] for d in paper["fixedSizes"]]
    return evidence


def _evidence(report: dict, verdict: dict | None) -> str:
    """Describe caller-supplied evidence and check the declaration names before displaying it."""
    if verdict is None:
        return '<span class="muted">No independent verification result supplied.</span>'
    if not isinstance(verdict, dict) or verdict.get("verdict") not in {"verified", "rejected", "error"}:
        raise Failure("usage", "expected a sigaba verify result for --verdict")
    decl = report.get("submission")
    verified = verdict["verdict"] == "verified"
    if decl:
        fields = ("theorem", "module", "problem", "problemModule") if verified else ("theorem", "module")
        for key in fields:
            if verdict.get(key) != decl[key]:
                raise Failure("usage", f"verification result has a different {key}")
        if verified and verdict.get("paper") != _paper_evidence(report):
            raise Failure("usage", "verification result has a different mathematical presentation")
    state = "ok" if verified and decl else "muted" if verified else "bad"
    result = f'<span class="{state}">{html.escape(verdict["verdict"])}</span>'
    if verified and decl and report["paper"]["mode"] == "equations":
        result += ' · mathematical formulas match the supplied verdict'
    if not decl:
        result += ' <span class="muted">External result, no submission selected for this circuit.</span>'
    if verdict.get("theorem"):
        result += f' <code>{html.escape(verdict["theorem"])}</code>'
    if verified:
        axioms = ", ".join(verdict.get("axioms", [])) or "none listed"
        approval = ("matched" if verdict.get("approvedProblemMatched") is True else "not checked")
        result += f'<div>Lean axioms · {html.escape(axioms)}</div><div>Approved problem · {approval}</div>'
    if "ledgerEligible" in verdict:
        el = verdict.get("ledgerEligible")
        n_prem = len(verdict.get("ledgerPremises") or [])
        badge = ('<span class="ok">eligible</span>' if el is True else
                 '<span class="bad">ineligible</span>')
        result += f'<div>AssumptionLedger · {badge} ({n_prem} premise(s))</div>'
    if verdict.get("sourceDigest"):
        result += f'<div>Source digest · <code>{html.escape(verdict["sourceDigest"])}</code></div>'
    return result + ('<div class="muted">This file was supplied by the caller. Report generation '
                     'does not authenticate it or verify the current sources.</div>')


def _premises(report: dict) -> str:
    decl = report.get("submission")
    if not decl:
        labels = ", ".join(report.get("assumptions", [])) or "none"
        return (f'Circuit labels · <code>{html.escape(labels)}</code>'
                '<p class="muted">Select a submission to inspect its proof premises.</p>')
    oracles = html.escape(", ".join(decl["oracles"]) or "none")
    rows = []
    for req in decl["requirements"]:
        details = []
        for premise in req["premises"]:
            name = html.escape(premise["assumption"])
            details.append(f'<details><summary><code>{name}</code></summary>'
                           f'{_lean(premise["term"])}</details>')
        rows.append(f'<tr><td>{html.escape(req["name"])}</td>'
                    f'<td>{"".join(details) or "No computational premise"}</td></tr>')
    return (f'<p>Oracles used · <code>{oracles}</code></p>'
            '<table><tr><th>Requirement</th><th>Premises in the submitted theorem</th></tr>'
            + "".join(rows) + '</table>')


def _pages(report: dict) -> list[dict]:
    """Require one complete paper in circuit order, or an explicitly selected trace."""
    paper = report.get("paper", {})
    pages = paper.get("pages")
    if paper.get("mode") == "trace" and pages == []:
        return []
    if (paper.get("mode") != "equations" or not report.get("submission") or
            not isinstance(pages, list) or
            [p["algorithm"] for p in pages] != [a["name"] for a in report["algorithms"]]):
        raise Failure("report", "the paper does not cover the submitted algorithms in order")
    if not (isinstance(paper.get("parameters"), list) and isinstance(paper.get("fixedSizes"), list)
            and paper.get("header", {}).get("name")
            and paper["header"].get("source", "").strip()):
        raise Failure("report", "missing parameter equations or their Lean declaration")
    if any(d["name"] not in {s["name"] for s in report["sizes"]} for d in paper["fixedSizes"]):
        raise Failure("report", "unknown fixed circuit size")
    for p in pages:
        names = {d["name"] for d in p["definitions"] if d["source"].strip()}
        if not (p["layout"]["arguments"] and p["layout"]["equations"] and p["layout"]["outputs"] and
                {p["model"], p["draw"]} <= names):
            raise Failure("report", "missing equations or mathematical definitions")
    return pages


def _paragraphs(p: dict) -> list[tuple[str, list[dict], bool]]:
    """Consume the ordered formulas exactly once, with the breaks chosen by Lean."""
    layout, plan = p["layout"], p["plan"]
    result = []
    if draws := layout["draws"]:
        result.append((plan["sample"], draws, len(draws) == 1))
    rest = layout["equations"]
    for group in plan["groups"]:
        n = group["count"]
        if type(n) is not int or not 0 < n <= len(rest):
            raise Failure("report", "invalid paragraph boundary in the mathematical presentation")
        result.append((group["cue"], rest[:n], False))
        rest = rest[n:]
    outputs = layout["outputs"]
    if len(rest) != (len(outputs) if plan["outputSuffix"] else 0):
        raise Failure("report", "a paragraph omitted an equation or a return value")
    # Give a one-step algorithm (e.g. decryption) its own display after the signature.
    result.append(("Output", rest or outputs, bool(result) or not rest))
    return result


def _scope_note(p: dict) -> str:
    domain = "positive sizes" if p["positive"] else "all sizes, including zero"
    state = " and the final oracle state" if p["interactive"] else ""
    return (f"For {domain} and every declared argument, the circuit and the calculation "
            f"give the same joint distribution of the packed outputs{state}.")


def _formula_rows(formulas: list[dict]) -> list[list[dict]]:
    """Avoid leaving a single short parameter or draw on its own line."""
    rows = (len(formulas) + 3) // 4
    if rows <= 1:
        return [formulas]
    width, longer = divmod(len(formulas), rows)
    start, result = 0, []
    for i in range(rows):
        end = start + width + (i < longer)
        result.append(formulas[start:end])
        start = end
    return result


def _mathml_rows(formulas: list[dict]) -> str:
    return ',<br>'.join('<span class="sep">, </span>'.join(map(_m, row))
                        for row in _formula_rows(formulas))


def _fixed_size_notes(report: dict, *, tex: bool) -> list[str]:
    """Separate a positive symbolic size from a value observed by circuit evaluation."""
    notes = []
    for d in report["paper"].get("fixedSizes", []):
        entry = next(s for s in report["sizes"] if s["name"] == d["name"])
        symbol = _tex_math(d["symbol"]["latex"]) if tex else _m(d["symbol"])
        raw = _tex_math(entry["math"]["latex"]) if tex else _m(entry["math"])
        notes.append(f"The construction treats {symbol} as a fixed positive integer. "
                     f"The circuit evaluator uses {raw} for this parameter in the size and cost tables.")
    return notes


def _signature(layout: dict) -> tuple[list[dict], list[dict]]:
    """Use short parameter names and keep each unpacking equation beside the signature."""
    args = layout["arguments"]
    return [arg.get("binder", arg) for arg in args], [arg for arg in args if "binder" in arg]


def _paper_html(paper: dict, pages: list[dict]) -> str:
    if not pages:
        return '<p class="muted">Circuit trace only. No mathematical presentation was submitted.</p>'
    parts = ['<section class="paper"><h2 id="mathematics">Construction</h2>',
             '<p><strong>Parameters.</strong> Let <math><mi>κ</mi></math> be the security parameter.']
    parameters = paper["parameters"]
    if parameters:
        parts.append(' We use</p><div class="equation">' +
                     _mathml_rows(parameters) + '.</div>')
    else:
        parts.append('</p>')
    header = paper["header"]
    parts.append(f'<details><summary>Parameter definitions</summary>'
                 f'<h4><code>{html.escape(header["name"])}</code></h4>{_lean(header["source"])}</details>')
    parts.append('<p><strong>Notation.</strong> A dollar sign over an arrow denotes uniform '
                 'sampling. Exponents on laws denote independent coordinates. '
                 'Indices start at zero. '
                 '<a href="#sizes">All sizes</a></p>')
    if paper["notation"]:
        terms = "".join(f'<span>{_m(d["symbol"])} &nbsp;{html.escape(d["gloss"])}</span>'
                        for d in paper["notation"])
        parts.append(f'<div class="legend">{terms}</div>')
    for p in pages:
        name, layout = p["algorithm"], p["layout"]
        heading = html.escape(p["plan"]["heading"])
        label = html.escape(name[:1].upper() + name[1:])
        symbols, bindings = _signature(layout)
        args = ", ".join(map(_m, symbols))
        bound = ' for <math><mi>κ</mi><mo>≥</mo><mn>1</mn></math>' if p["positive"] else ""
        parts.append(f'<article id="{_anchor("eq", name)}"><h3>{heading}.</h3> '
                     f'<span class="signature">{label}({args})</span>{bound}. ')
        if bindings:
            parts.append("Write " + _join_run(list(map(_m, bindings)), ", ", True) + ". ")
        for i, (cue, formulas, inline) in enumerate(_paragraphs(p)):
            math = _join_run(list(map(_m, formulas)), ', ', True) if inline else _mathml_rows(formulas)
            if i:
                parts.append('<div class="step">')
            parts.append(html.escape(cue))
            if inline:
                parts.append(f' <span class="inline">{math}</span>.')
            else:
                parts.append(f'<div class="equation">{math}.</div>')
            if i:
                parts.append('</div>')
        names = ", ".join(map(_m, layout["inputs"])) or "none"
        outputs = ", ".join(map(_m, layout["outputs"]))
        defs = "".join(f'<h4><code>{html.escape(d["name"])}</code></h4>{_lean(d["source"])}'
                       for d in p["definitions"])
        parts.append(f'<details><summary>Definitions and proof scope</summary>'
                     f'<p>{_scope_note(p)} <a href="#{_anchor("alg", name)}">Circuit trace</a></p>'
                     f'<p>Bindings &ensp;{names}</p><p>Returned components &ensp;{outputs}</p>'
                     f'{defs}</details></article>')
    return "".join(parts) + "</section>"


def page(report: dict, previous: dict | None = None, verdict: dict | None = None) -> str:
    pages = _pages(report)
    name = html.escape(report["name"])
    targets = {component["name"]: _anchor("component", component["name"]) for component in report["components"]}
    targets.update({g["name"]: _anchor("sub", g["name"]) for g in report["subcircuits"]})
    changes = diff(previous, report)
    status = {e["name"]: e for e in changes["components"]}
    errors = report.get("errors", [])
    parts = [f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{name}</title><style>{STYLE}</style></head><body><header>
<h1>{name}</h1><div class="muted">Generated by SigabaNeo from the implementation circuit.
Every formula, line and cost on this page is computed from the Lean data. The meanings of the Components
are shown as their Lean source.</div>
<nav><a href="#overview">Overview</a>{'<a href="#mathematics">Construction</a>' if pages else ''}<a href="#algorithms">Algorithms</a><a href="#costs">Costs</a>
<a href="#assumptions">Assumptions</a><a href="#components">Components</a><a href="#definitions">Definitions</a>
<a href="#guarantees">Guarantees</a>{'<a href="#comparison">Comparison</a>' if previous else ''}</nav>
</header><main>"""]

    # Overview
    rows = "".join(
        f"<tr><td>{html.escape(a['name'])}</td>" +
        "".join(f"<td>{_rate(a['metrics'][m]['order'])}</td>" for m in METRICS) + "</tr>"
        for a in report["algorithms"])
    check = ('<span class="ok">no violated rule</span>' if not errors else
             '<span class="bad">' + str(len(errors)) + " violated rules</span><ul>" +
             "".join(f"<li>{html.escape(e)}</li>" for e in errors) + "</ul>")
    ver = _evidence(report, verdict)
    decl = report.get("submission")
    identity = "" if not decl else "".join(
        f'<tr><th>{label}</th><td><code>{html.escape(decl[key])}</code></td></tr>'
        for key, label in (("problem", "problem"), ("theorem", "submission"),
                           ("implementation", "circuit declaration")))
    parts.append(f"""<h2 id="overview">Overview</h2><div class="card"><table>
{identity}
<tr><th>implementation</th><td>{name}</td></tr>
<tr><th>vocabulary</th><td>version {report['vocabulary']}</td></tr>
<tr><th>static checks</th><td>{check}</td></tr>
<tr><th>supplied proof verdict</th><td>{ver}</td></tr></table></div>
<div class="card"><table><tr><th>algorithm</th>{''.join(f'<th>{METRIC_LABELS[m]}</th>' for m in METRICS)}</tr>
{rows}</table></div>""")

    parts.append(_paper_html(report["paper"], pages))

    # Algorithms
    notes = "".join(f"<p>{n}</p>" for n in _fixed_size_notes(report, tex=False))
    parts.append('<h2 id="algorithms">Algorithms</h2><div class="card muted" id="sizes">' + notes + 'Sizes: ' +
                 ", ".join(_m(s["math"]) for s in report["sizes"]) + "</div>")
    for a in report["algorithms"]:
        back = f' <a href="#{_anchor("eq", a["name"])}">Equations</a>' if pages else ""
        parts.append(f'<h3 id="{_anchor("alg", a["name"])}">{html.escape(a["name"])}'
                     f'<span class="muted"> ({html.escape(", ".join(a["inputs"]))}) → '
                     f'({html.escape(", ".join(a["outputs"]))})</span>{back}</h3>'
                     f'<div class="card">{_lines(a["lines"], targets)}</div>')
    for g in report["subcircuits"]:
        params = ", ".join(g["sizeParams"] + g["bufParams"])
        parts.append(f'<h3 id="{targets[g["name"]]}">Subcircuit {html.escape(g["name"])}'
                     f'<span class="muted">({html.escape(params)})</span></h3>'
                     f'<div class="card">{_lines(g["lines"], targets)}</div>')

    # Costs
    parts.append("""<h2 id="costs">Costs</h2><div class="card">
<label>κ = <input id="kappa" type="number" min="1" value="128"></label>
<span class="muted"> Evaluates circuit cost expressions with JavaScript. Program step counts
and description lengths are separate. A dash indicates an unavailable value.</span></div>""")
    before = {a["name"]: a for a in (previous or {}).get("algorithms", [])}
    for a in report["algorithms"]:
        old = before.get(a["name"])
        old_header = "<th>previous at κ</th>" if old else ""
        body = ""
        for m in METRICS:
            metric = a["metrics"][m]
            nodes = _cost_nodes(metric["expr"])
            body += (f"<tr><td>{METRIC_LABELS[m]}</td><td>{_rate(metric['order'])}</td>"
                     + _cost_cell(nodes)
                     + (_cost_cell(_cost_nodes(old["metrics"][m]["expr"])) if old else "")
                     + "<td><details><summary>expression</summary>"
                     + _cost_formula(metric, nodes) + "</details></td></tr>")
        parts.append(f'<h3>{html.escape(a["name"])}</h3><div class="card"><table><tr><th>metric</th>'
                     f'<th>order</th><th>value at κ</th>{old_header}<th></th></tr>{body}</table></div>')

    # Assumptions
    parts.append('<h2 id="assumptions">Assumptions</h2><div class="card">' +
                 _premises(report) + '</div>')

    # Components
    component_rows = []
    for component in report["components"]:
        st = status.get(component["name"], {}).get("status", "new" if previous else "unchanged")
        ports = lambda ps: ", ".join(f"{html.escape(p['name'])}: {_m(p['count'])}×{_m(p['width'])}" for p in ps)
        uses = ", ".join(f"{html.escape(u['algorithm'])}:{u['line']}" for u in component["uses"])
        impls = "<br>".join(
            (f'<span class="tag">{html.escape(i["impl"])}</span> ' if i["impl"] else "")
            + f'{_m(i["cost"])} <span class="muted">at use</span> {_rate(i["orderAtUse"])}'
            for i in component["implementations"])
        component_rows.append(
            f'<tr id="{targets[component["name"]]}"><td>{html.escape(component["name"])}<br>'
            f'<span class="muted">{component["hash"]}</span></td><td>{_lean(component["source"])}</td>'
            f'<td>params {html.escape(", ".join(component["params"]))}<br>in {ports(component["inputs"])}<br>'
            f'out {ports(component["outputs"])}<br>random bits {_m(component["rand"])}</td>'
            f'<td>{impls}</td>'
            f'<td>{uses or "—"}</td><td class="st-{st}">{STATUS_TEXT.get(st, st)}</td></tr>')
    parts.append(f"""<h2 id="components">Components</h2><div class="card"><table><tr><th>name</th><th>meaning</th>
<th>sizes and randomness</th><th>implementations and costs</th><th>used at</th><th>status</th></tr>{''.join(component_rows)}
</table></div><div class="muted">Components are identified by the hash of their Lean value without their name,
including the definitions they use. Review the meanings marked "new" or "meaning changed".
The overview identifies any supplied proof verdict.</div>""")

    # Definitions
    parts.append('<h2 id="definitions">Definitions</h2>')
    defs = report.get("definitions", [])
    if not defs:
        parts.append('<div class="card muted">The Components use no other definition of the submission.</div>')
    for d in defs:
        parts.append(f'<h3 id="{_anchor("def", d["name"])}"><code>{html.escape(d["name"])}</code></h3>'
                     f'<div class="card">{_lean(d["source"])}</div>')

    # Guarantees
    parts.append("""<h2 id="guarantees">Guarantees</h2><div class="card"><table>
<tr><th>claim</th><th>status</th><th>basis</th></tr>
<tr><td>submission requirements</td><td>subject to the proof verdict and premises</td>
<td>Independent replay of the selected <code>Submission.Goal</code> with <code>sigaba verify</code></td></tr>
<tr><td>each Component implements its meaning at the stated step count</td><td>per-implementation obligation</td>
<td>The machine and tight bound in <code>Impl</code></td></tr>
<tr><td>certified orders of W, L and S</td><td>proved when present</td><td><code>Size.order_sound</code></td></tr>
<tr><td>circuit work W</td><td>structural</td>
<td>Component cost expressions and glue. <code>Program.cost</code> uses exact steps and includes the description length.</td></tr>
<tr><td>latency</td><td>structural</td><td>computed from the circuit; parallelism inside a Component is not counted</td></tr>
<tr><td>mathematical presentation, when supplied</td><td>on the displayed domain</td>
<td>Lean checks the parameter equations, joint execution law and stable layout.
The same layout supplies the LaTeX and MathML.</td></tr>
<tr><td>notation, input encoding, joint draw, bindings and packing</td><td>human review</td>
<td>Review the definitions and the fixed TeX and MathML rendering rules. Rendered glyphs
and the layout engines are outside the Lean proof.</td></tr>
<tr><td>the meanings of new or changed Components are what is wanted</td><td>human review</td><td>their Lean source, above</td></tr>
<tr><td>the problem states what is wanted</td><td>human approval</td><td>problem review</td></tr>
<tr><td>binary implementations and running time</td><td>out of scope</td><td>costs count circuit steps, not hardware time</td></tr>
<tr><td>security at concrete parameters</td><td>none</td><td>proofs are asymptotic</td></tr>
</table></div>""")

    # Comparison
    if previous:
        prow = []
        old_algs = {a["name"]: a for a in previous.get("algorithms", [])}
        new_algs = {a["name"]: a for a in report["algorithms"]}
        for alg in dict.fromkeys([*new_algs, *old_algs]):
            o, a = old_algs.get(alg), new_algs.get(alg)
            for m in METRICS:
                before = _rate(o["metrics"][m]["order"]) if o else "—"
                after = _rate(a["metrics"][m]["order"]) if a else "—"
                prow.append(f"<tr><td>{html.escape(alg)}</td><td>{METRIC_LABELS[m]}</td>"
                            f"<td>{before}</td><td>{after}</td></tr>")
        drow = "".join(
            f'<tr><td>{html.escape(e["name"])}</td><td class="st-{e["status"]}">'
            f'{STATUS_TEXT.get(e["status"], e["status"])}</td><td>'
            f'{html.escape(e.get("previous", ""))}</td>'
            f'<td>{_lean(e.get("before") or e.get("costBefore", ""))}</td>'
            f'<td>{_lean(e.get("after") or e.get("costAfter", ""))}</td></tr>'
            for e in changes["components"] if e["status"] != "unchanged")
        patches = "".join(
            f'<details><summary>{e["section"]} · {html.escape(e["name"])} · {e["status"]}</summary>'
            f'{_lean(e["patch"])}</details>' for e in changes["sourceChanges"])
        parts.append(f"""<h2 id="comparison">Comparison with {html.escape(previous.get('name', 'the previous version'))}</h2>
<div class="card"><table><tr><th>algorithm</th><th>metric</th><th>before</th><th>after</th></tr>
{''.join(prow)}</table></div><div class="card"><table><tr><th>Component</th><th>change</th>
<th>previous name</th><th>previous meaning or cost</th><th>current meaning or cost</th></tr>
{drow or '<tr><td colspan=5>no change</td></tr>'}
</table></div><div class="muted">{changes['toReview']} Component meaning(s) to read.</div>
<h3>Changes to circuit lines and Lean definitions</h3>
<div class="card">{patches or "No source changes."}</div>""")

    parts.append(f"</main><footer class='muted'><p>Schema {html.escape(report['schema'])}.</p>"
                 f"</footer><script>{CALC}</script></body></html>")
    return "".join(parts)


# ---------------------------------------------------------------------------- PDF

_TEX_PREAMBLE = r"""\documentclass[11pt]{article}
\usepackage[a4paper,left=23mm,right=23mm,top=21mm,bottom=22mm]{geometry}
\usepackage{amsmath,amssymb,mathtools,algorithm,algpseudocode}
\usepackage{array,longtable,booktabs,needspace,graphicx,xcolor}
\usepackage[unicode,hidelinks]{hyperref}
\definecolor{LinkBlue}{HTML}{254E72}
\hypersetup{colorlinks=true,linkcolor=LinkBlue}
% Keep algorithmic's numbered list, but allow page breaks within an algorithm.
\newcommand{\CircuitCaption}[1]{\refstepcounter{algorithm}\par\medskip
  \textbf{Algorithm \thealgorithm}\quad #1\par\nobreak}
\renewenvironment{algorithm}[1][]{\par\needspace{5\baselineskip}\let\caption\CircuitCaption}
  {\par\medskip}
\makeatletter
\renewcommand{\maketitle}{{\LARGE\bfseries\@title\par}\medskip}
\makeatother
\usepackage{fontspec,fvextra}
\IfFileExists{JuliaMono-Regular.ttf}
  {\setmonofont{JuliaMono-Regular.ttf}[Scale=0.93,RawFeature={-calt,-liga,-dlig}]}
  {\IfFontExistsTF{DejaVu Sans Mono}
    {\setmonofont{DejaVu Sans Mono}[Scale=0.93]}
    {\setmonofont{DejaVuSansMono.ttf}[Scale=0.93]}}
\tracinglostchars=3
\newcolumntype{L}[1]{>{\raggedright\arraybackslash}p{#1}}
\setlength{\tabcolsep}{3pt}
\setlength{\parindent}{0pt}
\setlength{\LTleft}{0pt}
\setlength{\LTright}{0pt plus 1fill}
\renewcommand{\arraystretch}{1.18}
\fvset{fontsize=\footnotesize,breaklines,breakanywhere,breaksymbolleft={},breakindent=1em}
\AddToHook{cmd/section/before}{\needspace{9\baselineskip}}
\raggedbottom"""

_TEX_ESCAPES = str.maketrans({
    **{c: "\\" + c for c in "#$%&_{}"},
    "\\": r"\textbackslash{}", "^": r"\textasciicircum{}", "~": r"\textasciitilde{}",
})


def _tex_name(name: str) -> str:
    return r"\texttt{" + name.translate(_TEX_ESCAPES).replace(".", r".\allowbreak{}") + "}"


def _tex_math(expr: str) -> str:
    # TeX boxes a \left ... \right pair, including the entire argument list. Fixed-size
    # fences let it break at operators, with extra breakpoints after commas.
    expr = re.sub(r"\\(?:left|right)\b", "", expr.replace(r"\right.", ""))
    # Adjacent factors in a product can otherwise turn κ times W into the macro \kappaW.
    expr = re.sub(r"\\(kappa|rceil)(?=[a-zA-Z])", r"\\\1{}", expr)
    return "$" + expr.replace(",", r",\allowbreak{}") + "$"


def _tex_algorithm(alg: dict, caption: str) -> list[str]:
    lines = [r"\begin{algorithm}[H]", r"\caption{" + caption + "}"]
    if alg["lines"]:
        lines.append(r"\begin{algorithmic}[1]")
        for line in alg["lines"]:
            math = _tex_math(line["math"]["latex"])
            kind = line["kind"]
            if kind == "parallel":
                command = r"\ForAll{" + math + r"} \Comment{parallel}"
            elif kind in ("loop", "until"):
                command = r"\For{" + math + "}"
            elif kind == "end":
                command = r"\EndFor"
            else:
                command = r"\State " + math
            lines.append("  " * line["depth"] + command)
        lines.append(r"\end{algorithmic}")
    else:
        lines.append(r"\textit{No operations.}\par")
    return lines + [r"\end{algorithm}"]


def _tex_symbols(names: list[dict]) -> str:
    return ", ".join("$" + v["latex"] + "$" for v in names) or "none"


def _join_run(parts: list[str], gap: str, inline: bool) -> str:
    if inline and len(parts) > 1:
        return gap.join(parts[:-1]) + (", and " if len(parts) > 2 else " and ") + parts[-1]
    return gap.join(parts)


def _tex_run(formulas: list[dict], *, inline: bool) -> str:
    """Keep the Lean formula strings intact and separate them with ordinary AMS layout."""
    if inline:
        return _join_run([r"\(" + f["latex"] + r"\)" for f in formulas], ", ", True)
    rows = [", \\qquad\n  ".join(f["latex"] for f in row) for row in _formula_rows(formulas)]
    if len(rows) == 1:
        return "\\[\n  " + rows[0] + ".\n\\]"
    return "\\begin{gather*}\n  " + ", \\\\\n  ".join(rows) + ".\n\\end{gather*}"


def _tex_construction(paper: dict, pages: list[dict]) -> list[str]:
    if not pages:
        return [r"Circuit trace only. No mathematical presentation was submitted.\par"]
    lines = [r"\section{Construction}", r"\begingroup",
             r"\setlength{\abovedisplayskip}{5pt plus 2pt minus 1pt}",
             r"\setlength{\belowdisplayskip}{5pt plus 2pt minus 1pt}",
             r"\setlength{\abovedisplayshortskip}{3pt}",
             r"\setlength{\belowdisplayshortskip}{4pt}",
             r"\textbf{Parameters.}\quad Let \(\kappa\) be the security parameter."]
    if parameters := paper["parameters"]:
        lines.extend(["We use", _tex_run(parameters, inline=False)])
    lines.extend([r"\par\medskip\textbf{Notation.}\quad We write $\xleftarrow{\$}$ for uniform "
                  r"sampling. Exponents on laws denote independent coordinates. Indices start at zero."
                  r"\hfill{\scriptsize\sffamily\hyperlink{sizes}{All sizes}}\par"])
    if paper["notation"]:
        lines.append(r"\smallskip{\small\begin{tabular}{@{}r@{\hskip .7em}l@{}}")
        for item in paper["notation"]:
            symbol = item["symbol"]["latex"]
            gloss = item["gloss"].translate(_TEX_ESCAPES)
            lines.append("$" + symbol + "$ & " + gloss + r" \\")
        lines.append(r"\end{tabular}}\par")
    for i, p in enumerate(pages):
        layout = p["layout"]
        title = p["plan"]["heading"].translate(_TEX_ESCAPES)
        name = p["algorithm"]
        label = (name[:1].upper() + name[1:]).translate(_TEX_ESCAPES)
        symbols, bindings = _signature(layout)
        args = ", ".join(item["latex"] for item in symbols)
        bound = r" for $\kappa\geq 1$" if p["positive"] else ""
        space = min(31, 4 + len(layout["equations"]) * 2 + len(layout["draws"]) // 2)
        lines.extend([rf"\par\needspace{{{space}\baselineskip}}\bigskip",
                      rf"\leavevmode\hypertarget{{eq{i}}}{{}}%",
                      rf"\llap{{\scriptsize\sffamily\hyperlink{{alg{i}}}{{Circuit}}\hspace{{8pt}}}}%",
                      r"\rlap{\hspace*{\dimexpr\linewidth+8pt\relax}\scriptsize\sffamily"
                      rf"\hyperlink{{bind{i}}}{{Definitions}}}}%",
                      rf"\textbf{{{title}.}}\quad \(\mathsf{{{label}}}({args})\)" + bound + "."])
        if bindings:
            lines.append("Write " + _tex_run(bindings, inline=True) + ".")
        for cue, formulas, inline in _paragraphs(p):
            lines.append(cue.translate(_TEX_ESCAPES))
            math = _tex_run(formulas, inline=inline)
            lines.append(math + "." if inline else math)
        lines.append(r"\par")
    return lines + [r"\endgroup"]


def latex_document(report: dict) -> str:
    """The sole document compositor. Both outputs consume the same Lean rows."""
    pages = _pages(report)
    sources = report["components"] + report["definitions"]
    bindings = [d for p in pages for d in p["definitions"]]
    if pages:
        bindings.append(report["paper"]["header"])
    decl = report.get("submission")
    terms = [p["term"] for r in (decl or {}).get("requirements", []) for p in r["premises"]]
    # The source is literal, including any line that looks like a TeX environment end.
    env = "LeanSource"
    while any(env in row["source"] for row in sources + bindings) or any(env in term for term in terms):
        env += "X"
    lines = [_TEX_PREAMBLE,
             rf"\DefineVerbatimEnvironment{{{env}}}{{Verbatim}}{{}}",
             r"\begin{document}\raggedright",
             r"\title{" + report["name"].translate(_TEX_ESCAPES) + r"}\maketitle",
             *_tex_construction(report["paper"], pages)]
    if pages:
        lines.extend([r"\clearpage", r"\hypertarget{sizes}{}"])
    if report["sizes"]:
        lines.append(r"\section{Sizes}")
        lines.extend(note + r"\par\medskip" for note in _fixed_size_notes(report, tex=True))
        lines.extend(_tex_math(x["math"]["latex"]) + r"\par" for x in report["sizes"])
    lines.append(r"\section{Algorithms}")
    for i, a in enumerate(report["algorithms"]):
        title = r"\textsc{" + a["name"].translate(_TEX_ESCAPES) + "}"
        if pages:
            title += rf"\quad\hyperlink{{eq{i}}}{{\small Equations}}"
        lines.append(rf"\needspace{{6\baselineskip}}\hypertarget{{alg{i}}}{{}}")
        lines.extend(_tex_algorithm(a, title))
    for g in report["subcircuits"]:
        lines.extend(_tex_algorithm(g, "Subcircuit " + _tex_name(g["name"])))
    if pages:
        header = report["paper"]["header"]
        lines.extend([r"\section{Mathematical definitions}",
                      r"\textbf{Parameters}\quad " + _tex_name(header["name"]) + r"\par\nobreak",
                      rf"\begin{{{env}}}", header["source"], rf"\end{{{env}}}"])
        for i, p in enumerate(pages):
            lines.extend([rf"\needspace{{8\baselineskip}}\hypertarget{{bind{i}}}{{}}",
                          r"\medskip\textbf{" + p["algorithm"].translate(_TEX_ESCAPES)
                          + rf"}}\quad\hyperlink{{eq{i}}}{{Equations}}\par"])
            lines.extend([_scope_note(p) + r"\par\smallskip",
                          r"\emph{Bindings}\quad " + _tex_symbols(p["layout"]["inputs"]) + r"\par",
                          r"\emph{Returned components}\quad " + _tex_symbols(p["layout"]["outputs"]) + r"\par"])
            for d in p["definitions"]:
                lines.extend([r"\needspace{4\baselineskip}", _tex_name(d["name"]) + r"\par\nobreak",
                              rf"\begin{{{env}}}", d["source"], rf"\end{{{env}}}"])
    lines.append(r"\section{Components}")
    for row in sources:
        title = ("Component " if "hash" in row else "") + _tex_name(row["name"])
        lines.extend([r"\needspace{5\baselineskip}", r"\medskip\textbf{" + title + r"}\par",
                      rf"\begin{{{env}}}", row["source"], rf"\end{{{env}}}"])

    # Give each formula a full-width row under the implementation it belongs to.
    lines.extend([r"\section{Costs}", r"\small",
                  r"\begin{longtable}{@{}L{.38\linewidth}L{.28\linewidth}L{.31\linewidth}@{}}",
                  r"\toprule Component and implementation & Sizes & Order at use\\\midrule\endhead"])
    for component in report["components"]:
        for impl in component["implementations"]:
            title = _tex_name(component["name"]) + " " + _tex_name(impl["impl"])
            sizes = ", ".join(_tex_name(p) for p in component["params"])
            order = _tex_math(impl["orderAtUse"]["math"]["latex"])
            lines.extend([rf"{title} & {sizes} & {order}\\*",
                          r"\multicolumn{3}{@{}L{\linewidth}@{}}{\emph{Cost}\nobreak\quad "
                          + _tex_math(impl["cost"]["latex"]) + r"}\\[.5em]"])
    lines.extend([r"\bottomrule\end{longtable}",
                  r"\begin{longtable}{@{}L{.21\linewidth}*{3}{L{.245\linewidth}}@{}}",
                  r"\toprule Algorithm & $W$ (work) & $L$ (latency) & $S$ (Component sum)\\",
                  r"\midrule\endhead"])
    for alg in report["algorithms"]:
        cells = [_tex_math(alg["metrics"][m]["order"]["math"]["latex"]) for m in METRICS]
        lines.append(" & ".join([_tex_name(alg["name"]), *cells]) + r"\\")
    lines.append(r"\bottomrule\end{longtable}")
    if decl:
        lines.extend([r"\normalsize", r"\section{Submission and premises}"])
        for label, key in (("Problem", "problem"), ("Theorem", "theorem"),
                           ("Circuit", "implementation")):
            lines.append(rf"\textbf{{{label}}}\quad " + _tex_name(decl[key]) + r"\par")
        oracles = ", ".join(map(_tex_name, decl["oracles"])) or "none"
        lines.append(r"\textbf{Oracles used}\quad " + oracles + r"\par")
        for req in decl["requirements"]:
            lines.extend([r"\needspace{5\baselineskip}", r"\medskip\textbf{Requirement}\quad "
                          + _tex_name(req["name"]) + r"\par"])
            if not req["premises"]:
                lines.append(r"No computational premise.\par")
            for premise in req["premises"]:
                lines.extend([_tex_name(premise["assumption"]) + r"\par\nobreak",
                              rf"\begin{{{env}}}", premise["term"], rf"\end{{{env}}}"])
    lines.extend([r"\end{document}", ""])
    return "\n".join(lines)


def _render_pdf(out: Path, timeout: float) -> Path:
    engine = shutil.which("xelatex") or shutil.which("lualatex")
    if not engine:
        raise Failure("environment", "--pdf requires xelatex or lualatex on PATH")
    cmd = [engine, "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
           "-file-line-error", "document.tex"]
    log = out / "document.log"
    pdf = out / "document.pdf"
    # Ignore stale TeX auxiliary files and publish only a completely rendered PDF.
    with tempfile.TemporaryDirectory(prefix=".sigaba-tex-", dir=out) as tmp:
        work = Path(tmp)
        shutil.copyfile(out / "document.tex", work / "document.tex")
        # LuaTeX needs a writable font cache even with a read-only home directory.
        env = {**os.environ, "TEXMFVAR": str(work.resolve())}
        for run_no in (1, 2):
            try:
                run = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, encoding="utf-8", errors="replace",
                                     timeout=timeout)
            except subprocess.TimeoutExpired as e:
                raise Failure("pdf", f"{engine} timed out on pass {run_no} after {timeout}s") from e
            except OSError as e:
                raise Failure("pdf", f"cannot run {engine}: {e}") from e
            hint = ""
            if (work / "document.log").is_file():
                (work / "document.log").replace(log)
                hint = f" See {log}."
            if run.returncode or not (work / "document.pdf").is_file():
                detail = run.stdout[-2000:]
                raise Failure("pdf", f"{engine} failed on pass {run_no}.{hint}\n{detail}")
        (work / "document.pdf").replace(pdf)
    return pdf


# ---------------------------------------------------------------------------- CLI


def _load(path: Path) -> dict:
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError) as e:
        raise Failure("usage", f"cannot read {path}: {e}") from e


def run_cost(args) -> tuple[int, dict]:
    steps = hasattr(args, "steps")
    index = args.steps if steps else args.defer_steps
    report = generate(_project(args.project), args.module, args.submission or args.implementation,
                      args.timeout, submission=args.submission is not None, exact=True,
                      step_index=index, defer_steps=args.defer_steps is not None,
                      nand=args.nand, steps=steps)
    status = 1 if report["errors"] else 0
    if args.json:
        return status, report
    output = cost_text(report)
    print("".join(c if c.isprintable() or c == "\n" else "?" for c in output))
    return status, {}


def dispatch(argv: list[str]) -> tuple[int, dict]:
    parser = Parser(prog="sigaba circuit", allow_abbrev=False,
                    description="Reports, web pages, Component diffs and scores of implementation circuits.")
    sub = parser.add_subparsers(dest="op")
    rep = sub.add_parser("report", help="generate report.json, document.tex and index.html")
    cost = sub.add_parser("cost", help="read certified NAND cost functions or inspect program steps")
    unit = cost.add_mutually_exclusive_group()
    unit.add_argument("--nand", action="store_true",
                      help="read certified NAND cost functions (default for --submission)")
    unit.add_argument("--steps", nargs="?", type=int, metavar="N", default=argparse.SUPPRESS,
                      help="inspect unranked program steps, optionally at index N")
    unit.add_argument("--defer-steps", type=int, metavar="N",
                      help="inspect source calls at index N, leaving Component steps symbolic")
    chk = sub.add_parser("check-tex", help="compare a TeX file with a fresh report from Lean")
    chk.add_argument("document", type=Path)
    chk.add_argument("--verdict", type=Path, help="also compare the independently replayed formulas")
    for command in (rep, chk, cost):
        command.add_argument("--project", type=Path)
        command.add_argument("--module", required=True, help="Lean module declaring the selected object")
        target = command.add_mutually_exclusive_group(required=True)
        target.add_argument("--implementation", help="fully qualified Implementation")
        target.add_argument("--submission", help="closed DSL theorem supplying the circuit and premises")
        command.add_argument("--timeout", type=float, default=900)
        command.add_argument("--json", action="store_true")
    rep.add_argument("--out", type=Path, required=True, help="output directory")
    rep.add_argument("--previous", type=Path, help="report.json of the previous version")
    rep.add_argument("--verdict", type=Path, help="JSON output of sigaba verify --json")
    rep.add_argument("--pdf", action="store_true", help="also render document.pdf with XeLaTeX or LuaLaTeX")
    dif = sub.add_parser("diff", help="compare the Components of two reports")
    dif.add_argument("old", type=Path)
    dif.add_argument("new", type=Path)
    dif.add_argument("--json", action="store_true")
    sco = sub.add_parser("score", help="select an ordered vector of certified NAND cost functions")
    sco.add_argument("report", type=Path, help="JSON from circuit cost --submission")
    sco.add_argument("--order", required=True, help="algorithm names in priority order")
    sco.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    if args.op == "cost":
        return run_cost(args)
    if args.op in ("report", "check-tex"):
        report = generate(_project(args.project), args.module, args.submission or args.implementation,
                          args.timeout, submission=args.submission is not None)
        if args.op == "check-tex":
            try:
                actual = args.document.read_bytes()
            except OSError as e:
                raise Failure("usage", f"cannot read {args.document}: {e}") from e
            if args.verdict:
                verdict = _load(args.verdict)
                if not args.submission or not isinstance(verdict, dict) or verdict.get("verdict") != "verified":
                    raise Failure("usage", "--verdict needs a verified submission")
                _evidence(report, verdict)
            expected = latex_document(report).encode("utf-8")
            if actual != expected:
                raise Failure("report", "TeX differs from the document generated from Lean")
            return (1 if report["errors"] else 0), dict(matches=True, errors=report["errors"],
                                                       paper=report["paper"]["mode"],
                                                       comparedVerdict=bool(args.verdict))
        previous = _load(args.previous) if args.previous else None
        verdict = _load(args.verdict) if args.verdict else None
        out = args.out
        out.mkdir(parents=True, exist_ok=True)
        report["latex"] = latex_document(report)
        rendered = page(report, previous, verdict)
        (out / "report.json").write_text(json.dumps(report, sort_keys=True, separators=(",", ":"),
                                                    ensure_ascii=False), encoding="utf-8")
        (out / "document.tex").write_text(report["latex"], encoding="utf-8")
        (out / "index.html").write_text(rendered, encoding="utf-8")
        changes = diff(previous, report)
        (out / "component-diff.json").write_text(json.dumps(changes, indent=1))
        result = dict(out=str(out), errors=report["errors"], toReview=changes["toReview"],
                      orders={a["name"]: {m: {k: a["metrics"][m]["order"].get(k) for k in ("d", "e")}
                                          for m in METRICS} for a in report["algorithms"]})
        if args.pdf:
            result["pdf"] = str(_render_pdf(out, args.timeout))
        return (1 if report["errors"] else 0), result
    if args.op == "diff":
        return 0, diff(_load(args.old), _load(args.new))
    if args.op == "score":
        try:
            return 0, score(_load(args.report), parse_order(args.order))
        except ValueError as e:
            raise Failure("usage", str(e)) from e
    parser.print_help()
    return 0, {}
