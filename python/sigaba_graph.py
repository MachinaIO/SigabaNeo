"""`sigaba graph`: reports, web pages, IR diffs and scores of implementation graphs.

The report is computed by Lean (`SigabaNeoStd.Graph.Report`) from the implementation's Lean data;
this module only lays it out. It runs `lake env lean` in the caller's Lake project like
`lake build` does, without the isolation of `sigaba verify`, and gives no proof verdict.
"""

from __future__ import annotations

import argparse
import difflib
import html
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from sigaba_runtime import Failure

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
METRICS = ("work", "latency", "irSum")
SCHEMA = "sigaba-graph-report/2"
METRIC_LABELS = {"work": "W (work)", "latency": "L (latency)", "irSum": "S (IR sum)"}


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
             submission: bool = False) -> dict:
    """Ask Lean to resolve a graph directly or from a closed submission theorem."""
    kind = "submission" if submission else "implementation"
    for value, what in ((module, "module"), (implementation, kind)):
        if not NAME.fullmatch(value):
            raise Failure("usage", f"expected a Lean name for --{what}")
    if shutil.which("lake") is None:
        raise Failure("environment", "lake is not on PATH")
    with tempfile.TemporaryDirectory(prefix="sigaba-graph-") as tmp:
        script = Path(tmp) / "Report.lean"
        support, command = (("SubmissionReport", "#submission_report") if submission else
                            ("Report", "#graph_report"))
        # Checking the definitional equality of a large reduced graph consumes extra heartbeats.
        script.write_text(f"import {module}\nimport SigabaNeoStd.Graph.{support}\n"
                          f"set_option maxHeartbeats 800000 in\n{command} {implementation}\n")
        try:
            run = subprocess.run(["lake", "env", "lean", str(script)], cwd=project, text=True,
                                 capture_output=True, timeout=timeout)
        except subprocess.TimeoutExpired as e:
            raise Failure("report", "timed out while generating the report") from e
    for line in reversed(run.stdout.splitlines() if run.returncode == 0 else []):
        if line.startswith("{"):
            try:
                report = json.loads(line)
            except ValueError:
                continue
            if isinstance(report, dict) and report.get("schema") == SCHEMA:
                if submission:
                    decl = report.get("submission", {})
                    if decl.get("theorem") != implementation or decl.get("module") != module:
                        raise Failure("report", "select the module declaring the submission theorem")
                return report
    detail = (run.stderr or run.stdout).strip()[-2000:]
    raise Failure("report", f"Lean did not produce a report:\n{detail}")


# ---------------------------------------------------------------------------- diff


def _rows(report: dict, key: str) -> list[dict]:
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
    if section == "definitions":
        return item["source"].splitlines()
    if section == "sizes":
        return [item["math"]["latex"]]
    lines = [f"{key} {', '.join(item[key])}" for key in ("inputs", "outputs", "sizeParams", "bufParams")
             if key in item]
    for line in item["lines"]:
        lines.append("  " * line["depth"] + line["kind"] + " " + line["math"]["latex"])
    return lines


def _source_changes(old: dict, new: dict) -> list[dict]:
    """Text changes complement semantic IR hashes, including edits inside helpers."""
    changes = []
    for section in ("sizes", "algorithms", "subgraphs", "definitions"):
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
    """Compare the IRs of two reports. The hash of an IR covers the definitions it uses."""
    irs = diff_items(_rows(old or {}, "irs"), _rows(new, "irs"), compare_impl=True)
    review = [e for e in irs if e["status"] in ("new", "semantics")]
    return {"irs": irs, "toReview": len(review),
            "sourceChanges": _source_changes(old, new) if old is not None else []}


# ---------------------------------------------------------------------------- score


def pack(rates: list[dict | None]) -> int:
    """Each (d, e) in two decimal digits each, capped at 99; uncertified packs as 9999."""
    acc = 0
    for r in rates:
        if r is None or "d" not in r:
            acc = acc * 10000 + 9999
        else:
            acc = acc * 10000 + min(int(r["d"]), 99) * 100 + min(int(r["e"]), 99)
    return acc


def score(report: dict, order: list[str], algorithm: str | None = None) -> dict:
    for m in order:
        if m not in METRICS:
            raise Failure("usage", f"unknown metric {m}, expected some of {', '.join(METRICS)}")
    algs = [a for a in report["algorithms"] if algorithm in (None, a["name"])]
    if not algs:
        raise Failure("usage", f"no algorithm {algorithm}")
    algs.sort(key=lambda a: a["name"])  # Same order as Submission.score.
    rates = [a["metrics"][m]["order"] for a in algs for m in order]
    return {"score": pack(rates), "order": order, "algorithms": [a["name"] for a in algs],
            "rates": [{k: r[k] for k in ("d", "e")} if "d" in r else None for r in rates]}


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
input{font:inherit;padding:4px 6px;width:9em;background:var(--card);color:var(--fg);
border:1px solid var(--line);border-radius:4px}
details summary{cursor:pointer}
.steps{max-height:24rem;overflow:auto;line-height:1.65}
"""

CALC = """
(function(){
function ev(nodes,k){
  const v=[];
  for(const [op,a,b] of nodes){
    switch(op){
      case "const": v.push(BigInt(a)); break;
      case "kappa": v.push(k); break;
      case "var": v.push(0n); break; // Size.evalK uses the zero environment.
      case "add": v.push(v[a]+v[b]); break;
      case "mul": v.push(v[a]*v[b]); break;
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
        elif op == "pow2":
            rhs = f"<msup><mn>2</mn>{ref(node[1])}</msup>"
        else:
            rhs = f"<mo>⌈</mo><msub><mi>log</mi><mn>2</mn></msub>{ref(node[1])}<mo>⌉</mo>"
        rows.append(f"<div><math>{ref(i)}<mo>=</mo>{rhs}</math></div>")
    return (f'<p>Result <math>{ref(len(nodes) - 1)}</math></p>'
            f'<div class="steps">{"".join(rows)}</div>')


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
    state = "ok" if verified and decl else "muted" if verified else "bad"
    result = f'<span class="{state}">{html.escape(verdict["verdict"])}</span>'
    if not decl:
        result += ' <span class="muted">External result, no submission selected for this graph.</span>'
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
        return (f'Graph labels · <code>{html.escape(labels)}</code>'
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


def page(report: dict, previous: dict | None = None, verdict: dict | None = None) -> str:
    name = html.escape(report["name"])
    targets = {ir["name"]: _anchor("ir", ir["name"]) for ir in report["irs"]}
    targets.update({g["name"]: _anchor("sub", g["name"]) for g in report["subgraphs"]})
    changes = diff(previous, report)
    status = {e["name"]: e for e in changes["irs"]}
    errors = report.get("errors", [])
    parts = [f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{name}</title><style>{STYLE}</style></head><body><header>
<h1>{name}</h1><div class="muted">Generated by SigabaNeo from the implementation graph.
Every formula, line and cost on this page is computed from the Lean data. The meanings of the IRs
are shown as their Lean source.</div>
<nav><a href="#overview">Overview</a><a href="#algorithms">Algorithms</a><a href="#costs">Costs</a>
<a href="#assumptions">Assumptions</a><a href="#irs">IRs</a><a href="#definitions">Definitions</a>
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
                           ("implementation", "graph declaration")))
    parts.append(f"""<h2 id="overview">Overview</h2><div class="card"><table>
{identity}
<tr><th>implementation</th><td>{name}</td></tr>
<tr><th>vocabulary</th><td>version {report['vocabulary']}</td></tr>
<tr><th>static checks</th><td>{check}</td></tr>
<tr><th>supplied proof verdict</th><td>{ver}</td></tr></table></div>
<div class="card"><table><tr><th>algorithm</th>{''.join(f'<th>{METRIC_LABELS[m]}</th>' for m in METRICS)}</tr>
{rows}</table></div>""")

    # Algorithms
    parts.append('<h2 id="algorithms">Algorithms</h2><div class="card muted">Sizes: ' +
                 ", ".join(_m(s["math"]) for s in report["sizes"]) + "</div>")
    for a in report["algorithms"]:
        parts.append(f'<h3 id="{_anchor("alg", a["name"])}">{html.escape(a["name"])}'
                     f'<span class="muted"> ({html.escape(", ".join(a["inputs"]))}) → '
                     f'({html.escape(", ".join(a["outputs"]))})</span></h3>'
                     f'<div class="card">{_lines(a["lines"], targets)}</div>')
    for g in report["subgraphs"]:
        params = ", ".join(g["sizeParams"] + g["bufParams"])
        parts.append(f'<h3 id="{targets[g["name"]]}">Subgraph {html.escape(g["name"])}'
                     f'<span class="muted">({html.escape(params)})</span></h3>'
                     f'<div class="card">{_lines(g["lines"], targets)}</div>')

    # Costs
    parts.append("""<h2 id="costs">Costs</h2><div class="card">
<label>κ = <input id="kappa" type="number" min="1" value="128"></label>
<span class="muted"> Evaluates graph cost expressions with JavaScript. Program step counts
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

    # IRs
    ir_rows = []
    for ir in report["irs"]:
        st = status.get(ir["name"], {}).get("status", "new" if previous else "unchanged")
        ports = lambda ps: ", ".join(f"{html.escape(p['name'])}: {_m(p['count'])}×{_m(p['width'])}" for p in ps)
        uses = ", ".join(f"{html.escape(u['algorithm'])}:{u['line']}" for u in ir["uses"])
        impls = "<br>".join(
            (f'<span class="tag">{html.escape(i["impl"])}</span> ' if i["impl"] else "")
            + f'{_m(i["cost"])} <span class="muted">at use</span> {_rate(i["orderAtUse"])}'
            for i in ir["implementations"])
        ir_rows.append(
            f'<tr id="{targets[ir["name"]]}"><td>{html.escape(ir["name"])}<br>'
            f'<span class="muted">{ir["hash"]}</span></td><td>{_lean(ir["source"])}</td>'
            f'<td>params {html.escape(", ".join(ir["params"]))}<br>in {ports(ir["inputs"])}<br>'
            f'out {ports(ir["outputs"])}<br>random bits {_m(ir["rand"])}</td>'
            f'<td>{impls}</td>'
            f'<td>{uses or "—"}</td><td class="st-{st}">{STATUS_TEXT.get(st, st)}</td></tr>')
    parts.append(f"""<h2 id="irs">IRs</h2><div class="card"><table><tr><th>name</th><th>meaning</th>
<th>sizes and randomness</th><th>implementations and costs</th><th>used at</th><th>status</th></tr>{''.join(ir_rows)}
</table></div><div class="muted">IRs are identified by the hash of their Lean value without their name,
including the definitions they use. Review the meanings marked "new" or "meaning changed".
The overview identifies any supplied proof verdict.</div>""")

    # Definitions
    parts.append('<h2 id="definitions">Definitions</h2>')
    defs = report.get("definitions", [])
    if not defs:
        parts.append('<div class="card muted">The IRs use no other definition of the submission.</div>')
    for d in defs:
        parts.append(f'<h3 id="{_anchor("def", d["name"])}"><code>{html.escape(d["name"])}</code></h3>'
                     f'<div class="card">{_lean(d["source"])}</div>')

    # Guarantees
    parts.append("""<h2 id="guarantees">Guarantees</h2><div class="card"><table>
<tr><th>claim</th><th>status</th><th>basis</th></tr>
<tr><td>submission requirements</td><td>subject to the proof verdict and premises</td>
<td>Independent replay of the selected <code>Submission.Goal</code> with <code>sigaba verify</code></td></tr>
<tr><td>each IR implements its meaning at the stated step count</td><td>per-implementation obligation</td>
<td>The machine and tight bound in <code>Impl</code></td></tr>
<tr><td>certified orders of W, L and S</td><td>proved when present</td><td><code>Size.order_sound</code></td></tr>
<tr><td>graph work W</td><td>structural</td>
<td>IR cost expressions and glue. <code>Program.cost</code> uses exact steps and includes the description length.</td></tr>
<tr><td>latency</td><td>structural</td><td>computed from the graph; parallelism inside an IR is not counted</td></tr>
<tr><td>this page and the LaTeX document match the graph</td><td>by construction</td>
<td>generated deterministically from one printed form</td></tr>
<tr><td>the meanings of new or changed IRs are what is wanted</td><td>human review</td><td>their Lean source, above</td></tr>
<tr><td>the problem states what is wanted</td><td>human approval</td><td>problem review</td></tr>
<tr><td>binary implementations and running time</td><td>out of scope</td><td>costs count graph steps, not hardware time</td></tr>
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
            for e in changes["irs"] if e["status"] != "unchanged")
        patches = "".join(
            f'<details><summary>{e["section"]} · {html.escape(e["name"])} · {e["status"]}</summary>'
            f'{_lean(e["patch"])}</details>' for e in changes["sourceChanges"])
        parts.append(f"""<h2 id="comparison">Comparison with {html.escape(previous.get('name', 'the previous version'))}</h2>
<div class="card"><table><tr><th>algorithm</th><th>metric</th><th>before</th><th>after</th></tr>
{''.join(prow)}</table></div><div class="card"><table><tr><th>IR</th><th>change</th>
<th>previous name</th><th>previous meaning or cost</th><th>current meaning or cost</th></tr>
{drow or '<tr><td colspan=5>no change</td></tr>'}
</table></div><div class="muted">{changes['toReview']} IR meaning(s) to read.</div>
<h3>Changes to graph lines and Lean definitions</h3>
<div class="card">{patches or "No source changes."}</div>""")

    parts.append(f"</main><footer class='muted'><p>Schema {html.escape(report['schema'])}.</p>"
                 f"</footer><script>{CALC}</script></body></html>")
    return "".join(parts)


# ---------------------------------------------------------------------------- PDF

_TEX_PREAMBLE = r"""\usepackage[a4paper,margin=18mm]{geometry}
\usepackage{array,longtable,booktabs,needspace}
% Keep algorithmic's numbered list, but allow page breaks within an algorithm.
\newcommand{\GraphCaption}[1]{\refstepcounter{algorithm}\par\medskip
  \textbf{Algorithm \thealgorithm}\quad #1\par\nobreak}
\renewenvironment{algorithm}[1][]{\par\needspace{5\baselineskip}\let\caption\GraphCaption}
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


def latex_document(report: dict) -> str:
    """Retain Lean's pseudocode and apply a breakable layout to the printed report."""
    prefix, marker, _ = report["latex"].partition(r"\section{IRs}")
    if not marker or _TEX_PREAMBLE in prefix:
        return report["latex"]
    # Only adjust math in the generated sections, never inside a Lean source block.
    prefix = re.sub(r"\$([^$\n]*)\$", lambda m: _tex_math(m[1]), prefix)
    # A valid empty graph has no numbered statements. An empty LaTeX list is an error.
    prefix = prefix.replace("\\begin{algorithmic}[1]\n\\end{algorithmic}",
                            r"\textit{No operations.}\par")
    sources = report["irs"] + report["definitions"]
    decl = report.get("submission")
    terms = [p["term"] for r in (decl or {}).get("requirements", []) for p in r["premises"]]
    # The source is literal, including any line that looks like a TeX environment end.
    env = "LeanSource"
    while any(env in row["source"] for row in sources) or any(env in term for term in terms):
        env += "X"
    preamble = _TEX_PREAMBLE + "\n" + rf"\DefineVerbatimEnvironment{{{env}}}{{Verbatim}}{{}}"
    lines = [prefix.replace(r"\begin{document}", preamble + "\n" + r"\begin{document}\raggedright"),
             marker]
    for row in sources:
        title = ("IR " if "hash" in row else "") + _tex_name(row["name"])
        lines.extend([r"\needspace{5\baselineskip}", r"\medskip\textbf{" + title + r"}\par",
                      rf"\begin{{{env}}}", row["source"], rf"\end{{{env}}}"])

    # Give each formula a full-width row under the implementation it belongs to.
    lines.extend([r"\section{Costs}", r"\small",
                  r"\begin{longtable}{@{}L{.38\linewidth}L{.28\linewidth}L{.31\linewidth}@{}}",
                  r"\toprule IR and implementation & Sizes & Order at use\\\midrule\endhead"])
    for ir in report["irs"]:
        for impl in ir["implementations"]:
            title = _tex_name(ir["name"]) + " " + _tex_name(impl["impl"])
            sizes = ", ".join(_tex_name(p) for p in ir["params"])
            order = _tex_math(impl["orderAtUse"]["math"]["latex"])
            lines.extend([rf"{title} & {sizes} & {order}\\*",
                          r"\multicolumn{3}{@{}L{\linewidth}@{}}{\emph{Cost}\nobreak\quad "
                          + _tex_math(impl["cost"]["latex"]) + r"}\\[.5em]"])
    lines.extend([r"\bottomrule\end{longtable}",
                  r"\begin{longtable}{@{}L{.21\linewidth}*{3}{L{.245\linewidth}}@{}}",
                  r"\toprule Algorithm & $W$ (work) & $L$ (latency) & $S$ (IR sum)\\",
                  r"\midrule\endhead"])
    for alg in report["algorithms"]:
        cells = [_tex_math(alg["metrics"][m]["order"]["math"]["latex"]) for m in METRICS]
        lines.append(" & ".join([_tex_name(alg["name"]), *cells]) + r"\\")
    lines.append(r"\bottomrule\end{longtable}")
    if decl:
        lines.extend([r"\normalsize", r"\section{Submission and premises}"])
        for label, key in (("Problem", "problem"), ("Theorem", "theorem"),
                           ("Graph", "implementation")):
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


def dispatch(argv: list[str]) -> tuple[int, dict]:
    parser = Parser(prog="sigaba graph", allow_abbrev=False,
                    description="Reports, web pages, IR diffs and scores of implementation graphs.")
    sub = parser.add_subparsers(dest="op")
    rep = sub.add_parser("report", help="generate report.json, document.tex and index.html")
    rep.add_argument("--project", type=Path)
    rep.add_argument("--module", required=True, help="Lean module declaring the selected object")
    target = rep.add_mutually_exclusive_group(required=True)
    target.add_argument("--implementation", help="fully qualified Implementation")
    target.add_argument("--submission", help="closed DSL theorem supplying the graph and premises")
    rep.add_argument("--out", type=Path, required=True, help="output directory")
    rep.add_argument("--previous", type=Path, help="report.json of the previous version")
    rep.add_argument("--verdict", type=Path, help="JSON output of sigaba verify --json")
    rep.add_argument("--pdf", action="store_true", help="also render document.pdf with XeLaTeX or LuaLaTeX")
    rep.add_argument("--timeout", type=float, default=900)
    rep.add_argument("--json", action="store_true")
    dif = sub.add_parser("diff", help="compare the IRs of two reports")
    dif.add_argument("old", type=Path)
    dif.add_argument("new", type=Path)
    dif.add_argument("--json", action="store_true")
    sco = sub.add_parser("score", help="pack the orders of a report into one number")
    sco.add_argument("report", type=Path)
    sco.add_argument("--order", default="work,latency,irSum",
                     help="metrics in priority order, e.g. latency,work")
    sco.add_argument("--algorithm", help="one algorithm (default: all, sorted by name)")
    sco.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    if args.op == "report":
        report = generate(_project(args.project), args.module, args.submission or args.implementation,
                          args.timeout, submission=args.submission is not None)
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
        (out / "ir-diff.json").write_text(json.dumps(changes, indent=1))
        result = dict(out=str(out), errors=report["errors"], toReview=changes["toReview"],
                      orders={a["name"]: {m: {k: a["metrics"][m]["order"].get(k) for k in ("d", "e")}
                                          for m in METRICS} for a in report["algorithms"]})
        if args.pdf:
            result["pdf"] = str(_render_pdf(out, args.timeout))
        return (1 if report["errors"] else 0), result
    if args.op == "diff":
        return 0, diff(_load(args.old), _load(args.new))
    if args.op == "score":
        return 0, score(_load(args.report), [m for m in args.order.split(",") if m], args.algorithm)
    parser.print_help()
    return 0, {}
