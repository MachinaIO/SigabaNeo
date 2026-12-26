"""Interface to the independent `AssumptionLedger` package: audit, append-only CI check and
ledger-backed submission eligibility."""

from __future__ import annotations

import argparse
import json
import math
import secrets
import shutil
import tempfile
from pathlib import Path

from sigaba_project import (Project, compile_modules, lean_name, module_file, module_name,
                            select_project)
from sigaba_runtime import CORE, LIB, Failure, Runtime, fingerprint, read_object

LEDGER_DIR = CORE / "AssumptionLedger"
LEDGER_LIB = LEDGER_DIR / ".lake/build/lib/lean"
REPORT_SCHEMA = "sigaba-assumption-ledger/1"
SNAPSHOT_FORMAT = "sigaba-assumption-ledger-snapshot-v1"
ELIGIBILITY_SCHEMA = "sigaba-ledger-eligibility/1"
APPEND_SCHEMA = "sigaba-ledger-append-check/1"


class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise Failure("usage", message)


def _ensure_ledger_built(runtime: Runtime):
    if not (LEDGER_LIB / "AssumptionLedger/Report.olean").is_file():
        raise Failure(
            "environment",
            "AssumptionLedger is not built; run `lake -d AssumptionLedger build` in Core first",
        )


def _run_lean_with_ledger(runtime: Runtime, script_body: str, *,
                          schema: str,
                          extra_readonly: dict[str, Path] | None = None,
                          extra_search: str = "") -> dict:
    _ensure_ledger_built(runtime)
    with tempfile.TemporaryDirectory(prefix="sigaba-ledger-") as tmp:
        scratch = Path(tmp)
        driver = scratch / "LedgerDriver.lean"
        driver.write_text(script_body)
        out_dir = scratch / "out"
        out_dir.mkdir()
        ro = {"/ledger": LEDGER_LIB, "/LedgerDriver.lean": driver}
        if extra_readonly:
            ro.update(extra_readonly)
        search = runtime.lean_path + ":/ledger" + (f":{extra_search}" if extra_search else "")
        runtime.run(
            "ledger",
            ["/lean/bin/lean", "/LedgerDriver.lean"],
            readonly=ro,
            writable={"/out": out_dir},
            search=search,
        )
        obj = read_object(out_dir / "result.json", "ledger")
        if obj.get("schema") != schema:
            raise Failure("ledger", f"unexpected ledger schema: {obj.get('schema')}")
        return obj


def status(*, timeout: float = 900) -> tuple[int, dict]:
    """Audit `AssumptionLedger` inside the bubblewrap sandbox and return its JSON report."""
    runtime = Runtime(timeout)
    report = _run_lean_with_ledger(
        runtime,
        "import AssumptionLedger.Report\n#assumption_ledger_report\n",
        schema=REPORT_SCHEMA,
    )
    if not report.get("ok"):
        errors = "; ".join(report.get("errors") or ["ledger audit failed"])
        raise Failure("ledger", errors, rejected=True)
    return 0, report


def snapshot(*, out: Path, timeout: float = 900) -> tuple[int, dict]:
    """Write a checksummed snapshot of `AssumptionLedger` for append-only CI checks."""
    if out.exists():
        raise Failure("snapshot", f"refusing to overwrite {out}")
    _, report = status(timeout=timeout)
    doc = {
        "format": SNAPSHOT_FORMAT,
        "heuristics": report["heuristics"],
        "assumptions": report["assumptions"],
    }
    doc["ledgerDigest"] = fingerprint(doc)
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("xb") as f:
        f.write(json.dumps(doc, ensure_ascii=False, indent=2).encode() + b"\n")
    return 0, {
        "verdict": "ledger_snapshot",
        "snapshot": str(out),
        "ledgerDigest": doc["ledgerDigest"],
        "assumptions": len(doc["assumptions"]),
        "heuristics": len(doc["heuristics"]),
    }


def _load_base_ledger(path: Path) -> dict:
    doc = read_object(path, "ledger", 32 << 20)
    if doc.get("format") == SNAPSHOT_FORMAT:
        recorded = doc.pop("ledgerDigest", None)
        if recorded != fingerprint(doc):
            raise Failure("ledger", "invalid base ledger snapshot checksum")
        return doc
    if doc.get("schema") == REPORT_SCHEMA:
        return doc
    raise Failure("ledger", f"expected {SNAPSHOT_FORMAT} or {REPORT_SCHEMA} in {path.name}")


def _check_unique(items: list[dict], key: str, label: str, violations: list[str]):
    seen: set[str] = set()
    for item in items:
        val = item.get(key)
        if not isinstance(val, str) or not val:
            violations.append(f"missing {key} in {label}")
            continue
        if val in seen:
            violations.append(f"duplicate {key} `{val}` in {label}")
        seen.add(val)


def check_append(*, base: Path, timeout: float = 900) -> tuple[int, dict]:
    """Verify that the current `AssumptionLedger` is a pure append-only extension of `base`."""
    old = _load_base_ledger(base)
    _, cur = status(timeout=timeout)
    violations: list[str] = []

    old_h = old.get("heuristics", [])
    cur_h = cur.get("heuristics", [])
    old_a = old.get("assumptions", [])
    cur_a = cur.get("assumptions", [])

    _check_unique(old_h, "id", "base heuristics", violations)
    _check_unique(cur_h, "id", "current heuristics", violations)
    _check_unique(old_a, "id", "base assumptions", violations)
    _check_unique(cur_a, "id", "current assumptions", violations)
    _check_unique(old_a, "definitionHash", "base assumptions", violations)
    _check_unique(cur_a, "definitionHash", "current assumptions", violations)
    for a in cur_a:
        _check_unique(a.get("entries", []), "id", f"entries of {a.get('id')}", violations)

    if len(cur_h) < len(old_h):
        violations.append("approved heuristics were deleted from AssumptionLedger")
    for idx, oh in enumerate(old_h[:len(cur_h)]):
        ch = cur_h[idx]
        if oh.get("id") != ch.get("id") or oh.get("hash") != ch.get("hash"):
            violations.append(
                f"approved heuristic #{idx} ({oh.get('id')}) was modified or reordered"
            )

    cur_as_by_id = {a["id"]: a for a in cur_a if isinstance(a.get("id"), str)}
    added_entries: dict[str, list[str]] = {}
    for oa in old_a:
        aid = oa["id"]
        ca = cur_as_by_id.get(aid)
        if ca is None:
            violations.append(f"frozen assumption {aid} was removed from AssumptionLedger")
            continue
        if oa.get("definitionHash") != ca.get("definitionHash"):
            violations.append(
                f"frozen assumption {aid} changed definitionHash "
                f"({oa.get('definitionHash')} -> {ca.get('definitionHash')})"
            )
        oe_list = oa.get("entries", [])
        ce_list = ca.get("entries", [])
        if len(ce_list) < len(oe_list):
            violations.append(f"attack entries were deleted from {aid}")
            continue
        for idx, oe in enumerate(oe_list):
            ce = ce_list[idx]
            for key in ("id", "heuristics", "unconditional", "costHash"):
                if oe.get(key) != ce.get(key):
                    violations.append(
                        f"existing attack entry {aid}[{idx}] ({oe.get('id')}) modified field {key}"
                    )
        extra = [e["id"] for e in ce_list[len(oe_list):]]
        if extra:
            added_entries[aid] = extra

    old_a_ids = {a["id"] for a in old_a}
    added_assumptions = [a["id"] for a in cur_a if a["id"] not in old_a_ids]
    added_heuristics = [h["id"] for h in cur_h[len(old_h):]]

    if violations:
        raise Failure("ledger", "; ".join(violations), rejected=True)

    return 0, {
        "schema": APPEND_SCHEMA,
        "verdict": "append_only_ok",
        "ok": True,
        "addedHeuristics": added_heuristics,
        "addedAssumptions": added_assumptions,
        "addedEntries": added_entries,
    }


def _validate_eligibility_response(response: dict, *, request_id: str, module: str, theorem: str,
                                   expected_problem: str = "",
                                   expected_problem_module: str = "") -> dict:
    def require(ok: bool, detail: str):
        if not ok:
            raise Failure("evidence", "invalid ledger evidence: " + detail)

    require(response.get("requestId") == request_id, "requestId")
    require(response.get("module") == module, "module")
    require(response.get("submission") == theorem, "submission")
    require(isinstance(response.get("eligible"), bool), "eligible")
    require(isinstance(response.get("errors"), list), "errors")
    require(isinstance(response.get("assumptions"), list), "assumptions")
    require(isinstance(response.get("premises"), list), "premises")
    if response["eligible"] or response.get("problem"):
        require(isinstance(response.get("problem"), str) and bool(response["problem"]), "problem")
        lean_name(response["problem"])
    if response["eligible"] or response.get("problemModule"):
        require(isinstance(response.get("problemModule"), str) and bool(response["problemModule"]),
                "problemModule")
        module_name(response["problemModule"])
    if expected_problem and (response["eligible"] or response.get("problem")):
        require(response.get("problem") == expected_problem, "problem mismatch")
    if expected_problem_module and (response["eligible"] or response.get("problemModule")):
        require(response.get("problemModule") == expected_problem_module, "problemModule mismatch")
    return response


def check_compiled_submission(runtime: Runtime, module: str, theorem: str, *,
                              library: Path | None = None,
                              expected_problem: str = "",
                              expected_problem_module: str = "",
                              already_replayed: bool = False,
                              local_modules: list[str] | None = None) -> dict:
    """Evaluate `#assumption_ledger_check_request` in Bubblewrap on an already-compiled module
    directory `library` (or a provisioned Core/Ledger module when `library` is None) without
    elaborating or executing initializers from candidate modules."""
    module_name(module)
    lean_name(theorem)
    if library is not None and (module == "AssumptionLedger" or module.startswith("AssumptionLedger.")):
        raise Failure("resolution", f"module {module} shadows a pinned library")
    _ensure_ledger_built(runtime)
    request_id = fingerprint([module, theorem, expected_problem, expected_problem_module,
                              already_replayed, local_modules, secrets.token_hex(32)])
    with tempfile.TemporaryDirectory(prefix="sigaba-ledger-req-") as req_tmp:
        req_file = Path(req_tmp) / "request.json"
        req_file.write_text(json.dumps({
            "requestId": request_id,
            "module": module,
            "theorem": theorem,
            "skipReplay": bool(already_replayed),
            "expectLocal": bool(library is not None),
            "hasLocalList": bool(local_modules is not None),
            "localModules": list(local_modules) if local_modules is not None else [],
        }))
        extra_ro: dict[str, Path] = {"/request.json": req_file}
        if library is not None:
            olean_only = Path(req_tmp) / "modules"
            olean_only.mkdir()
            for olean in library.rglob("*.olean"):
                if olean.is_file() and not olean.is_symlink():
                    rel = olean.relative_to(library)
                    if rel.parts[0] in {"AssumptionLedger", "AssumptionLedger.olean"}:
                        raise Failure("resolution", f"module {rel} shadows a pinned library")
                    dest = olean_only / rel
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(olean, dest)
            extra_ro["/modules"] = olean_only
        extra_search = "/modules" if library is not None else ""
        response = _run_lean_with_ledger(
            runtime,
            "import AssumptionLedger.Report\n#assumption_ledger_check_request\n",
            schema=ELIGIBILITY_SCHEMA,
            extra_readonly=extra_ro,
            extra_search=extra_search,
        )
    return _validate_eligibility_response(
        response,
        request_id=request_id,
        module=module,
        theorem=theorem,
        expected_problem=expected_problem,
        expected_problem_module=expected_problem_module,
    )


def check_submission(*, project: Path | None, module: str, theorem: str,
                     grants: dict[str, Path] | None = None,
                     timeout: float = 900, jobs: int = 1) -> tuple[int, dict]:
    """Compile a candidate project in isolation (without requiring it to depend on
    `AssumptionLedger`) and check its submission premises against `AssumptionLedger`."""
    module_name(module)
    lean_name(theorem)
    runtime = Runtime(timeout)
    _ensure_ledger_built(runtime)
    builtin = (
        project is None
        and module.startswith(("SigabaNeoDSL.", "SigabaNeoStd."))
        and (CORE / LIB / module_file(module).with_suffix(".olean")).is_file()
    )
    if builtin:
        elig = check_compiled_submission(runtime, module, theorem, library=None)
    else:
        root = select_project(project)
        with tempfile.TemporaryDirectory(prefix="sigaba-ledger-sub-") as tmp:
            scratch = Path(tmp)
            library = scratch / "modules"
            library.mkdir()
            if root == LEDGER_DIR.resolve():
                elig = check_compiled_submission(runtime, module, theorem, library=None)
            else:
                source = Project(runtime, scratch, root, module, grants or {})
                compile_modules(runtime, scratch, library, source.modules,
                                approved=False, jobs=jobs)
                elig = check_compiled_submission(
                    runtime, module, theorem,
                    library=library,
                    local_modules=[m["module"] for m in source.modules],
                )
    if not elig.get("eligible"):
        reasons = list(elig.get("errors") or [])
        for p in elig.get("premises", []):
            if not p.get("eligible"):
                reasons.append(
                    f"ineligible premise in {p.get('requirement')} on "
                    f"{p.get('ledgerId') or ('assumption #' + str(p.get('assumptionIndex')))}"
                )
        diag = "; ".join(reasons) or "submission is not eligible under AssumptionLedger"
        return 1, {**elig, "verdict": "rejected", "phase": "ledger", "diagnostic": diag}
    return 0, {**elig, "verdict": "eligible"}


def report(result: dict) -> str:
    """Human-readable summary for `sigaba ledger` commands."""
    if result.get("verdict") == "ledger_snapshot":
        return (
            f"AssumptionLedger snapshot written to {result['snapshot']}\n"
            f"{result['assumptions']} assumptions, {result['heuristics']} approved heuristics. "
            f"SHA-256 {result['ledgerDigest']}"
        )
    if result.get("schema") == APPEND_SCHEMA:
        return (
            f"AssumptionLedger append-only check passed: "
            f"+{len(result['addedAssumptions'])} assumptions, "
            f"+{len(result['addedHeuristics'])} heuristics, "
            f"+{sum(len(v) for v in result['addedEntries'].values())} attack entries."
        )
    if result.get("schema") == ELIGIBILITY_SCHEMA:
        return (
            f"Eligible under AssumptionLedger: {result['submission']} (problem {result['problem']}, "
            f"{len(result['premises'])} premise(s) checked)."
        )
    if result.get("schema") == REPORT_SCHEMA:
        lines = [
            f"AssumptionLedger: {len(result['assumptions'])} frozen assumptions, "
            f"{len(result['heuristics'])} approved heuristics (ok={result['ok']})"
        ]
        for a in result["assumptions"]:
            lines.append(
                f"  - {a['id']} [{a['definitionHash']}]: {len(a['entries'])} attack entries"
            )
        return "\n".join(lines)
    return json.dumps(result, indent=2)


def dispatch(argv: list[str]) -> tuple[int, dict]:
    parser = Parser(
        prog="sigaba ledger",
        allow_abbrev=False,
        description="Inspect AssumptionLedger, verify append-only updates, or check submission eligibility.",
    )
    sub = parser.add_subparsers(dest="subcommand", required=True)

    st = sub.add_parser("status", allow_abbrev=False,
                        help="audit AssumptionLedger hashes, heuristics and axioms")
    st.add_argument("--timeout", type=float, default=900)
    st.add_argument("--json", action="store_true")

    sn = sub.add_parser("snapshot", allow_abbrev=False,
                        help="write a checksummed AssumptionLedger snapshot for CI")
    sn.add_argument("--out", type=Path, required=True)
    sn.add_argument("--timeout", type=float, default=900)
    sn.add_argument("--json", action="store_true")

    ca = sub.add_parser("check-append", allow_abbrev=False,
                        help="verify AssumptionLedger is an append-only extension of --base")
    ca.add_argument("--base", type=Path, required=True)
    ca.add_argument("--timeout", type=float, default=900)
    ca.add_argument("--json", action="store_true")

    cs = sub.add_parser("check-submission", allow_abbrev=False,
                        help="check a submission's premises against AssumptionLedger")
    cs.add_argument("--project", type=Path)
    cs.add_argument("--module", required=True)
    cs.add_argument("--theorem", required=True)
    cs.add_argument("--dependency", action="append", default=[], metavar="NAME=DIR")
    cs.add_argument("--timeout", type=float, default=900)
    cs.add_argument("-j", "--jobs", type=int, default=1,
                    help="maximum concurrent isolated module builds (default: 1)")
    cs.add_argument("--json", action="store_true")

    if not argv or argv[0] in {"-h", "--help"}:
        parser.print_help()
        return 0, {}

    args = parser.parse_args(argv)
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        raise Failure("usage", "expected a positive finite timeout")
    if args.subcommand == "status":
        return status(timeout=args.timeout)
    if args.subcommand == "snapshot":
        return snapshot(out=args.out, timeout=args.timeout)
    if args.subcommand == "check-append":
        return check_append(base=args.base, timeout=args.timeout)
    if args.jobs < 1:
        raise Failure("usage", "expected a positive number of jobs")
    grants: dict[str, Path] = {}
    for spec in args.dependency:
        name, _, directory = spec.partition("=")
        if not name or not directory or name in grants:
            raise Failure("usage", "expected one --dependency NAME=DIR per external package")
        grants[name] = Path(directory).resolve()
    return check_submission(
        project=args.project,
        module=args.module,
        theorem=args.theorem,
        grants=grants,
        timeout=args.timeout,
        jobs=args.jobs,
    )
