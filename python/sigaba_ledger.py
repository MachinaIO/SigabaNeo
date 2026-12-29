"""Check a submission's eligibility against the independent AssumptionLedger package."""

from __future__ import annotations

import json
import secrets
import shutil
import tempfile
from pathlib import Path

from sigaba_project import (Project, compile_modules, lean_name, module_file, module_name,
                            select_project)
from sigaba_runtime import CORE, LIB, Failure, Runtime, fingerprint, read_object

LEDGER_DIR = CORE / "AssumptionLedger"
LEDGER_LIB = LEDGER_DIR / ".lake/build/lib/lean"
ELIGIBILITY_SCHEMA = "sigaba-ledger-eligibility/1"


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
