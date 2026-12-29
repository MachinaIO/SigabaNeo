"""Independent verification for one named DSL submission or one problem snapshot."""

from __future__ import annotations

import json
import secrets
import tempfile
from pathlib import Path

from sigaba_project import (Project, compile_modules, lean_name, module_file, module_name,
                            select_project)
from sigaba_runtime import AXIOMS, CORE, LIB, Failure, Runtime, fingerprint, read_object

SNAPSHOT = "sigaba-problem-v1"
LIMIT = 128 << 20


def _snapshot(path: Path) -> dict:
    """The caller supplies the authority. The checksum identifies it, it does not grant approval."""
    doc = read_object(path, "approval", LIMIT)
    identity = doc.pop("approvalDigest", None)
    if doc.get("format") != SNAPSHOT or identity != fingerprint(doc):
        raise Failure("approval", "invalid approval reference or checksum")
    try:
        module_name(doc["module"])
        lean_name(doc["problem"])
        modules = doc["modules"]
        names = [module_name(m["module"]) for m in modules]
        if (not names or names[-1] != doc["module"] or len(set(names)) != len(names)
                or not all(isinstance(m["text"], str) and isinstance(m["source"], str)
                           and isinstance(m["package"], str) and isinstance(m["options"], dict)
                           and isinstance(m["imports"], list)
                           and all(module_name(i) for i in m["imports"]) for m in modules)
                or not all(isinstance(doc[k], str) for k in ("leanToolchain", "coreDigest",
                                                               "lockDigest"))):
            raise ValueError
    except (KeyError, TypeError, ValueError, Failure) as e:
        raise Failure("approval", "invalid approved source closure") from e
    return dict(doc, approvalDigest=identity)


def _approved_modules(runtime: Runtime, project: Project, snapshot: dict) -> list[dict]:
    if snapshot["coreDigest"] != runtime.core_digest or snapshot["leanToolchain"] != runtime.pin:
        raise Failure("approval", "reference requires a different Core or toolchain")
    if snapshot["lockDigest"] != project.locks:
        raise Failure("approval", "approved package pins differ", rejected=True)
    current = {m["module"]: m for m in project.modules}
    if project.modules[-1]["module"] in {m["module"] for m in snapshot["modules"]}:
        raise Failure("approval", "the submission must be outside the approved modules",
                      rejected=True)
    for item in snapshot["modules"]:
        name = item["module"]
        if current.get(name) != item:
            raise Failure("approval", f"approved source changed or absent: {name}", rejected=True)
    return snapshot["modules"]


def _validate(response: dict, request: dict) -> dict:
    """Only a complete response to this particular invocation can yield success."""
    def require(ok, detail):
        if not ok:
            raise Failure("evidence", "invalid checker evidence: " + detail)

    for key in ("requestId", "scope", "module", "theorem"):
        require(response.get(key) == request[key], key)
    if response.get("verdict") == "rejected":
        require(response.get("phase") in {"ownership", "binding", "replay", "axioms", "approval"}
                and isinstance(response.get("diagnostic"), str) and response["diagnostic"],
                "rejection")
        raise Failure(response["phase"], response["diagnostic"][:4096], rejected=True)
    expected = "checked_problem" if request["scope"] == "problem" else "verified"
    require(response.get("verdict") == expected, "verdict")
    for key in ("problem", "problemModule"):
        require(isinstance(response.get(key), str) and response[key], key)
        try:
            lean_name(response[key])
        except Failure:
            require(False, key)
        if request[key]:
            require(response[key] == request[key], key)
    axioms = response.get("axioms")
    require(isinstance(axioms, list) and all(isinstance(a, str) and a in AXIOMS for a in axioms)
            and len(set(axioms)) == len(axioms), "axioms")
    replay = response.get("replayed")
    count = response.get("replayedModules")
    require(type(count) is int and isinstance(replay, list) and all(isinstance(m, str) for m in replay)
            and len(set(replay)) == count == len(replay) and request["module"] in replay
            and response["problemModule"] in replay
            and set(request["localModules"]).issubset(replay), "replay coverage")
    result = {key: response[key] for key in ("verdict", "problem", "problemModule", "axioms",
                                              "replayedModules", "replayed")}
    if expected == "verified":
        paper = response.get("paper")
        require(isinstance(paper, dict) and paper.get("mode") in ("trace", "equations")
                and isinstance(paper.get("pages"), list), "paper")
        if paper["mode"] == "trace":
            require(paper == {"mode": "trace", "pages": []}, "trace")
        else:
            require(isinstance(paper.get("parameters"), list)
                    and all(isinstance(f, str) and f for f in paper["parameters"]), "parameters")
            require(isinstance(paper.get("fixedSizes"), list)
                    and all(isinstance(p, list) and len(p) == 2
                            and all(isinstance(x, str) and x for x in p)
                            for p in paper["fixedSizes"]), "fixed sizes")
        for page in paper["pages"]:
            require(isinstance(page, dict) and isinstance(page.get("algorithm"), str)
                    and all(isinstance(page.get(k), bool) for k in ("positive", "interactive"))
                    and all(isinstance(page.get(k), list) and all(isinstance(x, str) and x
                            for x in page[k]) for k in ("arguments", "draws", "equations", "outputs", "inputs"))
                    and page["arguments"] and page["equations"] and page["outputs"], "paper page")
        if paper.get("model") == "fixed":
            require(paper["mode"] == "equations" and type(paper.get("index")) is int
                    and paper["index"] >= 0 and paper["pages"], "fixed circuit")
            for page in paper["pages"]:
                require(type(page.get("subcircuit")) is bool and page["algorithm"].isascii()
                        and page["algorithm"].isalpha()
                        and all(type(page.get(k)) is int and page[k] >= 0
                                for k in ("work", "span", "coins"))
                        and all(isinstance(page.get(k), str) and page[k]
                                for k in ("trace", "signature")), "fixed definition")
        result["paper"] = paper
    return result


def _check(runtime: Runtime, scratch: Path, library: Path, info: dict,
           modules: list[dict], problem: str, problem_module: str, approved: list[dict]) -> dict:
    request = dict(info, localModules=[m["module"] for m in modules],
                   approvedModules=[m["module"] for m in approved], problem=problem,
                   problemModule=problem_module)
    request["requestId"] = fingerprint([request, secrets.token_hex(32)])
    control = scratch / "request.json"
    control.write_text(json.dumps(request))
    driver = scratch / "Check.lean"
    driver.write_text("import SigabaNeo.Trusted.Check\n#sigaba_verify\n")
    result = scratch / "check"
    result.mkdir()
    runtime.run("checker", ["/lean/bin/lean", "/Check.lean"],
                readonly={"/modules": library, "/request.json": control, "/Check.lean": driver},
                writable={"/out": result}, search=runtime.lean_path + ":/modules")
    return _validate(read_object(result / "result.json", "evidence"), request)


def fixed_document(paper: dict) -> bytes:
    """Render the kernel's fixed specialization without invoking TeX."""
    if paper.get("model") != "fixed":
        raise Failure("paper", "expected a fixed-circuit submission")
    lines = [r"\documentclass[11pt]{article}", r"\usepackage{amsmath,amssymb,mathtools}",
             r"\usepackage[margin=28mm]{geometry}", r"\begin{document}",
             r"\section*{Construction at $\kappa=" + str(paper["index"]) + "$}",
             r"Each call uses fresh uniform bits. Static wiring is free. "
             r"Work counts two-input NAND gates with multiplicity."]
    for is_subcircuit in (False, True):
        pages = [p for p in paper["pages"] if p["subcircuit"] == is_subcircuit]
        if is_subcircuit and pages:
            lines.append(r"\section*{Subcircuits}")
        for page in pages:
            call = r"\mathsf{" + page["algorithm"] + "}(" + ", ".join(page["arguments"]) + ")"
            lines.append(r"\medskip\par\noindent $" + call + r"\colon " + page["signature"] + "$")
            rows = page["draws"] + page["equations"]
            rows.append(r"\text{return } " + ", ".join(page["outputs"]))
            lines += [r"\[\begin{gathered}", " \\\\\n".join(rows), r"\end{gathered}\]",
                      f"Work {page['work']} NAND, scheduled span {page['span']}, "
                      f"random bits {page['coins']}." + r"\par"]
    lines += [r"\section*{Circuit definitions}", r"\small\raggedright",
              r"Input wires are numbered from the last argument ($v_0$). "
              r"Sequential stages restart wire numbering. "
              r"A scan uses its first cell once, then its other cell on the remaining bits."]
    for page in paper["pages"]:
        trace = page["trace"].replace(",", r",\allowbreak ").replace("(", r"(\allowbreak ")
        lines.append(r"\medskip\par\textbf{" + page["algorithm"] + r"}\quad $" + trace + "$")
    lines.append(r"\end{document}")
    return ("\n".join(lines) + "\n").encode()


def run(*, project: Path | None, module: str, theorem: str = "", against: Path | None = None,
        problem: str = "", out: Path | None = None, grants: dict[str, Path] | None = None,
        timeout: float = 900, jobs: int = 1, core_example: bool = False,
        ledger: bool = False, write_tex: Path | None = None,
        check_tex: Path | None = None) -> tuple[int, dict]:
    """Run exactly once. No mutable consumer state is read after the source snapshot is taken."""
    scope = "problem" if out is not None else (
        "approved_problem" if against is not None else "submission")
    info = dict(scope=scope, module=module, theorem=theorem, approvedProblemMatched=None)
    try:
        module_name(module)
        if out is not None:
            lean_name(problem)
            if out.exists():
                raise Failure("snapshot", f"refusing to overwrite {out}")
        else:
            lean_name(theorem)
        snapshot = None
        if against is not None:
            snapshot = _snapshot(against)
            info["approvalDigest"] = snapshot["approvalDigest"]
            problem = snapshot["problem"]
        root = None if core_example else select_project(project)
        if root is not None:
            for path in (against, out):
                if path is not None and path.resolve().is_relative_to(root):
                    raise Failure("approval", "use an independent reference outside the project")
        runtime = Runtime(timeout)
        info.update(runtime.identity)
        with tempfile.TemporaryDirectory(prefix="sigaba-verify-") as tmp:
            scratch = Path(tmp)
            library = scratch / "modules"
            library.mkdir()
            modules, approved = [], []
            if root is None:
                if (snapshot or out or not module.startswith(("SigabaNeoDSL.", "SigabaNeoStd."))
                        or not (CORE / LIB / module_file(module).with_suffix(".olean")).is_file()):
                    raise Failure("selection", "expected a provisioned Core example or --project DIR")
                info.update(sourceDigest=runtime.core_digest, dependencyDigest=fingerprint(runtime.pins))
            else:
                source = Project(runtime, scratch, root, module, grants or {})
                modules = source.modules
                info.update(sourceDigest=source.source_digest, dependencyDigest=source.dependency_digest,
                            resolvedModulesDigest=fingerprint(modules))
                if snapshot:
                    approved = _approved_modules(runtime, source, snapshot)
            # Build the specification from the caller's own bytes, with no candidate inputs.
            # Each later compiler sees frozen imports, never the reference or earlier build dirs.
            frozen = {m["module"] for m in approved}
            compile_modules(runtime, scratch, library, approved, approved=True, jobs=jobs)
            remaining = [item for item in modules if item["module"] not in frozen]
            compile_modules(runtime, scratch, library, remaining, approved=False, jobs=jobs)
            owner = snapshot["module"] if snapshot else (module if out is not None else "")
            evidence = _check(runtime, scratch, library, info, modules, problem, owner, approved)
            if ledger and out is None:
                import sigaba_ledger
                elig = sigaba_ledger.check_compiled_submission(
                    runtime, module, theorem,
                    library=library if root is not None else None,
                    expected_problem=evidence["problem"],
                    expected_problem_module=evidence["problemModule"],
                    already_replayed=True,
                    local_modules=[m["module"] for m in modules] if root is not None else None,
                )
                info["ledgerEligible"] = bool(elig.get("eligible"))
                info["ledgerAssumptions"] = elig.get("assumptions", [])
                info["ledgerPremises"] = elig.get("premises", [])
                if not elig.get("eligible"):
                    reasons = list(elig.get("errors") or [])
                    for p in elig.get("premises", []):
                        if not p.get("eligible"):
                            reasons.append(
                                f"ineligible premise in {p.get('requirement')} on "
                                f"{p.get('ledgerId') or ('assumption #' + str(p.get('assumptionIndex')))}"
                            )
                    raise Failure(
                        "ledger",
                        "; ".join(reasons) or "submission is not eligible under AssumptionLedger",
                        rejected=True,
                    )
            if out is not None:
                doc = dict(format=SNAPSHOT, module=module, problem=problem, modules=modules,
                           leanToolchain=runtime.pin, coreDigest=runtime.core_digest,
                           lockDigest=source.locks)
                doc["approvalDigest"] = fingerprint(doc)
                contents = json.dumps(doc, ensure_ascii=False, indent=2).encode() + b"\n"
                if len(contents) > LIMIT:
                    raise Failure("snapshot", "snapshot exceeds 128 MiB")
                with out.open("xb") as f:
                    f.write(contents)
                info.update(approvalDigest=doc["approvalDigest"], snapshot=str(out))
            elif snapshot:
                info["approvedProblemMatched"] = True
            if write_tex is not None or check_tex is not None:
                document = fixed_document(evidence["paper"])
                if check_tex is not None and check_tex.read_bytes() != document:
                    raise Failure("paper", "TeX differs from the verified circuit", rejected=True)
                if write_tex is not None:
                    with write_tex.open("xb") as f:
                        f.write(document)
            return 0, {**info, **evidence}
    except Failure as e:
        status, phase, diagnostic = e.status, e.phase, str(e)
    except (OSError, KeyError, ValueError, TypeError, AttributeError, RecursionError) as e:
        status, phase, diagnostic = 2, "setup", f"{type(e).__name__}: {e}"
    if phase == "approval" and status == 1:
        info["approvedProblemMatched"] = False
    return status, dict(info, verdict="rejected" if status == 1 else "error",
                        phase=phase, diagnostic=diagnostic)


def report(result: dict) -> str:
    if result["verdict"] == "checked_problem":
        return (f"Problem snapshot for {result['problem']} written to {result['snapshot']}\n"
                f"Review before approval. SHA-256 {result['approvalDigest']}")
    if result["verdict"] != "verified":
        return f"{result['verdict']} ({result['phase']}): {result['diagnostic']}"
    scope = ("approved problem " + result["problem"] if result["approvedProblemMatched"]
             else "its own goal only (no approved problem supplied)")
    msg = (f"Verified {result['theorem']} in {result['module']} for {scope}.\n"
           f"Replayed {result['replayedModules']} modules. "
           f"Axioms: {', '.join(result['axioms']) or 'none'}")
    if result.get("ledgerEligible") is True:
        msg += f"\nAssumptionLedger: eligible ({len(result.get('ledgerPremises', []))} premise(s) checked)."
    return msg
