"""Audit the built AssumptionLedger once for CI and optionally check and save snapshots."""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "python"))

from sigaba_ledger import _run_lean_with_ledger  # noqa: E402
from sigaba_runtime import Failure, Runtime, fingerprint, read_object  # noqa: E402

SNAPSHOT_FORMAT = "sigaba-assumption-ledger-snapshot-v1"


def load_base(path: Path) -> dict:
    doc = read_object(path, "ledger", 32 << 20)
    if doc.get("format") != SNAPSHOT_FORMAT:
        raise Failure("ledger", f"expected {SNAPSHOT_FORMAT} in {path.name}")
    recorded = doc.pop("ledgerDigest", None)
    if recorded != fingerprint(doc):
        raise Failure("ledger", "invalid base ledger snapshot checksum")
    return doc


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


def check_append(old: dict, cur: dict) -> dict:
    violations: list[str] = []

    old_h = old["heuristics"]
    cur_h = cur["heuristics"]
    old_a = old["assumptions"]
    cur_a = cur["assumptions"]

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

    return {
        "addedHeuristics": added_heuristics,
        "addedAssumptions": added_assumptions,
        "addedEntries": added_entries,
    }


def audit(*, base: Path | None, out: Path | None, timeout: float) -> dict:
    if out is not None and out.exists():
        raise Failure("snapshot", f"refusing to overwrite {out}")
    old = load_base(base) if base is not None else None
    report = _run_lean_with_ledger(
        Runtime(timeout),
        "import AssumptionLedger.Report\n#assumption_ledger_report\n",
        schema="sigaba-assumption-ledger/1",
    )
    if report.get("ok") is not True:
        raise Failure("ledger", "; ".join(report.get("errors") or ["ledger audit failed"]), rejected=True)
    changes = check_append(old, report) if old is not None else None
    doc = {
        "format": SNAPSHOT_FORMAT,
        "heuristics": report["heuristics"],
        "assumptions": report["assumptions"],
    }
    doc["ledgerDigest"] = fingerprint(doc)
    if out is not None:
        out.parent.mkdir(parents=True, exist_ok=True)
        with out.open("xb") as f:
            f.write(json.dumps(doc, ensure_ascii=False, indent=2).encode() + b"\n")
    return dict(ok=True, ledgerDigest=doc["ledgerDigest"], assumptions=len(doc["assumptions"]),
                heuristics=len(doc["heuristics"]), changes=changes)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--base", type=Path, help="compare with a checksummed base snapshot")
    parser.add_argument("--out", type=Path, help="write a new snapshot after all checks pass")
    parser.add_argument("--timeout", type=float, default=900)
    args = parser.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("expected a positive finite timeout")
    try:
        result = audit(**vars(args))
    except Failure as exc:
        print(exc, file=sys.stderr)
        return exc.status
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
