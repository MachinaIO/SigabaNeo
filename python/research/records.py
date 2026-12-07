"""The research protocol v2 records (docs/RESEARCH_PROTOCOL_V2.md): canonical JSON, goal
fingerprints, fenced blocks (`sigaba-goal-v2`, `sigaba-task-v2`, `sigaba-report-v1`,
`sigaba-summary-v2`), lease markers, validation, digests. Standard library only: `dag_tools.py`
uses it too."""

from __future__ import annotations

import hashlib
import json
import re
import uuid as _uuid
from pathlib import Path

import dag as D

MAX_BLOCK = 64 * 1024
BLOCK_VERSIONS = {"goal": "v2", "task": "v2", "report": "v1", "summary": "v2"}
KINDS = tuple(BLOCK_VERSIONS)
OUTCOMES = ("done", "unresolved", "blocked")
UUID_RE = re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}")
GOAL_NOTE = re.compile(r"goal-([0-9a-f]{64})")
TASK_NOTE = re.compile(r"task-([0-9a-f]{8})-[a-z0-9][a-z0-9-]{0,69}")
TASK_BRANCH = re.compile(r"research/([0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12})")


def canonical(obj) -> str:
    """UTF-8 canonical JSON: sorted keys, no whitespace. Floats are refused."""
    def check(x):
        if isinstance(x, float):
            raise ValueError("floats are not allowed in protocol identities")
        if isinstance(x, dict):
            for v in x.values():
                check(v)
        elif isinstance(x, list):
            for v in x:
                check(v)
    check(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def sha256(data: bytes | str) -> str:
    return hashlib.sha256(data.encode() if isinstance(data, str) else data).hexdigest()


def new_uuid() -> str:
    return str(_uuid.uuid4())


# -- goals ---------------------------------------------------------------------------------------

def goal_identity(goal: dict) -> dict:
    """The fields that make a goal's identity (title excluded)."""
    ident = {
        "schema": goal["schema"],
        "kind": goal["kind"],
        "roots": sorted(goal.get("roots", [])),
        "definitions": sorted(goal.get("definitions", [])),
        "objective": {
            "kind": goal["objective"]["kind"],
            "threshold": goal["objective"].get("threshold"),
        },
        "policy": {
            "forbidden_routes": sorted(goal.get("policy", {}).get("forbidden_routes", [])),
            "intent": goal.get("policy", {}).get("intent", ""),
        },
        "parent": goal.get("parent"),
    }
    if goal.get("params") is not None:
        ident["params"] = goal["params"]
    return ident


def goal_fingerprint(goal: dict) -> str:
    return sha256(canonical(goal_identity(goal)))


def goal_note(goal: dict) -> tuple[str, str]:
    """The path and text of a goal's note."""
    fp = goal_fingerprint(goal)
    refs = sorted(set(goal.get("roots", [])) | set(goal.get("definitions", [])))
    lines = [
        "---",
        f"title: {goal_title_line(goal['title'])}",
        "tags: [research-goal]",
        f"refs: [{', '.join(refs)}]",
        "---",
        "",
        f"# Research goal: {goal['title']}",
        "",
        f"Fingerprint `{fp}`. The contract below is data; the Lean nodes in `roots` and "
        "`definitions` fix its meaning. `policy` is a research policy, not a Lean-verified "
        "property.",
        "",
        render_block("goal", goal),
        "",
    ]
    return f"dag/Notes/goal-{fp}.md", "\n".join(lines)


def goal_title_line(title: str) -> str:
    t = " ".join(title.split()).replace('"', "'")[:190]
    return f'"{t}"'


def goal_note_problems(path: str, text: str) -> list[str]:
    """What is wrong with a note tagged `research-goal` (R5)."""
    m = re.fullmatch(r"dag/Notes/(.*)\.md", path)
    try:
        meta, body = D.front_matter(text)
    except ValueError as e:
        return [str(e)]
    blocks = find_blocks(body, "goal")
    if len(blocks) != 1:
        return [f"a goal note has exactly one `sigaba-goal-v2` block (found {len(blocks)})"]
    goal, err = blocks[0]
    if err:
        return [err]
    probs = validate("goal", goal)
    if probs:
        return probs
    kind = goal["kind"]
    if kind == "statement":
        if not goal.get("roots"):
            probs.append("a `statement` goal must name at least one root proposition in `roots`")
        if goal["objective"]["kind"] not in ("prove", "refute", "decide"):
            probs.append("a `statement` goal must have `objective.kind` in `prove`, `refute`, or `decide`")
        if goal["objective"].get("threshold") is not None:
            probs.append("a `statement` goal must have `objective.threshold = null`")
    if kind == "primitive":
        if not goal.get("definitions"):
            probs.append("a `primitive` goal must name its primitive definition in `definitions`")
        if goal["objective"]["kind"] != "minimize_cost":
            probs.append("a `primitive` goal must have `objective.kind = minimize_cost`")
    if kind == "assumption":
        if not goal.get("definitions"):
            probs.append("an `assumption` goal must name its assumption definition in `definitions`")
        if goal["objective"]["kind"] != "lower_strength":
            probs.append("an `assumption` goal must have `objective.kind = lower_strength`")
    fp = goal_fingerprint(goal)
    if not m or m.group(1) != f"goal-{fp}":
        probs.append(f"the file of this goal is dag/Notes/goal-{fp}.md")
    refs = sorted(set(goal.get("roots", [])) | set(goal.get("definitions", [])))
    if sorted(meta.get("refs", [])) != refs:
        probs.append("`refs` must be exactly the goal's roots and definitions")
    return probs


def summary_note_problems(text: str) -> list[str]:
    try:
        _, body = D.front_matter(text)
    except ValueError as e:
        return [str(e)]
    blocks = find_blocks(body, "summary")
    if len(blocks) > 1:
        return ["at most one `sigaba-summary-v2` block"]
    if not blocks:
        return []
    obj, err = blocks[0]
    return [err] if err else validate("summary", obj)


# -- blocks --------------------------------------------------------------------------------------

def block_tag(kind: str) -> str:
    return f"sigaba-{kind}-{BLOCK_VERSIONS[kind]}"


def render_block(kind: str, obj: dict) -> str:
    return f"```{block_tag(kind)}\n{json.dumps(obj, indent=1, ensure_ascii=False)}\n```"


BLOCK = re.compile(r"^```sigaba-([a-z]+)-(v\d+)[ \t]*\n(.*?)^```[ \t]*$", re.S | re.M)


def find_blocks(text: str, kind: str) -> list[tuple[dict | None, str | None]]:
    """Every fenced `sigaba-<kind>-<ver>` block of `text`, parsed: (object, None) or (None, error)."""
    want_ver = BLOCK_VERSIONS[kind]
    tag = block_tag(kind)
    out = []
    for m in BLOCK.finditer(text or ""):
        if m.group(1) != kind or m.group(2) != want_ver:
            continue
        raw = m.group(3)
        if len(raw) > MAX_BLOCK:
            out.append((None, f"a {tag} block is larger than {MAX_BLOCK} bytes"))
            continue
        try:
            obj = json.loads(raw)
        except json.JSONDecodeError as e:
            out.append((None, f"{tag}: not JSON: {e}"))
            continue
        if not isinstance(obj, dict):
            out.append((None, f"{tag}: not an object"))
            continue
        out.append((obj, None))
    return out


def one_block(text: str, kind: str) -> dict | None:
    """The single valid block of `kind` in `text`, or None."""
    blocks = find_blocks(text, kind)
    if len(blocks) != 1 or blocks[0][1]:
        return None
    obj = blocks[0][0]
    return obj if not validate(kind, obj) else None


_SCHEMAS: dict[str, dict] = {}


def validate(kind: str, obj) -> list[str]:
    if kind not in _SCHEMAS:
        _SCHEMAS[kind] = D.schema(f"research-{kind}")
    errs = D.validate(obj, _SCHEMAS[kind], block_tag(kind))
    if kind == "task" and isinstance(obj, dict) and isinstance(obj.get("related"), list):
        for i, item in enumerate(obj["related"]):
            if isinstance(item, dict) and not item.get("task") and not item.get("prop"):
                errs.append(f"{block_tag(kind)}.related[{i}]: must specify `task` or `prop`")
    if kind == "report" and isinstance(obj, dict) and not errs:
        max_pub = MAX_BLOCK - 2048
        try:
            raw_len = len(render_block("report", obj).encode("utf-8"))
        except UnicodeEncodeError as e:
            errs.append(f"{block_tag(kind)}: invalid UTF-8 in report: {e}")
        else:
            if raw_len > max_pub:
                errs.append(f"{block_tag(kind)}: rendered report block is {raw_len} bytes (max {max_pub})")
    return errs


# -- markers -------------------------------------------------------------------------------------

def task_marker(task_id: str) -> str:
    return f"<!-- sigaba-task-v2 {task_id} -->"


def lease_marker(active_until: str) -> str:
    return f"<!-- sigaba-lease {active_until} -->"


TASK_MARKER = re.compile(r"<!-- sigaba-task-v2 (\S+) -->")
LEASE_MARKER = re.compile(r"<!-- sigaba-lease (\S+) -->")


# -- digests -------------------------------------------------------------------------------------

def bundle_digest(root: Path) -> str:
    """The digest of an authoring bundle: sha256 over the sorted (path, sha256(content)) of every
    regular file under `root/dag`. Symbolic links make it fail."""
    items = []
    base = root / "dag"
    for p in sorted(base.rglob("*")) if base.is_dir() else []:
        if p.is_symlink():
            raise ValueError(f"{p}: symbolic links are not allowed in a bundle")
        if p.is_file():
            items.append([str(p.relative_to(root)), sha256(p.read_bytes())])
    return sha256(canonical(items))


def files_digest(files: dict[str, bytes]) -> str:
    return sha256(canonical(sorted([k, sha256(v)] for k, v in files.items())))


def slugify(text: str, n: int = 50) -> str:
    s = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return (s[:n].rstrip("-") or "summary")
