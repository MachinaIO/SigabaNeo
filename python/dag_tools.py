#!/usr/bin/env python3
"""The DAG's tools that run no Lean (docs/GITHUB_PLATFORM.md). Standard library only.

CI's trusted jobs (they never run code of a pull request):

    fetch     --repo O/R --base SHA --head SHA --out DIR
              the files the event's head commit adds, as data, through the API
    precheck  --dag BASE --fetched DIR --author LOGIN --out precheck.json
              who may submit, where, how much, the metadata and the notes
    check-result RESULT.json         the verifier's output against its schema
    decide    --precheck P --result R --dag BASE --author LOGIN --event E --out decision.json
    records   --result R --records DIR [--author --pr --commit --run]
              append the verified nodes to the records branch
    index     --dag DAG --records DIR --out DIR [--core CORE]
              statuses per environment, open leaves, needs port, search entries, std candidates
    reverify-plan --dag DAG --records DIR --env ID --out plan.json

Maintainers:

    std-manifest --tag TAG [--core CORE] --dag DAG     add a std release to env/std.json
    init DIR --core-url URL --core-rev REV --image IMG --owner LOGIN [--core-path PATH]
              a new DAG repository: layout, environment, meta, workflows, instructions
    import-server DATA_DIR --out DIR   the nodes of the retired server's database, as DAG files
    formalpedia --dag DAG --out DIR [--mirror DIR] [--env E] [--match RE] [--limit N]
              Formalpedia's new items, as DAG files (to open as a pull request)
"""

from __future__ import annotations

import argparse
import base64
import json
import os
import re
import sqlite3
import sys
import time
import urllib.request
from pathlib import Path

import dag as D
from research import records as RR

TEMPLATES = D.CORE / "templates" / "dag"


# -- fetch ---------------------------------------------------------------------------------------


def api(path: str, token: str | None, accept: str = "application/vnd.github+json"):
    req = urllib.request.Request("https://api.github.com" + path)
    req.add_header("Accept", accept)
    req.add_header("User-Agent", "sigaba-neo-dag-tools")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.loads(r.read())


# The compare API lists at most this many files; above it, `fetch` diffs the trees itself.
COMPARE_FILES = 300
# Above this many added files, contents come from one archive of `head` instead of one API call
# per blob (the token's rate limit would not allow thousands of calls).
BLOB_CALLS = 50


def tree_diff(repo: str, token: str | None, old: str, new: str) -> list[dict]:
    """The files that differ between commits `old` and `new`, as the compare API reports them
    (`filename`, `status` in added / removed / modified), from the commits' recursive trees."""
    def flat(sha: str) -> dict[str, dict]:
        root = api(f"/repos/{repo}/git/commits/{sha}", token)["tree"]["sha"]
        t = api(f"/repos/{repo}/git/trees/{root}?recursive=1", token)
        if t.get("truncated"):
            raise SystemExit("the commit's tree is too large to list")
        return {e["path"]: e for e in t.get("tree", []) if e.get("type") != "tree"}
    a, b = flat(old), flat(new)
    rows = []
    for path in sorted(set(a) | set(b)):
        if path not in a:
            rows.append({"filename": path, "status": "added"})
        elif path not in b:
            rows.append({"filename": path, "status": "removed"})
        elif (a[path]["sha"], a[path].get("mode")) != (b[path]["sha"], b[path].get("mode")):
            rows.append({"filename": path, "status": "modified"})
    return rows


def head_archive(repo: str, token: str | None, head: str) -> dict[str, bytes]:
    """The regular files of commit `head`, by path, read from its tarball (one request). Only
    regular members are read: links and other members are skipped, never followed. Contents are
    data."""
    import io
    import tarfile
    req = urllib.request.Request(f"https://api.github.com/repos/{repo}/tarball/{head}")
    req.add_header("Accept", "application/vnd.github+json")
    req.add_header("User-Agent", "sigaba-neo-dag-tools")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    with urllib.request.urlopen(req, timeout=600) as r:
        raw = r.read()
    files: dict[str, bytes] = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for m in tar:
            if not m.isreg() or "/" not in m.name:
                continue
            path = m.name.split("/", 1)[1]      # drop the archive's top directory
            if not D.classify(path):
                continue
            fh = tar.extractfile(m)
            if fh is not None:
                files[path] = fh.read()
    return files


def fetch(repo: str, out: Path, token: str | None, base: str, head: str) -> list[dict]:
    """The files that commit `head` changes against `base` (the event's commits, which do not
    move), with the content of the added ones under `out/files/<path>`, and the list in
    `out/files.json` with `head` as its revision. A file's mode and blob come from the tree entry
    of `head` itself: a symbolic link or a submodule is reported as such and not downloaded.
    Contents are data: nothing here interprets them."""
    for sha in (base, head):
        if not re.fullmatch(r"[0-9a-f]{40}", sha or ""):
            raise SystemExit(f"not a commit: {sha!r}")
    cmp = api(f"/repos/{repo}/compare/{base}...{head}", token)
    files = cmp.get("files", [])
    if len(files) >= COMPARE_FILES:
        # The compare API lists at most 300 files. A large pull request is listed from the full
        # trees of the merge base and of `head` instead (the same three-dot comparison).
        merge_base = (cmp.get("merge_base_commit") or {}).get("sha", "")
        if not re.fullmatch(r"[0-9a-f]{40}", merge_base):
            raise SystemExit("too many changed files, and no merge base to list them from")
        files = tree_diff(repo, token, merge_base, head)
    trees: dict[str, dict] = {}

    def tree(sha: str) -> dict:
        if sha not in trees:
            t = api(f"/repos/{repo}/git/trees/{sha}", token)
            trees[sha] = {e["path"]: e for e in t.get("tree", [])}
        return trees[sha]

    root = api(f"/repos/{repo}/git/commits/{head}", token)["tree"]["sha"]

    def entry(path: str) -> dict | None:
        node = {"type": "tree", "sha": root}
        for part in path.split("/"):
            if node.get("type") != "tree":
                return None
            node = tree(node["sha"]).get(part)
            if node is None:
                return None
        return node

    out.mkdir(parents=True, exist_ok=True)
    wanted = [f["filename"] for f in files if f["status"] == "added" and D.classify(f["filename"])]
    archive = head_archive(repo, token, head) if len(wanted) > BLOB_CALLS else None
    rows = []
    for f in files:
        row = {"filename": f["filename"], "status": f["status"]}
        if f["status"] == "added" and D.classify(f["filename"]):
            e = entry(f["filename"])
            row.update(type=(e or {}).get("type"), mode=(e or {}).get("mode"))
            if e is None or e["type"] != "blob" or e["mode"] not in ("100644", "100755"):
                rows.append(row)
                continue
            if archive is not None:
                data = archive.get(f["filename"])
                if data is None:
                    rows.append(row)
                    continue
            else:
                blob = api(f"/repos/{repo}/git/blobs/{e['sha']}", token)
                data = base64.b64decode(blob["content"]) if blob.get("encoding") == "base64" \
                    else blob["content"].encode()
            row["size"] = len(data)
            if len(data) <= D.LIMITS["file_bytes"]:
                dst = out / "files" / f["filename"]
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(data)
        rows.append(row)
    (out / "files.json").write_text(json.dumps({"revision": head, "files": rows}, indent=1) + "\n")
    return rows


# -- precheck ------------------------------------------------------------------------------------


WRITERS = ("admin", "maintain", "write")


def precheck(base: D.Dag, rows: list[dict], content: Path, author: str,
             revision: str | None = None, permission: str | None = None,
             branch: str | None = None, first_commit_msg: str | None = None,
             pr_ready: bool = True, records_dir: Path | None = None) -> dict:
    """Everything that can be decided without Lean: the author, R1 (task vs administrative PR),
    paths (only additions under `dag/`), sizes, metadata, notes, R4/R5, and imports."""
    trusted = base.trusted()
    problems: list[str] = []
    mode = trusted.get("mode")
    writer = mode == "collaborators" and permission in WRITERS
    accepted = mode == "open" or writer or author in trusted.get("accept", [])
    if not accepted:
        why = (f"@{author} has no write access to this repository (permission "
               f"{permission or 'unknown'})" if mode == "collaborators"
               else f"@{author} may not submit to this DAG yet")
        problems.append(f"{why} (meta/trusted.json); nothing of the pull request was run")
        return {"ok": False, "accepted": False, "automerge": False, "problems": problems,
                "added": [], "revision": revision}
    if not rows:
        problems.append("the pull request changes nothing")
    if len(rows) > D.LIMITS["files"]:
        problems.append(f"more than {D.LIMITS['files']} files")

    # R1: when branch metadata is supplied (CI), a PR adding under dag/ must be either a task PR
    # (branch `research/<uuid>` + valid `sigaba-task-v2` descriptor in its first commit) or an
    # administrative PR by a maintainer in meta/trusted.json.
    descriptor: dict | None = None
    if branch is not None:
        bm = RR.TASK_BRANCH.fullmatch(branch)
        if bm:
            tid = bm.group(1)
            desc = RR.one_block(first_commit_msg or "", "task")
            if desc is None:
                problems.append("R1: task branch `research/<uuid>` must carry a valid "
                                "`sigaba-task-v2` block in its first commit message")
            elif desc["task_id"] != tid:
                problems.append(f"R1: descriptor task_id {desc['task_id']} does not match branch "
                                f"research/{tid}")
            else:
                descriptor = desc
        else:
            maintainers = set(trusted.get("maintainers") or [])
            if author not in maintainers:
                problems.append(f"R1: non-task PRs adding under `dag/` require a maintainer "
                                f"in meta/trusted.json (branch `{branch}`)")

    total = 0
    added: dict[str, str] = {}
    for r in rows:
        f = r["filename"]
        if r["status"] != "added":
            problems.append(f"{f}: {r['status']}; a pull request may only add files (nodes are "
                            "never changed, renamed or deleted)")
            continue
        if r.get("type") != "blob" or r.get("mode") not in ("100644", "100755"):
            problems.append(f"{f}: not a regular file in the commit (type {r.get('type')}, "
                            f"mode {r.get('mode')})")
            continue
        if D.classify(f) is None:
            problems.append(f"{f}: not a path of the DAG's layout (dag/Definitions/Def_<name>, "
                            "dag/Solutions/<slug>/Sub_<id>, dag/Notes/<slug>.md)")
            continue
        size = r.get("size", 0)
        total += size
        if size > D.LIMITS["file_bytes"]:
            problems.append(f"{f}: larger than {D.LIMITS['file_bytes']} bytes")
            continue
        p = content / f
        if not p.is_file():
            problems.append(f"{f}: its content could not be fetched")
            continue
        try:
            added[f] = p.read_bytes().decode("utf-8")
        except UnicodeDecodeError:
            problems.append(f"{f}: not UTF-8")
    if total > D.LIMITS["total_bytes"]:
        problems.append(f"more than {D.LIMITS['total_bytes']} bytes in all")

    for f, text in added.items():
        kind, m = D.classify(f)
        if kind == "note" or f.endswith(".json"):
            continue
        js = f.removesuffix(".lean") + ".json"
        meta = None
        if js in added:
            try:
                meta = json.loads(added[js])
            except json.JSONDecodeError as e:
                problems.append(f"{js}: not JSON: {e}")
                continue
        mprobs = D.node_meta_problems(kind, f, meta, m)
        problems += [f"{f}: {p}" for p in mprobs]
        if mprobs or (meta is not None and not isinstance(meta, dict)):
            continue
        disproof = kind == "solution" and (meta or {}).get("proof_type") == "disprove"
        for i in D.imports_of(text):
            if p := D.import_problem(i, disproof):
                problems.append(f"{f}: {p}")
            elif i.startswith("Definitions."):
                if D.path_of(i) not in added and not (base.root / D.path_of(i)).exists():
                    problems.append(f"{f}: import {i}: no such node")
    for f in added:
        if f.endswith(".json") and f.removesuffix(".json") + ".lean" not in added:
            problems.append(f"{f}: a metadata file without its .lean file")

    # Notes: front matter, references, R4 (summary note on ready task PR), R5 (goals).
    known_props: set[str] | None = None
    base_status: D.EnvStatus | None = None
    if records_dir is not None:
        recs_map = D.read_records(records_dir)
        env = base.environment() or {"id": "local", "std": None}
        if any(recs_map.values()):
            base_status = D.status(base, recs_map, env)
            known_props = set(base_status.props)
    summary_notes: list[tuple[str, dict]] = []
    added_goals: list[dict] = []
    note_prop_refs: list[dict] = []
    for f, text in added.items():
        if not f.endswith(".md"):
            continue
        try:
            meta, body = D.front_matter(text)
        except ValueError as e:
            problems.append(f"{f}: {e}")
            continue
        problems += [f"{f}: {p}" for p in D.validate(meta, D.schema("note"), "front matter")]
        for ref in meta.get("refs", []) if isinstance(meta.get("refs"), list) else []:
            if not ref_exists(base, ref, added, known_props):
                problems.append(f"{f}: refs: {ref} does not exist")
            elif isinstance(ref, str) and ref.startswith("prop:"):
                note_prop_refs.append({"path": f, "ref": ref})
        sup = meta.get("supersedes")
        if isinstance(sup, str) and not ref_exists(base, f"note:{sup}", added, known_props):
            problems.append(f"{f}: supersedes: no note {sup}")
        tags = meta.get("tags", []) if isinstance(meta.get("tags"), list) else []
        slug_name = D.classify(f)[1].group(1)
        if "research-goal" in tags:
            gprobs = RR.goal_note_problems(f, text)
            problems += [f"{f}: {p}" for p in gprobs]
            if not gprobs:
                gb = RR.one_block(body, "goal")
                if gb:
                    added_goals.append({"path": f, "goal": gb})
                    if gb.get("kind") in ("primitive", "assumption"):
                        if not D.resolve_goal_anchors(base, gb, st=base_status, added=added,
                                                      require_verified_base=base_status is not None):
                            problems.append(
                                f"{f}: R5: `{gb['kind']}` goal must name at least one `{gb['kind']}` "
                                f"definition in `definitions` (verified declaration in records or new definition in this PR)"
                            )
        elif RR.GOAL_NOTE.fullmatch(slug_name):
            problems.append(f"{f}: a note named goal-<fingerprint> must be tagged research-goal")
        if "research-summary" in tags:
            sprobs = RR.summary_note_problems(text)
            problems += [f"{f}: {p}" for p in sprobs]
            if not sprobs:
                sb = RR.one_block(body, "summary")
                if sb:
                    summary_notes.append((slug_name, sb))
    if descriptor is not None and pr_ready:
        id8 = descriptor["task_id"][:8]
        matching = [(sn, sb) for sn, sb in summary_notes
                    if sn.startswith(f"task-{id8}-")
                    and sb.get("task_id") == descriptor["task_id"]
                    and sb.get("goal") == descriptor["goal"]]
        if len(summary_notes) != 1 or len(matching) != 1:
            problems.append(f"R4: ready task PR must add exactly one summary note "
                            f"`dag/Notes/task-{id8}-<slug>.md` naming task {descriptor['task_id']} "
                            f"and goal {descriptor['goal'][:12]} "
                            f"(found {len(summary_notes)} summary note(s), {len(matching)} matching)")
    automerge = writer or author in trusted.get("automerge", [])
    return {"ok": not problems, "accepted": True, "automerge": automerge,
            "problems": problems, "added": sorted(added), "revision": revision,
            "descriptor": descriptor, "goals": added_goals, "note_prop_refs": note_prop_refs}


def ref_exists(base: D.Dag, ref: str, added: dict, known_props: set[str] | None = None) -> bool:
    if base.resolve_ref(ref, known_props) is not None:
        return True
    m = D.REF.fullmatch(ref)
    if not m:
        return False
    if m.group(1) == "definition":
        return f"dag/Definitions/Def_{m.group(2)}.lean" in added
    if m.group(1) == "prop":
        want = m.group(2)
        for f, text in added.items():
            if f.startswith("dag/Definitions/Def_") and f.endswith(".lean"):
                if want in D.extract_prop_decls(text):
                    return True
        return False
    if m.group(3):
        return f"dag/Solutions/{m.group(3)}/Sub_{m.group(4)}.lean" in added
    return f"dag/Notes/{m.group(5)}.md" in added


def gate_goal_problems(base: D.Dag | None, records: dict[str, list[dict]] | None, env: dict,
                       goals: list[dict], result: dict) -> list[str]:
    """Enforce verified R5 checks during `decide`: every `prop:` root must be a verified closed
    `Prop` declaration, and every `primitive`/`assumption` goal must name at least one definition
    with verified `declared_primitives`/`declared_assumptions` metadata in base records or this PR."""
    probs: list[str] = []
    verified_props: set[str] = set()
    verified_prim_paths: set[str] = set()
    verified_assump_paths: set[str] = set()
    if base is not None and records is not None:
        st = D.status(base, records, env)
        verified_props.update(
            p for p, info in st.props.items() if info.get("status") not in ("Unchecked", "Drifted")
        )
        verified_prim_paths.update(p for p, ids in st.declared_primitives.items() if ids)
        verified_assump_paths.update(p for p, ids in st.declared_assumptions.items() if ids)
    for it in result.get("items", []):
        if it.get("kind") == "definition" and it.get("status") == "OK":
            verified_props.update((it.get("props") or {}).keys())
            if it.get("declared_primitives"):
                verified_prim_paths.add(it["path"])
            if it.get("declared_assumptions"):
                verified_assump_paths.add(it["path"])
    for entry in goals:
        gpath = entry.get("path", "<goal>")
        gb = entry.get("goal") or {}
        for r in gb.get("roots") or []:
            if isinstance(r, str) and r.startswith("prop:"):
                pname = r.removeprefix("prop:")
                if pname not in verified_props:
                    probs.append(
                        f"R5: {gpath}: root `{r}` is not a verified closed `Prop` declaration "
                        f"in base records or this PR"
                    )
        kind = gb.get("kind")
        if kind == "primitive":
            dpaths = {f"dag/Definitions/Def_{d.removeprefix('definition:')}.lean"
                      for d in (gb.get("definitions") or []) if isinstance(d, str) and d.startswith("definition:")}
            if not (dpaths & verified_prim_paths):
                probs.append(
                    f"R5: {gpath}: `primitive` goal has no definition declaring a verified "
                    f"`Primitive` in base records or this PR"
                )
        elif kind == "assumption":
            dpaths = {f"dag/Definitions/Def_{d.removeprefix('definition:')}.lean"
                      for d in (gb.get("definitions") or []) if isinstance(d, str) and d.startswith("definition:")}
            if not (dpaths & verified_assump_paths):
                probs.append(
                    f"R5: {gpath}: `assumption` goal has no definition declaring a verified "
                    f"`Assumption` in base records or this PR"
                )
    return probs


def gate_research_problems(base: D.Dag, records: dict[str, list[dict]], env: dict,
                           descriptor: dict, result: dict) -> list[str]:
    """Enforce v2 gate rules R2 (target, H_eff validity, attack bound) and R3 (no orphan open
    closed `Prop` definitions) for a task PR."""
    probs: list[str] = []
    gfp = descriptor["goal"]
    goal_node = next((n for n in base.by_kind("note") if n.name == f"goal-{gfp}"), None)
    if goal_node is None:
        return [f"R2: goal `goal-{gfp}` is not on main"]
    goal = RR.one_block(D.front_matter(goal_node.text)[1], "goal")
    if goal is None:
        return [f"R2: goal `goal-{gfp}` has no valid `sigaba-goal-v2` block"]
    st = D.status(base, records, env)
    h_eff = D.effective_strengths(st)
    backup_props = D.scope_backup_props(base, gfp, [descriptor])
    cone = D.goal_cone(base, st, goal, h_eff, backup_props=backup_props)

    # R2: target must be in Cone(G) on main (and if target_params is set, it must be an active premise
    # or known parameter point in Cone(G)).
    target = descriptor["target"]
    valid_targets = set(cone["anchors"]) | {f"prop:{p}" for p in cone["props"]} | set(cone["assumptions"])
    if target not in valid_targets:
        probs.append(f"R2: target `{target}` is not in Cone(G) on main")
    tp_val = descriptor.get("target_params")
    if tp_val:
        allowed_params: set[str] = {
            str(prem["p_id"]) for prem in cone.get("active_premises") or [] if prem.get("p_id")
        }
        g_params = goal.get("params")
        if isinstance(g_params, str) and g_params:
            allowed_params.add(g_params)
        elif isinstance(g_params, list):
            allowed_params.update(str(x) for x in g_params if x)
        g_aids = set(cone.get("assumption_ids") or ())
        if target.startswith("definition:"):
            t_path = f"dag/Definitions/Def_{target.removeprefix('definition:')}.lean"
            g_aids |= set(st.declared_assumptions.get(t_path) or ())
        if g_aids:
            for cl in st.claims:
                if cl.get("p_id") and cl.get("assumption_id") in g_aids:
                    allowed_params.add(str(cl["p_id"]))
        if str(tp_val) not in allowed_params:
            probs.append(f"R2: target_params `{tp_val}` is not an active premise or known parameter point in Cone(G)")

    # Collect new claims, props, references, and solutions from `result`.
    new_props: set[str] = set()
    refd_in_pr: set[str] = set()
    new_roots: set[str] = set()
    pr_solutions: list[dict] = []
    # Allowed assumption IDs for attack/attack_family/refute_premise roots in this goal's cone.
    goal_assump_ids: set[str] = set(cone.get("assumption_ids") or [])
    for prem in cone.get("active_premises") or []:
        if prem.get("assumption_id"):
            goal_assump_ids.add(prem["assumption_id"])
    for adef in cone.get("assumptions") or []:
        if isinstance(adef, str) and adef.startswith("definition:"):
            dpath = f"dag/Definitions/Def_{adef.removeprefix('definition:')}.lean"
            goal_assump_ids.update(st.declared_assumptions.get(dpath, []))
    # Include assumptions used by valid submissions for this goal's primitive in the same PR
    # (never arbitrary unrelated assumptions declared in the PR).
    if goal["kind"] == "primitive" and cone.get("primitive_ids"):
        for it in result.get("items", []):
            if it["kind"] == "definition" and it["status"] == "OK":
                for c in it.get("claims") or []:
                    if c.get("claim_kind") == "submission" and c.get("primitive_id") in cone["primitive_ids"]:
                        for prem in c.get("premises") or []:
                            if prem.get("assumption_id"):
                                goal_assump_ids.add(prem["assumption_id"])
    for it in result.get("items", []):
        if it["kind"] == "definition" and it["status"] == "OK":
            new_props.update((it.get("props") or {}).keys())
            refd_in_pr.update(it.get("referenced_in_module") or [])
            for c in it.get("claims") or []:
                ck = c.get("claim_kind")
                if ck == "submission":
                    # R2: require resolved canonical primitive anchor and exact match.
                    if not cone.get("primitive_ids"):
                        probs.append(f"R2: goal `{gfp[:12]}` has no resolved canonical primitive_id in records")
                    elif c.get("primitive_id") not in cone["primitive_ids"]:
                        probs.append(f"R2: submission `{c['prop']}` targets primitive_id "
                                     f"`{c.get('primitive_id')}`, which does not match goal's anchored primitive")
                    else:
                        for prem in c.get("premises") or []:
                            eff = h_eff.get((prem.get("assumption_id"), prem.get("p_id")))
                            bound_bits = eff["bits"] if eff is not None else None
                            if prem.get("H0") is not None:
                                h0_bits = int(prem["H0"])
                                bound_bits = h0_bits if bound_bits is None else min(bound_bits, h0_bits)
                            if bound_bits is not None and prem.get("k") is not None and int(prem["k"]) > bound_bits:
                                why = (f"broken by {', '.join(eff['by'])}"
                                       if (eff is not None and bound_bits == eff["bits"] and eff.get("by"))
                                       else "initial H0")
                                probs.append(f"R2: submission `{c['prop']}` relies on premise requiring "
                                             f"{prem['k']} bits, exceeding current H_eff={bound_bits} ({why})")
                        new_roots.add(c["prop"])
                elif ck == "attack":
                    if goal["kind"] == "assumption" and not cone.get("assumption_ids"):
                        probs.append(f"R2: assumption goal `{gfp[:12]}` has no resolved canonical assumption_id in records")
                    elif goal["kind"] in ("assumption", "primitive") and c.get("assumption_id") not in goal_assump_ids:
                        probs.append(f"R2: attack `{c['prop']}` targets assumption unrelated to goal")
                    else:
                        eff = h_eff.get((c.get("assumption_id"), c.get("p_id")))
                        bound_bits = eff["bits"] if eff is not None else None
                        if c.get("H0") is not None:
                            h0_bits = int(c["H0"])
                            bound_bits = h0_bits if bound_bits is None else min(bound_bits, h0_bits)
                        if bound_bits is None:
                            probs.append(f"R2: attack `{c['prop']}` has no known H_eff or computable H0 bound")
                        elif c.get("c") is not None and int(c["c"]) >= bound_bits:
                            probs.append(f"R2: attack `{c['prop']}` has c={c['c']} which is not "
                                         f"strictly below current H_eff={bound_bits}")
                        elif goal["kind"] != "statement":
                            new_roots.add(c["prop"])
                elif ck in ("attack_family", "refute_premise"):
                    if goal["kind"] == "assumption" and not cone.get("assumption_ids"):
                        probs.append(f"R2: assumption goal `{gfp[:12]}` has no resolved canonical assumption_id in records")
                    elif goal["kind"] in ("assumption", "primitive") and c.get("assumption_id") not in goal_assump_ids:
                        probs.append(f"R2: `{c['prop']}` targets assumption unrelated to goal")
                    elif goal["kind"] == "statement":
                        pass
                    else:
                        new_roots.add(c["prop"])
        elif it["kind"] == "solution" and it["status"] in PASSING:
            pr_solutions.append(it)

    # Fixed-point positive-proof closure over base `Proved` props + counting base sketches +
    # positive PR solutions, keeping direct refutations (`proof_type == "disprove"`) separate and
    # excluding `Drifted` / `Unchecked` base propositions so a drifted proof never grounds an orphan.
    all_solutions = list(st.solutions.values()) + pr_solutions
    blocked_base = {
        p for p, info in st.props.items() if info.get("status") in ("Drifted", "Unchecked")
    }
    proved_positive: set[str] = {
        p for p, info in st.props.items() if info.get("status") == "Proved"
    }
    for it in pr_solutions:
        p = it.get("prop")
        if p and p not in blocked_base and it.get("status") == "ACCEPTED" and it.get("proof_type") != "disprove":
            proved_positive.add(p)
    changed = True
    while changed:
        changed = False
        for it in all_solutions:
            if it.get("proof_type") == "disprove":
                continue
            p = it.get("prop")
            if not p or p in proved_positive or p in blocked_base:
                continue
            uses = it.get("uses") or []
            if all(u in proved_positive for u in uses):
                proved_positive.add(p)
                changed = True
    directly_refuted: set[str] = {
        p for p, info in st.props.items() if info.get("status") == "Disproved"
    }
    for it in all_solutions:
        p = it.get("prop")
        if p and p not in blocked_base and it.get("proof_type") == "disprove":
            uses = it.get("uses") or []
            if it.get("status") == "ACCEPTED" or all(u in proved_positive for u in uses):
                directly_refuted.add(p)

    # R3: every added closed `Prop` must be in Cone(G) after merge, or proved/refuted in PR
    # (including grounded positive proof chains), or referenced as helper vocabulary.
    roots_after = list(set(cone["active_roots"]) | new_roots)
    if target.startswith("prop:"):
        roots_after.append(target.removeprefix("prop:"))
    reachable_after = D.reachable_props(st, roots_after, extra_solutions=pr_solutions)
    for p in sorted(new_props):
        if p not in reachable_after and p not in proved_positive and p not in directly_refuted and p not in refd_in_pr:
            probs.append(f"R3: orphan open proposition `{p}` is not reachable from Cone(G), "
                         "not proved/refuted in this PR, and not referenced by another declaration")
    return probs


# -- results and decisions -----------------------------------------------------------------------


def check_result(path: Path) -> dict:
    """The verifier's output, if it has the schema's shape. It came out of the sandbox, so it is
    data from untrusted code: nothing reads more than the schema allows."""
    try:
        r = json.loads(path.read_text())
    except (OSError, json.JSONDecodeError) as e:
        raise SystemExit(f"no result: {e}")
    if probs := D.validate(r, D.schema("result")):
        raise SystemExit("the result does not have the expected shape:\n" + "\n".join(probs[:20]))
    return r


PASSING = ("OK", "ACCEPTED", "SKETCH_ACCEPTED")


def result_problems(pre: dict, result: dict, env: str | None, revision: str | None,
                    exit_code: int | None) -> list[str]:
    """Why a verifier's result cannot be the gate's verdict: it must come from a verifier that
    exited normally, be about the expected environment and commit, and have exactly one item per
    added node (every added file but metadata)."""
    probs = []
    if revision is None and pre.get("revision") is None:
        probs.append("there is no commit to bind the result to")
    if exit_code not in (0, 1):
        probs.append(f"the verifier exited with {exit_code}")
    if env is not None and result.get("env") != env:
        probs.append(f"the result is about the environment {result.get('env')!r}, not {env!r}")
    if revision is not None and result.get("revision") != revision:
        probs.append(f"the result is about {result.get('revision')!r}, not {revision!r}")
    if pre.get("revision") is not None and result.get("revision") != pre["revision"]:
        probs.append(f"the result is about {result.get('revision')!r}, but the precheck read "
                     f"{pre['revision']!r}")
    expected = sorted(f for f in pre.get("added", []) if not f.endswith(".json"))
    got = [it["path"] for it in result.get("items", [])]
    if sorted(got) != expected:
        missing = sorted(set(expected) - set(got))
        extra = sorted(set(got) - set(expected))
        dups = sorted({p for p in got if got.count(p) > 1})
        probs.append("the result does not cover exactly the added nodes"
                     + (f"; missing {missing}" if missing else "")
                     + (f"; unexpected {extra}" if extra else "")
                     + (f"; repeated {dups}" if dups else ""))
    passed = bool(got) and all(it["status"] in PASSING for it in result.get("items", []))
    if bool(result.get("ok")) != passed:
        probs.append("the result's `ok` contradicts its items")
    if (exit_code == 0) != passed and exit_code in (0, 1):
        probs.append("the verifier's exit status contradicts its items")
    return probs


def decide(pre: dict, result: dict | None, author: str, event: str, env: str | None = None,
           revision: str | None = None, exit_code: int | None = 0,
           base: D.Dag | None = None, records: dict[str, list[dict]] | None = None) -> dict:
    """The gate's verdict: the check's conclusion, a comment, labels, and whether to merge."""
    lines = []
    rev_tok = f" {revision}" if revision else ""
    if not pre.get("accepted"):
        return {"conclusion": "failure", "automerge": False, "labels": ["not-accepted"],
                "comment": "### Not accepted\n\n" + "\n".join(f"- {p}" for p in pre["problems"]) +
                           f"\n\n<!-- sigaba-gate-verdict failure{rev_tok} -->"}
    if not pre.get("ok"):
        lines.append("### Precheck failed\n")
        lines += [f"- {p}" for p in pre["problems"][:100]]
        lines.append(f"\n<!-- sigaba-gate-verdict failure{rev_tok} -->")
        return {"conclusion": "failure", "automerge": False,
                "labels": ["rejected"], "comment": "\n".join(lines)}
    if result is None:
        return {"conclusion": "failure", "automerge": False, "labels": [],
                "comment": "### The verifier produced no result\n\nSee the workflow's log."
                           f"\n\n<!-- sigaba-gate-verdict failure{rev_tok} -->"}
    bad = result_problems(pre, result, env, revision, exit_code)
    if bad:
        return {"conclusion": "failure", "automerge": False, "labels": [],
                "comment": "### The verifier's result is not usable\n\n" +
                           "\n".join(f"- {p}" for p in bad) +
                           f"\n\n<!-- sigaba-gate-verdict failure{rev_tok} -->"}
    r_probs: list[str] = []
    env_obj = (
        base.environment(env or result.get("env"))
        if base is not None else None
    ) or {"id": env or result.get("env") or "local", "std": None}
    if pre.get("descriptor"):
        if base is None or records is None:
            r_probs = ["R2/R3: `--dag` base checkout and `--records` are required to decide a task PR"]
        else:
            r_probs = gate_research_problems(base, records, env_obj, pre["descriptor"], result)
    elif base is not None and records is not None:
        # Even without a task descriptor, never accept a submission whose premise violates current H_eff.
        st_sub = D.status(base, records, env_obj)
        h_eff_sub = D.effective_strengths(st_sub)
        for it in result.get("items", []):
            if it.get("kind") == "definition" and it.get("status") == "OK":
                for c in it.get("claims") or []:
                    if c.get("claim_kind") == "submission":
                        for prem in c.get("premises") or []:
                            eff = h_eff_sub.get((prem.get("assumption_id"), prem.get("p_id")))
                            if eff is not None and prem.get("k") is not None and int(prem["k"]) > eff["bits"]:
                                r_probs.append(
                                    f"R2: submission `{c['prop']}` premise requires k={prem['k']} > H_eff={eff['bits']}"
                                )
    if pre.get("goals"):
        r_probs = r_probs + gate_goal_problems(base, records, env_obj, pre["goals"], result)
    if pre.get("note_prop_refs"):
        vprops: set[str] = set()
        if base is not None and records is not None:
            st_refs = D.status(base, records, env_obj)
            vprops.update(
                p for p, info in st_refs.props.items() if info.get("status") not in ("Unchecked", "Drifted")
            )
        for it in result.get("items", []):
            if it.get("kind") == "definition" and it.get("status") == "OK":
                vprops.update((it.get("props") or {}).keys())
        for entry in pre["note_prop_refs"]:
            pname = str(entry.get("ref", "")).removeprefix("prop:")
            if pname and pname not in vprops:
                r_probs.append(f"{entry.get('path', '<note>')}: refs: prop:{pname} is not a verified closed Prop")
    lines.append(f"### Verification in `{result['env']}`" +
                 (f" (std `{result['std']}`)" if result.get("std") else "") + "\n")
    lines.append("| Status | Node | |\n| --- | --- | --- |")
    for it in result["items"]:
        extra = it.get("duplicate_of") or (", ".join(it.get("uses", [])) and
                                           "uses " + ", ".join(it.get("uses", [])))
        if it.get("id"):
            extra = (extra + " " if extra else "") + f"id `{it['id'][:16]}`"
        lines.append(f"| `{it['status']}` | `{it['path']}` | {extra or ''} |")
    for it in result["items"]:
        if it.get("message"):
            msg = it["message"][:3000].replace("```", "'''")
            lines.append(f"\n<details><summary><code>{it['path']}</code></summary>\n\n```\n{msg}\n"
                         "```\n</details>")
    if r_probs:
        lines.append("\n### Research gate checks failed\n")
        lines += [f"- {p}" for p in r_probs]
    ok = all(it["status"] in PASSING for it in result["items"]) and not r_probs
    automerge = ok and pre.get("automerge", False)
    if ok and not automerge:
        lines.append(f"\nPassed. @{author} is not on the automerge list, so a maintainer merges it.")
    verdict = "success" if ok else "failure"
    verdict_line = f"\n<!-- sigaba-gate-verdict {verdict}{rev_tok} -->"
    r_probs_block = ""
    if r_probs:
        r_probs_block = "\n### Research gate checks failed\n\n" + "\n".join(f"- {p}" for p in r_probs)
    comment = "\n".join(lines) + "\n" + verdict_line
    if len(comment) > 60000:
        # Prioritize failing nodes and diagnostics so passing rows cannot crowd them out.
        fail_items = [it for it in result["items"] if it["status"] not in PASSING]
        pass_count = len(result["items"]) - len(fail_items)
        prio: list[str] = [
            f"### Verification in `{result['env']}`" +
            (f" (std `{result['std']}`)" if result.get("std") else "") + "\n",
            "| Status | Node | |\n| --- | --- | --- |",
        ]
        for it in fail_items:
            extra = it.get("duplicate_of") or (", ".join(it.get("uses", [])) and
                                               "uses " + ", ".join(it.get("uses", [])))
            if it.get("id"):
                extra = (extra + " " if extra else "") + f"id `{it['id'][:16]}`"
            prio.append(f"| `{it['status']}` | `{it['path']}` | {extra or ''} |")
        if pass_count:
            prio.append(f"| `...` | _({pass_count} passing nodes omitted)_ | |")
        for it in fail_items:
            if it.get("message"):
                msg = it["message"][:3000].replace("```", "'''")
                prio.append(f"\n<details><summary><code>{it['path']}</code></summary>\n\n```\n{msg}\n"
                            "```\n</details>")
        if len(r_probs_block) > 20000:
            kept_r: list[str] = ["\n### Research gate checks failed\n"]
            used_len = len(kept_r[0])
            omitted = 0
            for p in r_probs:
                line = f"- {p}"
                if used_len + len(line) + 1 > 19800:
                    omitted += 1
                    continue
                kept_r.append(line)
                used_len += len(line) + 1
            if omitted:
                kept_r.append(f"- ... ({omitted} more research gate failures omitted)")
            r_probs_block = "\n".join(kept_r)
        tail = "\n\n...(truncated)\n" + r_probs_block + "\n" + verdict_line
        head_budget = max(0, 60000 - len(tail))
        comment = "\n".join(prio)[:head_budget] + tail
    return {"conclusion": verdict, "automerge": automerge,
            "labels": [] if ok and automerge else ["needs-maintainer"] if ok else ["rejected"],
            "comment": comment}


MANAGED_LABELS = ("not-accepted", "rejected", "needs-maintainer")


def label_changes(current: list[str], wanted: list[str]) -> list[tuple[str, str]]:
    """The edits that make a pull request's gate labels those of the latest decision: add the
    wanted ones it lacks, remove the other gate labels it has; other labels are left alone."""
    ops = [("add", l) for l in wanted if l not in current]
    ops += [("remove", l) for l in current if l in MANAGED_LABELS and l not in wanted]
    return ops


def append_records(result: dict, records: Path, meta: dict, env: str) -> list[dict]:
    """Append a record for every checked node of `result` to `<records>/<env>.jsonl`, with its
    status. The environment is the caller's (the workflow's), and the result must be about it."""
    if not re.fullmatch(D.ENV_ID, env):
        raise SystemExit(f"not an environment id: {env!r}")
    if result.get("env") != env:
        raise SystemExit(f"the result is about {result.get('env')!r}, not {env!r}")
    dest = (records / f"{env}.jsonl").resolve()
    if dest.parent != records.resolve():
        raise SystemExit(f"{dest} is not in {records}")
    # Every checked node is recorded with its status, failures too: they are attempts (the
    # re-verification plan tries the unattempted first); only passing records count anywhere.
    out = []
    for it in result["items"]:
        if it["kind"] == "note":
            continue
        rec = {"kind": it["kind"], "path": it["path"], "name": it.get("name", ""),
               "env": result["env"], "status": it["status"]}
        for k in ("id", "props", "referenced_in_module", "declared_primitives",
                  "declared_assumptions", "claims", "hash", "prop", "proof_type", "uses", "std"):
            if k in it:
                rec[k] = it[k]
        rec.update({k: v for k, v in meta.items() if v is not None})
        rec["time"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        if probs := D.validate(rec, D.schema("record")):
            raise SystemExit("bad record: " + "; ".join(probs))
        out.append(rec)
    # Idempotent: a retried publication (after a concurrent push) does not repeat a record of the
    # same verification run and node.
    def key(r: dict) -> tuple:
        return (r.get("kind"), r.get("path"), r.get("run") or r.get("commit"), r.get("status"))

    seen = set()
    if dest.exists():
        seen = {key(json.loads(l)) for l in dest.read_text().splitlines() if l.strip()}
    out = [r for r in out if key(r) not in seen]
    if out:
        records.mkdir(parents=True, exist_ok=True)
        with dest.open("a") as f:
            for rec in out:
                f.write(json.dumps(rec, sort_keys=True) + "\n")
    return out


# -- index ---------------------------------------------------------------------------------------

CLAIM = re.compile(r"SigabaNeo\.Claim_[0-9a-f]{16}\.(prove|refute)")


def index(dag: D.Dag, records: dict, core: Path | None = None) -> dict:
    deg = D.in_degrees(dag)
    promotions = dag.read_json("meta/promotions.json", {"promotions": []})["promotions"]
    promoted = {p["node"]: p["std"] for p in promotions}
    nodes = []
    for n in dag.nodes():
        e = {"kind": n.kind, "name": n.name, "path": n.path}
        if n.kind == "note":
            e.update(title=n.meta.get("title"), refs=n.meta.get("refs", []),
                     supersedes=n.meta.get("supersedes"), tags=n.meta.get("tags", []))
        else:
            e.update(title=n.meta.get("title"), tags=n.meta.get("tags", []),
                     in_degree=deg.get(n.module, 0))
            ref = f"definition:{n.name}" if n.kind == "definition" else None
            if ref in promoted:
                e["promoted_to"] = promoted[ref]
        nodes.append(e)
    superseded = {n["supersedes"]: n["name"] for n in nodes if n.get("supersedes")}
    for n in nodes:
        if n["kind"] == "note" and n["name"] in superseded:
            n["superseded_by"] = superseded[n["name"]]
    envs = {}
    env_statuses: dict[str, tuple[D.EnvStatus, dict]] = {}
    for env in dag.environments():
        if env.get("state") == "frozen":
            continue
        st = D.status(dag, records, env)
        h_eff = D.effective_strengths(st)
        subs = D.submission_states(st, h_eff)
        env_statuses[env["id"]] = (st, h_eff)
        claims = {}
        meta = dag.read_json("meta/assumptions.json", {"claims": {}})["claims"]
        for name, t in st.props.items():
            if CLAIM.fullmatch(name):
                claims[name] = {"status": t["status"], **meta.get(name, {}),
                                "sketches": sum(1 for r in st.solutions.values()
                                                if r.get("prop") == name and
                                                r["status"] == "SKETCH_ACCEPTED")}
        envs[env["id"]] = {
            "state": env.get("state"), "std": env.get("std"),
            "counts": {s: sum(1 for t in st.props.values() if t["status"] == s)
                       for s in ("Proved", "Disproved", "Open", "Drifted", "Unchecked")},
            "props": {n: {**t, "open_leaves": D.open_leaves(st, n)
                          if t["status"] == "Open" and t["solutions"] else []}
                      for n, t in st.props.items()},
            "effective_strengths": {f"{a}:{p}": v for (a, p), v in sorted(h_eff.items())},
            "submissions": subs,
            "claims": claims, "needs_port": st.needs_port, "stale": st.stale}
    goals = research_goals(dag, nodes, env_statuses)
    candidates = sorted((n for n in nodes if n["kind"] == "definition" and
                         "promoted_to" not in n and n.get("in_degree", 0) > 0),
                        key=lambda n: (-n["in_degree"], n["name"]))[:50]
    out = {"generated": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
           "environments": envs, "nodes": nodes, "promotions": promotions,
           "std_candidates": [{"name": n["name"], "kind": n["kind"], "in_degree": n["in_degree"]}
                              for n in candidates],
           "goals": goals}
    if core is not None:
        out["std"] = std_summary(core)
    return out


def research_goals(dag: D.Dag, nodes: list[dict], env_statuses: dict) -> list[dict]:
    """The research goals (notes tagged `research-goal` with a valid `sigaba-goal-v2` contract),
    their cones, best valid costs, invalidated roots, and open leaves per environment."""
    out = []
    for n in dag.by_kind("note"):
        if "research-goal" not in n.meta.get("tags", []) or RR.goal_note_problems(n.path, n.text):
            continue
        goal = RR.one_block(D.front_matter(n.text)[1], "goal")
        fp = RR.goal_fingerprint(goal)
        per_env = {}
        for eid, (st, h_eff) in env_statuses.items():
            cone = D.goal_cone(dag, st, goal, h_eff)
            per_env[eid] = {
                "best_cost": cone["best_cost"],
                "active_roots": cone["active_roots"],
                "invalidated_roots": cone["invalidated_roots"],
                "leaves": cone["leaves"],
            }
        summaries = [m["name"] for m in nodes if m["kind"] == "note" and
                     f"note:{n.name}" in m.get("refs", []) and
                     "research-summary" in m.get("tags", [])]
        out.append({"fingerprint": fp, "note": n.name, "title": goal["title"], "kind": goal["kind"],
                    "objective": goal["objective"], "policy": goal.get("policy", {}),
                    "parent": goal.get("parent"), "definitions": goal["definitions"],
                    "roots": goal.get("roots", []), "environments": per_env,
                    "summaries": sorted(summaries)})
    return sorted(out, key=lambda g: g["note"])


def std_summary(core: Path) -> list[dict]:
    """Each std module and the first line of its module docstring."""
    out = []
    for p in sorted((core / D.STD).rglob("*.lean")):
        text = p.read_text()
        m = re.search(r"/-!?\s*(.*?)(?:\n\s*\n|-/)", text, re.S)
        first = " ".join(m.group(1).split())[:200] if m else ""
        out.append({"module": ".".join(p.relative_to(core).with_suffix("").parts), "doc": first})
    return out


def index_markdown(ix: dict) -> str:
    lines = [f"# DAG index\n\nGenerated {ix['generated']}. Machine-readable: `index.json`.\n"]
    for eid, e in ix["environments"].items():
        c = e["counts"]
        lines.append(f"## Environment `{eid}` ({e['state']}, std `{e['std']}`)\n")
        lines.append(f"{c['Proved']} proved, {c['Disproved']} disproved, {c['Open']} open, "
                     f"{c['Drifted']} drifted, {c['Unchecked']} not yet checked here; "
                     f"{len(e['needs_port'])} solutions need a port, "
                     f"{len(e['stale'])} need re-verification under the current std.\n")
        if e["claims"]:
            lines.append("### Claims\n\n| Card | Status | Tags | Refute sketches |\n|---|---|---|---|")
            for n, cl in sorted(e["claims"].items()):
                lines.append(f"| `{n}` | {cl['status']} | {', '.join(cl.get('tags', []))} | "
                             f"{cl['sketches']} |")
            lines.append("")
        lines.append("### Propositions\n\n| Proposition | Status | Open leaves |\n|---|---|---|")
        for n, t in sorted(e["props"].items()):
            lines.append(f"| `{n}` | {t['status']} | {', '.join(f'`{x}`' for x in t['open_leaves'])} |")
        if e["needs_port"]:
            lines.append("\n### Needs port\n")
            lines += [f"- `{p}`" for p in e["needs_port"]]
        lines.append("")
    if ix.get("goals"):
        lines.append("## Research goals\n")
        for g in ix["goals"]:
            lines.append(f"### {g['title']}\n\n`{g['note']}` ({g['kind']}, objective "
                         f"`{g['objective']['kind']}`). Policy (not Lean-verified): "
                         f"{', '.join(g['policy'].get('forbidden_routes', [])) or 'none'}.\n")
            for eid, ge in g.get("environments", {}).items():
                leaves = ", ".join(f"`{x}`" for x in ge["leaves"])
                cost = f"best cost `{ge['best_cost']}`" if ge["best_cost"] is not None else "no valid proved submission"
                inv = f"; invalidated {len(ge['invalidated_roots'])}" if ge["invalidated_roots"] else ""
                lines.append(f"- in `{eid}`: {cost}{inv}" + (f"; open leaves {leaves}" if leaves else ""))
            if g["summaries"]:
                lines.append("- task summaries: " + ", ".join(f"`{x}`" for x in g["summaries"]))
            lines.append("")
    notes = [n for n in ix["nodes"] if n["kind"] == "note" and "superseded_by" not in n]
    if notes:
        lines.append("## Notes\n")
        lines += [f"- `{n['name']}`: {n.get('title') or ''}" for n in notes]
        lines.append("")
    if ix["std_candidates"]:
        lines.append("## Candidates for std (most imported)\n")
        lines += [f"- `{c['name']}` ({c['kind']}, imported {c['in_degree']}×)"
                  for c in ix["std_candidates"]]
    return "\n".join(lines) + "\n"


def reverify_plan(dag: D.Dag, records: dict, env_id: str) -> list[str]:
    """The nodes to check in `env_id`: theorems and definitions without an ID there and solutions
    without a counting record there. Those never tried there come first (definitions and theorems,
    then the solutions of the most imported theorems); those whose last try failed come after,
    least recently tried first, so that failing nodes never keep the others from their turn."""
    env = dag.environment(env_id)
    if env is None:
        raise SystemExit(f"no environment {env_id}")
    st = D.status(dag, records, env)
    recs = records.get(env_id, [])
    have = {r["path"] for r in recs if D.id_record(r)}
    tried: dict[str, str] = {}
    for r in recs:
        tried[r["path"]] = max(tried.get(r["path"], ""), r.get("time") or "")
    deg = D.in_degrees(dag)
    nodes = [n for n in dag.nodes() if n.kind == "definition" and n.path not in have]
    sols = [n for n in dag.by_kind("solution") if n.path not in st.solutions]
    todo = [n.path for n in nodes] + [n.path for n in sorted(sols, key=lambda n: n.path)]
    fresh = [p for p in todo if p not in tried]
    retries = sorted((p for p in todo if p in tried), key=lambda p: (tried[p], todo.index(p)))
    return fresh + retries


# -- maintainers ---------------------------------------------------------------------------------


def std_release(dag_dir: Path, tag: str, core: Path) -> dict:
    p = dag_dir / "env" / "std.json"
    data = json.loads(p.read_text()) if p.exists() else {"releases": {}}
    data["releases"][tag] = D.std_manifest(core)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(data, indent=1, sort_keys=True) + "\n")
    return data


def render(text: str, values: dict) -> str:
    for k, v in values.items():
        text = text.replace("{{" + k + "}}", v)
    return text


def init(d: Path, core_url: str, core_rev: str, image: str, owner: str, env_id: str,
         core_path: Path | None = None, core: Path = D.CORE, repo: str = "") -> None:
    """A new DAG repository at `d`, to be pushed to the GitHub repository `repo` (`owner/name`).
    Its scheduled workflows and its GitHub Pages run there only (or where the repository
    variables `SIGABA_SCHEDULES` / `SIGABA_PUBLISH_PAGES` are 'true'), so that private copies
    made from it as a GitHub template stay private and cheap (TEMPLATE.md)."""
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo):
        raise SystemExit(f"--repo must be OWNER/NAME, not {repo!r}")
    if (d / "dag").exists():
        raise SystemExit(f"{d} already has a DAG")
    # Lake writes names that are not identifiers in guillemets (`«cslib-frontier»`).
    pins = {p["name"].strip("«»"): p["rev"] for p in
            json.loads((core / "lake-manifest.json").read_text())["packages"]
            if p.get("type") == "git"}
    if missing := [n for n in ("mathlib", "cslib-frontier") if not pins.get(n)]:
        raise SystemExit(f"the core's lake-manifest.json does not pin {', '.join(missing)}")
    toolchain = (core / "lean-toolchain").read_text().strip()
    core_repo = re.sub(r"^https://github\.com/|\.git$", "", core_url)
    values = {"CORE_URL": core_url, "CORE_REPO": core_repo, "CORE_REV": core_rev,
              "OWNER": owner, "IMAGE": image, "ENV_ID": env_id, "REPO": repo}
    for src in sorted(TEMPLATES.rglob("*")):
        if src.is_file() and "__pycache__" not in src.parts and src.suffix != ".pyc":
            dst = d / src.relative_to(TEMPLATES)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(render(src.read_text(), values))
            dst.chmod(src.stat().st_mode & 0o777)
    require = (f'path = {json.dumps(str(core_path))}' if core_path else
               f'git = {json.dumps(core_url)}\nrev = {json.dumps(core_rev)}')
    (d / "lakefile.toml").write_text(
        'name = "dag"\nsrcDir = "dag"\nleanOptions = { autoImplicit = false }\n\n'
        f'[[require]]\nname = "SigabaNeo"\n{require}\n\n'
        '[[lean_lib]]\nname = "Definitions"\n\n'
        '[[lean_lib]]\nname = "Solutions"\n')
    (d / "lean-toolchain").write_text(toolchain + "\n")
    for sub in ("Definitions", "Solutions", "Notes"):
        (d / "dag" / sub).mkdir(parents=True, exist_ok=True)
        (d / "dag" / sub / ".gitkeep").write_text("")
    env = {"id": env_id, "lean": toolchain, "mathlib": pins.get("mathlib", ""),
           "cslib_frontier": pins.get("cslib-frontier", ""), "core": core_rev,
           "core_url": core_url, "image": image, "fingerprint": D.text_fingerprint(core),
           "std": core_rev, "state": "default"}
    (d / "env").mkdir(exist_ok=True)
    (d / "env" / "environments.json").write_text(json.dumps({"environments": [env]}, indent=1)
                                                 + "\n")
    std_release(d, core_rev, core)
    (d / "meta").mkdir(exist_ok=True)
    (d / "meta" / "trusted.json").write_text(json.dumps(
        {"mode": "allowlist", "accept": [owner], "automerge": [owner], "maintainers": [owner]},
        indent=1) + "\n")
    (d / "meta" / "assumptions.json").write_text('{"claims": {}}\n')
    (d / "meta" / "promotions.json").write_text('{"promotions": []}\n')


def write_node(out: Path, path: str, text: str, meta: dict | None) -> None:
    p = out / path
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)
    if meta is not None:
        p.with_suffix(".json").write_text(json.dumps(meta, indent=1, ensure_ascii=False) + "\n")


def _theorem_to_v2_prop(stmt: str) -> str:
    """Convert a legacy `theorem Name (binders) : P := by sorry` into a v2 closed `Prop`
    definition `def Name : Prop := ∀ (binders), P`."""
    m_stmt = re.match(r"^\s*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)(.*?)\s*:=\s*by\s+sorry\s*$", stmt, flags=re.S)
    if not m_stmt:
        return stmt
    tname, rest = m_stmt.group(1), m_stmt.group(2)
    depth, colon = 0, -1
    for idx, ch in enumerate(rest):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            colon = idx
            break
    if colon < 0:
        return stmt
    b = rest[:colon].strip()
    rhs = f"∀ {b}, {rest[colon + 1:].strip()}" if b else rest[colon + 1:].strip()
    return f"def {tname} : Prop := {rhs}"


def _sub_outside_strings(pattern: str, repl: str, text: str) -> str:
    """Apply `re.sub(pattern, repl, ...)` only outside Lean double-quoted string literals."""
    parts = re.split(r'("(?:\\.|[^"\\])*")', text)
    for i in range(0, len(parts), 2):
        parts[i] = re.sub(pattern, repl, parts[i])
    return "".join(parts)


def _solution_to_v2(sol_body: str, sol_ty: str, hyp_props: list[str] | None = None) -> str:
    """Rewrite a legacy `theorem solution (binders) : T := rhs` to `theorem solution : <sol_ty> := ...`,
    turning explicit binders and sketch hypothesis references into `fun ... =>` introductions."""
    m = re.search(r"(?m)^(\s*theorem\s+solution\b)", sol_body)
    if not m:
        return sol_body
    pos = m.end()
    depth, colon, assign = 0, -1, -1
    n = len(sol_body)
    i = pos
    while i < n:
        ch = sol_body[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if colon < 0 and ch == ":" and not sol_body.startswith(":=", i):
                colon = i
            elif colon >= 0 and sol_body.startswith(":=", i):
                assign = i
                break
        i += 1
    if colon < 0 or assign < 0:
        return sol_body
    binders = sol_body[pos:colon].strip()
    rhs = sol_body[assign + 2:]
    hyp_binders: list[str] = []
    for idx, hp in enumerate(hyp_props or []):
        hvar = f"_h{idx}"
        hyp_binders.append(f"({hvar} : {hp})")
        rhs = _sub_outside_strings(rf"(?<![A-Za-z0-9_.']){re.escape(hp)}(?![A-Za-z0-9_'])", hvar, rhs)
        if "." in hp:
            ns_part, short_part = hp.rsplit(".", 1)
            if re.search(rf"(?m)^\s*(?:open|namespace)\s+[^\n]*\b{re.escape(ns_part)}\b", sol_body):
                rhs = _sub_outside_strings(rf"(?<![A-Za-z0-9_.']){re.escape(short_part)}(?![A-Za-z0-9_'])", hvar, rhs)
    all_binders = " ".join(b for b in (*hyp_binders, binders) if b)
    head = f"theorem solution : {sol_ty} := fun {all_binders} =>" if all_binders else f"theorem solution : {sol_ty} :="
    return sol_body[:m.start()] + head + rhs


def import_server(data_dir: Path, out: Path) -> dict:
    """The definitions, theorems (converted to v2 closed `Prop` definitions) and accepted solutions
    of the retired server's database, written as v2 DAG files (and claim metadata as
    `meta/assumptions.json`)."""
    db = sqlite3.connect(data_dir / "platform.sqlite")
    db.row_factory = sqlite3.Row
    counts = {"definition": 0, "theorem": 0, "solution": 0}
    written_defs: set[str] = set()
    for d in db.execute("SELECT * FROM definitions WHERE deprecated_at IS NULL"):
        meta = {"name": d["name"], "title": d["title"] or d["name"]}
        if d["nl"]:
            meta["description"] = d["nl"]
        if d["source"]:
            meta["source"] = d["source"]
        if json.loads(d["tags"] or "[]"):
            meta["tags"] = [t for t in json.loads(d["tags"]) if re.fullmatch(r"[a-z0-9][a-z0-9-]*", t)]
        write_node(out, f"dag/Definitions/Def_{d['name']}.lean", d["code"], meta)
        written_defs.add(d["name"])
        counts["definition"] += 1
    thm_rows = list(db.execute("SELECT * FROM theorems WHERE deprecated_at IS NULL"))
    thms = {}
    slug_to_def: dict[str, str] = {}
    slug_to_prop: dict[str, str] = {}
    for t in thm_rows:
        thms[t["id"]] = t
        def_name = t["slug"]
        if def_name in written_defs:
            cand = f"Prop_{t['slug']}"
            k = 2
            while cand in written_defs:
                cand = f"Prop_{t['slug']}_{k}"
                k += 1
            def_name = cand
        written_defs.add(def_name)
        slug_to_def[t["slug"]] = def_name
        slug_to_prop[t["slug"]] = t["name"]

    def _rewrite_thm_imports(text: str) -> str:
        return re.sub(
            r"\bimport\s+Theorems\.Thm_([A-Za-z0-9_]+)\b",
            lambda mm: f"import Definitions.Def_{slug_to_def.get(mm.group(1), mm.group(1))}",
            text,
        )

    for t in thm_rows:
        def_name = slug_to_def[t["slug"]]
        meta = {"name": def_name, "title": t["title"] or t["name"]}
        if t["nl"]:
            meta["description"] = t["nl"]
        if t["source"]:
            meta["source"] = t["source"]
        tags = [x for x in json.loads(t["tags"] or "[]") if re.fullmatch(r"[a-z0-9][a-z0-9-]*", x)]
        if tags:
            meta["tags"] = tags
        pre = _rewrite_thm_imports((t["preamble"] or "").rstrip())
        prop_stmt = _theorem_to_v2_prop(t["statement"].strip())
        text = (pre + "\n\n" if pre else "") + prop_stmt + "\n"
        write_node(out, f"dag/Definitions/Def_{def_name}.lean", text, meta)
        counts["theorem"] += 1
    for s in db.execute("SELECT * FROM submissions WHERE status IN ('ACCEPTED','SKETCH_ACCEPTED') "
                        "AND deprecated_at IS NULL ORDER BY created_at"):
        t = thms.get(s["theorem_id"])
        if t is None:
            continue
        sid = s["id"].replace("-", "")[:16]
        pt = s["proof_type"] or "prove"
        hyp_props: list[str] = []
        if pt == "disprove":
            sol_ty = f"¬ {t['name']}"
        else:
            rec_uses = None
            if "uses" in s.keys() and s["uses"]:
                try:
                    rec_uses = json.loads(s["uses"]) if isinstance(s["uses"], str) else list(s["uses"])
                except Exception:
                    rec_uses = None
            if rec_uses:
                hyp_props = list(dict.fromkeys(str(u) for u in rec_uses))
            else:
                _, _, proof_rhs = s["content"].partition(":=")
                dep_slugs = [
                    mm.group(1) for mm in re.finditer(r"\bimport\s+Theorems\.Thm_([A-Za-z0-9_]+)\b", s["content"])
                    if mm.group(1) != t["slug"] and mm.group(1) in slug_to_prop
                ]
                hyp_props = []
                for ds in dep_slugs:
                    hp = slug_to_prop[ds]
                    used = bool(re.search(rf"(?<![A-Za-z0-9_.']){re.escape(hp)}(?![A-Za-z0-9_'])", proof_rhs))
                    if not used and "." in hp:
                        ns_part, short_part = hp.rsplit(".", 1)
                        if re.search(rf"(?m)^\s*(?:open|namespace)\s+[^\n]*\b{re.escape(ns_part)}\b", s["content"]):
                            used = bool(re.search(rf"(?<![A-Za-z0-9_.']){re.escape(short_part)}(?![A-Za-z0-9_'])", proof_rhs))
                    if used and hp not in hyp_props:
                        hyp_props.append(hp)
            sol_ty = " → ".join([*hyp_props, t["name"]]) if hyp_props else t["name"]
        meta = {"prop": t["name"], "proof_type": pt}
        if s["explanation"]:
            meta["explanation"] = s["explanation"]
        target_mod = f"Definitions.Def_{slug_to_def[t['slug']]}"
        sol_body = _rewrite_thm_imports(s["content"])
        if target_mod not in D.split_header(sol_body)[0]:
            sol_body = f"import {target_mod}\n{sol_body}"
        sol_body = _solution_to_v2(sol_body, sol_ty, hyp_props=hyp_props)
        write_node(out, f"dag/Solutions/{t['slug']}/Sub_{sid}.lean", sol_body, meta)
        counts["solution"] += 1
    claims = {}
    try:
        for m in db.execute("SELECT * FROM assumption_meta"):
            t = thms.get(m["theorem_id"])
            if t is not None:
                c = {"tags": json.loads(m["tags"] or "[]")}
                if m["proposed_year"]:
                    c["proposed_year"] = m["proposed_year"]
                if m["source"]:
                    c["source"] = m["source"]
                claims[t["name"]] = c
    except sqlite3.OperationalError:
        pass
    if claims:
        (out / "meta").mkdir(parents=True, exist_ok=True)
        (out / "meta" / "assumptions.json").write_text(json.dumps({"claims": claims}, indent=1)
                                                       + "\n")
    return counts


def flatten_namespace(preamble: str, statement: str, name: str) -> tuple[str, str] | None:
    """A theorem file whose statement sits in `namespace X … end X`, as the DAG wants it: the
    statement last, ending in `:= by sorry`, with the theorem's full name (declaring `X.t` resolves
    names in `X` as the namespace did). None if it cannot be put in that form."""
    stmt = statement.rstrip()
    ends = []
    while (m := re.search(r"\n\s*end\s+([A-Za-z_][\w.']*)\s*$", stmt)):
        ends.append(m.group(1))
        stmt = stmt[: m.start()].rstrip()
    if not stmt.endswith(":= by sorry"):
        return None
    pre = preamble
    for ns in ends:
        m = re.search(rf"^namespace\s+{re.escape(ns)}\s*$", pre, re.M)
        if m is None:
            return None
        pre = pre[: m.start()] + pre[m.end():]
    ns = ".".join(reversed(ends))
    if ns:
        short = name[len(ns) + 1:] if name.startswith(ns + ".") else None
        m = re.match(r"(theorem|lemma)\s+(\S+)", stmt)
        if short is None or m is None or m.group(2) != short:
            return None
        stmt = f"theorem {name}" + stmt[m.end():]
    return re.sub(r"\n{3,}", "\n\n", pre).rstrip() + "\n", stmt + "\n"


def formalpedia_items(dag: D.Dag, out: Path, mirror_dir: Path, env: str | None,
                      match: str | None, limit: int | None, url: str | None = None) -> dict:
    """Formalpedia's definitions and theorems not yet in the DAG (by name), with their accepted
    solutions, written under `out` as DAG files that record their source. Each one goes through
    the gate like any pull request: nothing is taken on trust."""
    import formalpedia
    mirror = formalpedia.Mirror(url or formalpedia.URL, mirror_dir)
    rev = mirror.update()
    env = env or mirror.default_env(rev)
    files = mirror.files(rev, env)
    pattern = re.compile(match) if match else None
    have_sources = {n.meta.get("source") for n in dag.nodes() if n.meta.get("source")}
    counts = {"definition": 0, "theorem": 0, "solution": 0, "skipped": 0}
    written: set[str] = set()

    def src(path: str) -> str:
        return f"formalpedia:{env}:{path}@{files[path]}"

    def module_path(module: str) -> str | None:
        top, _, rest = module.partition(".")
        if top not in ("Definitions", "Theorems") or "." in rest:
            return None
        return f"envs/{env}/{top}/{rest}.lean"

    written_defs: set[str] = {n.name for n in dag.by_kind("definition")}
    have_source_paths: set[str] = {
        s.rsplit("@", 1)[0] for s in have_sources if isinstance(s, str) and "@" in s
    }
    thm_slug_to_def: dict[str, str] = {}
    thm_slug_to_prop: dict[str, str] = {}
    existing_thm_slugs: set[str] = set()
    for n in dag.by_kind("definition"):
        for pname in D.extract_prop_decls(n.text):
            pslug = D.slug(pname)
            thm_slug_to_def.setdefault(pslug, n.name)
            thm_slug_to_prop.setdefault(pslug, pname)
        nsrc = n.meta.get("source")
        if isinstance(nsrc, str):
            m_src = re.search(r"/Theorems/Thm_([A-Za-z0-9_]+)\.lean(?:@|$)", nsrc)
            if m_src:
                thm_slug_to_def[m_src.group(1)] = n.name
                existing_thm_slugs.add(m_src.group(1))

    def _rewrite_fp_imports(text: str) -> str:
        return re.sub(
            r"\bimport\s+Theorems\.Thm_([A-Za-z0-9_]+)\b",
            lambda mm: f"import Definitions.Def_{thm_slug_to_def.get(mm.group(1), mm.group(1))}",
            text,
        )

    def add(path: str, budget: list[int]) -> bool:
        if path in written:
            return True
        if path not in files or src(path) in have_sources or f"formalpedia:{env}:{path}" in have_source_paths:
            return True
        item = formalpedia.parse(path, mirror.read(files[path]))
        for m in D.split_header(item.body)[0]:
            dep = module_path(m)
            target = D.path_of(m) if m.startswith(("Definitions.", "Theorems.")) else None
            if dep and target and not (dag.root / target).exists() and not (out / target).exists():
                if not add(dep, budget):
                    counts["skipped"] += 1
                    return False
        if item.kind == "definition":
            if not re.fullmatch(D.DEF_NAME, item.name) or item.name in written_defs:
                counts["skipped"] += 1
                return False
            write_node(out, f"dag/Definitions/Def_{item.name}.lean", item.body,
                       {"name": item.name, "title": (item.header.get("title") or item.name)[:200],
                        "source": src(path)})
            written_defs.add(item.name)
        else:
            split = item.split_statement()
            if split is not None:
                split = flatten_namespace(*split, item.name)
            orig_slug = D.slug(item.name)
            if orig_slug in existing_thm_slugs:
                thm_slug_to_prop.setdefault(orig_slug, item.name)
                return True
            def_name = orig_slug
            if split is None or not re.fullmatch(D.DEF_NAME, orig_slug):
                counts["skipped"] += 1
                return False
            # Avoid colliding with an existing or batch definition module of the same name.
            if def_name in written_defs or f"envs/{env}/Definitions/Def_{def_name}.lean" in files:
                cand = f"Prop_{orig_slug}"
                k = 2
                while cand in written_defs or f"envs/{env}/Definitions/Def_{cand}.lean" in files:
                    cand = f"Prop_{orig_slug}_{k}"
                    k += 1
                def_name = cand
            written_defs.add(def_name)
            thm_slug_to_def[orig_slug] = def_name
            thm_slug_to_prop[orig_slug] = item.name
            stmt_body = _theorem_to_v2_prop(split[1])
            pre_v2 = _rewrite_fp_imports(split[0].rstrip())
            meta = {"name": def_name, "title": (item.header.get("title") or item.name)[:200],
                    "source": src(path)}
            write_node(out, f"dag/Definitions/Def_{def_name}.lean",
                       (pre_v2 + "\n\n" if pre_v2 else "") + stmt_body.rstrip() + "\n", meta)
        written.add(path)
        counts[item.kind] += 1
        budget[0] -= 1
        return True

    budget = [limit if limit is not None else 10 ** 9]
    for path in sorted(files):
        if budget[0] <= 0:
            break
        if "/Solutions/" in path or (pattern and not pattern.search(path)):
            continue
        add(path, budget)
    existing_sol_hashes: dict[str, set[str]] = {}
    for n in dag.by_kind("solution"):
        parts = n.path.split("/")
        if len(parts) >= 3:
            existing_sol_hashes.setdefault(parts[2], set()).add(D.solution_hash(n.text))
    newly_written_thm_slugs = {
        D.slug(formalpedia.parse(p, mirror.read(files[p])).name)
        for p in written if "/Theorems/" in p
    }
    synced = existing_thm_slugs | newly_written_thm_slugs
    if pattern:
        matched_existing_thm_slugs = {
            re.sub(r"^Thm_|\.lean$", "", p.rsplit("/", 1)[1])
            for p in files
            if "/Theorems/" in p and pattern.search(p)
        } & existing_thm_slugs
        selected_thm_slugs = newly_written_thm_slugs | matched_existing_thm_slugs
    else:
        selected_thm_slugs = synced
    sol_budget = [10 ** 9]
    for path in sorted(files):
        if "/Solutions/" not in path:
            continue
        if src(path) in have_sources:
            continue
        stem = path.rsplit("/", 1)[1][len("Sol_"):-len(".lean")]
        s = stem if stem in synced else re.sub(r"_\d+$", "", stem)
        if s not in synced:
            continue
        if pattern and s not in selected_thm_slugs and not pattern.search(path):
            continue
        sid = files[path][:16]
        sol_rel = f"dag/Solutions/{s}/Sub_{sid}.lean"
        if (dag.root / sol_rel).exists() or (out / sol_rel).exists():
            continue
        item = formalpedia.parse(path, mirror.read(files[path]))
        if item.header.get("status") not in ("ACCEPTED", "SKETCH_ACCEPTED"):
            continue
        # Ensure all imported theorem/definition dependencies of this solution are present.
        deps_ok = True
        for m in D.split_header(item.body)[0]:
            if not m.startswith(("Definitions.", "Theorems.")):
                continue
            dep = module_path(m)
            if m.startswith("Theorems.Thm_"):
                dep_slug = m[len("Theorems.Thm_"):]
                mapped = thm_slug_to_def.get(dep_slug)
                target = f"dag/Definitions/Def_{mapped}.lean" if mapped else None
            else:
                target = D.path_of(m)
            if target and ((dag.root / target).exists() or (out / target).exists()):
                continue
            if dep and dep in files:
                if not add(dep, sol_budget):
                    deps_ok = False
                    break
            else:
                deps_ok = False
                break
        if not deps_ok:
            counts["skipped"] += 1
            continue
        def_mod = thm_slug_to_def.get(s, s)
        target_mod = f"Definitions.Def_{def_mod}"
        pt = item.header.get("proof_type", "prove")
        hyp_props: list[str] = []
        if pt == "disprove":
            sol_ty = f"¬ {item.name}"
        else:
            rec_uses = item.header.get("uses")
            parsed_uses: list[str] = []
            if isinstance(rec_uses, list):
                parsed_uses = [str(u).strip() for u in rec_uses if str(u).strip()]
            elif isinstance(rec_uses, str) and rec_uses.strip():
                raw_u = rec_uses.strip()
                if raw_u.startswith("["):
                    try:
                        parsed_uses = [str(u).strip() for u in json.loads(raw_u) if str(u).strip()]
                    except json.JSONDecodeError:
                        parsed_uses = []
                if not parsed_uses:
                    parsed_uses = [u.strip(" \"'[]") for u in re.split(r"[,\s]+", raw_u) if u.strip(" \"'[]")]
            if parsed_uses:
                hyp_props = list(dict.fromkeys(parsed_uses))
            else:
                _, _, proof_rhs = item.body.partition(":=")
                dep_slugs = [
                    mm.group(1) for mm in re.finditer(r"\bimport\s+Theorems\.Thm_([A-Za-z0-9_]+)\b", item.body)
                    if mm.group(1) != s and mm.group(1) in thm_slug_to_prop
                ]
                for ds in dep_slugs:
                    hp = thm_slug_to_prop[ds]
                    used = bool(re.search(rf"(?<![A-Za-z0-9_.']){re.escape(hp)}(?![A-Za-z0-9_'])", proof_rhs))
                    if not used and "." in hp:
                        ns_part, short_part = hp.rsplit(".", 1)
                        if re.search(rf"(?m)^\s*(?:open|namespace)\s+[^\n]*\b{re.escape(ns_part)}\b", item.body):
                            used = bool(re.search(rf"(?<![A-Za-z0-9_.']){re.escape(short_part)}(?![A-Za-z0-9_'])", proof_rhs))
                    if used and hp not in hyp_props:
                        hyp_props.append(hp)
            sol_ty = " → ".join([*hyp_props, item.name]) if hyp_props else item.name
        sol_body = _rewrite_fp_imports(item.body)
        if target_mod not in D.split_header(sol_body)[0]:
            sol_body = f"import {target_mod}\n{sol_body}"
        sol_body = _solution_to_v2(sol_body, sol_ty, hyp_props=hyp_props)
        sh = D.solution_hash(sol_body)
        if sh in existing_sol_hashes.get(s, ()):
            continue
        existing_sol_hashes.setdefault(s, set()).add(sh)
        write_node(out, sol_rel, sol_body,
                   {"prop": item.name, "proof_type": pt,
                    "source": src(path)})
        counts["solution"] += 1
    return {"commit": rev, "env": env, **counts}


# -- command line --------------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    sub = ap.add_subparsers(dest="action", required=True)
    f = sub.add_parser("fetch")
    f.add_argument("--repo", required=True)
    f.add_argument("--base", required=True, help="the event's base commit")
    f.add_argument("--head", required=True, help="the event's head commit")
    f.add_argument("--out", type=Path, required=True)
    p = sub.add_parser("precheck")
    p.add_argument("--dag", type=Path, required=True)
    p.add_argument("--fetched", type=Path, required=True, help="the output of `fetch`")
    p.add_argument("--author", required=True)
    p.add_argument("--permission", help="the author's permission on the repository (GitHub's "
                   "`admin`, `write`, `read` or `none`), for the `collaborators` mode")
    p.add_argument("--branch", help="PR head branch name (for R1 task vs admin check)")
    p.add_argument("--first-commit-msg", help="first commit message of the PR (for R1 descriptor)")
    p.add_argument("--first-commit-msg-file", type=Path, help="file containing first commit message of the PR")
    p.add_argument("--draft", action="store_true", help="the PR is a draft (skips R4 summary check)")
    p.add_argument("--records", type=Path, help="checkout of the records branch")
    p.add_argument("--out", type=Path, required=True)
    c = sub.add_parser("check-result")
    c.add_argument("result", type=Path)
    d = sub.add_parser("decide")
    d.add_argument("--precheck", type=Path, required=True)
    d.add_argument("--result", type=Path)
    d.add_argument("--dag", type=Path, help="checkout of the DAG's main (for R2/R3 checks)")
    d.add_argument("--records", type=Path, help="checkout of the records branch (for R2/R3 checks)")
    d.add_argument("--author", required=True)
    d.add_argument("--event", default="pull_request_target")
    d.add_argument("--env", help="the environment the gate verified in")
    d.add_argument("--revision", help="the commit the gate verified")
    d.add_argument("--exit-code", type=Path, help="a file with the verifier's exit status")
    d.add_argument("--out", type=Path, required=True)
    lb = sub.add_parser("labels", help="the label edits for a decision (`add L` / `remove L`)")
    lb.add_argument("--decision", type=Path, required=True)
    lb.add_argument("--current", required=True, help="the pull request's labels, a JSON list")
    r = sub.add_parser("records")
    r.add_argument("--result", type=Path, required=True)
    r.add_argument("--records", type=Path, required=True)
    r.add_argument("--env", required=True, help="the environment, from the workflow")
    r.add_argument("--author")
    r.add_argument("--pr", type=int)
    r.add_argument("--commit")
    r.add_argument("--run")
    i = sub.add_parser("index")
    i.add_argument("--dag", type=Path, required=True)
    i.add_argument("--records", type=Path)
    i.add_argument("--out", type=Path, required=True)
    i.add_argument("--core", type=Path)
    rp = sub.add_parser("reverify-plan")
    rp.add_argument("--dag", type=Path, required=True)
    rp.add_argument("--records", type=Path)
    rp.add_argument("--env", required=True)
    rp.add_argument("--limit", type=int, default=200)
    rp.add_argument("--out", type=Path, required=True)
    s = sub.add_parser("std-manifest")
    s.add_argument("--dag", type=Path, required=True)
    s.add_argument("--tag", required=True)
    s.add_argument("--core", type=Path, default=D.CORE)
    n = sub.add_parser("init")
    n.add_argument("dir", type=Path)
    n.add_argument("--core-url", required=True)
    n.add_argument("--core-rev", required=True)
    n.add_argument("--image", required=True, help="the environment image, pinned by digest")
    n.add_argument("--owner", required=True, help="the maintainers' GitHub login or team")
    n.add_argument("--repo", required=True,
                   help="the GitHub repository it will be pushed to, OWNER/NAME")
    n.add_argument("--env-id", default="env-1")
    n.add_argument("--core-path", type=Path, help="require the core by path (local testing)")
    m = sub.add_parser("import-server")
    m.add_argument("data_dir", type=Path)
    m.add_argument("--out", type=Path, required=True)
    fp = sub.add_parser("formalpedia")
    fp.add_argument("--dag", type=Path, required=True)
    fp.add_argument("--out", type=Path, required=True)
    fp.add_argument("--mirror", type=Path, default=Path("formalpedia-mirror"))
    fp.add_argument("--url")
    fp.add_argument("--env")
    fp.add_argument("--match")
    fp.add_argument("--limit", type=int)
    a = ap.parse_args(argv)

    if a.action == "fetch":
        rows = fetch(a.repo, a.out, os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN"),
                     a.base, a.head)
        print(f"{len(rows)} changed files")
    elif a.action == "precheck":
        fetched = json.loads((a.fetched / "files.json").read_text())
        first_msg = a.first_commit_msg
        if first_msg is None and a.first_commit_msg_file and a.first_commit_msg_file.is_file():
            first_msg = a.first_commit_msg_file.read_text()
        out = precheck(D.Dag(a.dag), fetched["files"], a.fetched / "files", a.author,
                       fetched.get("revision"), a.permission, branch=a.branch,
                       first_commit_msg=first_msg, pr_ready=not a.draft,
                       records_dir=a.records)
        a.out.write_text(json.dumps(out, indent=1) + "\n")
        for line in out["problems"]:
            print(line)
        print("precheck:", "ok" if out["ok"] else "failed")
        if gh := os.environ.get("GITHUB_OUTPUT"):
            with open(gh, "a") as g:
                g.write(f"ok={'true' if out['ok'] else 'false'}\nrevision={out['revision'] or ''}\n")
    elif a.action == "check-result":
        check_result(a.result)
        print("the result has the expected shape")
    elif a.action == "decide":
        pre = json.loads(a.precheck.read_text())
        res = check_result(a.result) if a.result and a.result.exists() else None
        code = None
        if a.exit_code is not None:
            try:
                code = int(a.exit_code.read_text().strip())
            except (OSError, ValueError):
                code = None
        base_dag = D.Dag(a.dag) if a.dag else None
        recs = D.read_records(a.records) if a.records else None
        out = decide(pre, res, a.author, a.event, a.env or None, a.revision or None,
                     code if a.exit_code is not None else 0, base=base_dag, records=recs)
        a.out.write_text(json.dumps(out, indent=1) + "\n")
        print(out["comment"])
        return 0 if out["conclusion"] == "success" else 1
    elif a.action == "labels":
        wanted = json.loads(a.decision.read_text())["labels"]
        current = json.loads(a.current or "[]")
        for op, label in label_changes([str(c) for c in current], wanted):
            print(op, label)
    elif a.action == "records":
        res = check_result(a.result)
        recs = append_records(res, a.records, {"author": a.author, "pr": a.pr,
                                               "commit": a.commit, "run": a.run}, a.env)
        print(f"{len(recs)} records appended to {res['env']}.jsonl")
    elif a.action == "index":
        ix = index(D.Dag(a.dag), D.read_records(a.records), a.core)
        a.out.mkdir(parents=True, exist_ok=True)
        (a.out / "index.json").write_text(json.dumps(ix, indent=1) + "\n")
        (a.out / "INDEX.md").write_text(index_markdown(ix))
        print(f"{len(ix['nodes'])} nodes indexed")
    elif a.action == "reverify-plan":
        plan = reverify_plan(D.Dag(a.dag), D.read_records(a.records), a.env)[: a.limit]
        a.out.write_text(json.dumps(plan, indent=1) + "\n")
        print(f"{len(plan)} nodes to check again in {a.env}")
    elif a.action == "std-manifest":
        data = std_release(a.dag, a.tag, a.core.resolve())
        print(f"{len(data['releases'][a.tag])} std modules in release {a.tag}")
    elif a.action == "init":
        init(a.dir, a.core_url, a.core_rev, a.image, a.owner, a.env_id,
             a.core_path.resolve() if a.core_path else None, repo=a.repo)
        print(f"{a.dir}: a new DAG repository (apply the GitHub settings of the core's "
              "docs/GITHUB_PLATFORM.md, section 10)")
    elif a.action == "import-server":
        print(json.dumps(import_server(a.data_dir, a.out)))
    elif a.action == "formalpedia":
        print(json.dumps(formalpedia_items(D.Dag(a.dag), a.out, a.mirror, a.env, a.match,
                                           a.limit, a.url)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
