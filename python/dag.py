"""The DAG: layout, names, hashes, records and status (docs/GITHUB_PLATFORM.md). Standard library
only, and no Lean: CI's trusted jobs (precheck, records, index) use this module without running any
code of a pull request, and so do the verifier (`dag_verify.py`) and the client (`sigaba_neo.py`).

A DAG checkout has this layout:

    env/environments.json   base environments            env/std.json   std releases
    meta/trusted.json       submission mode and lists     meta/assumptions.json   claim metadata
    meta/promotions.json    DAG node -> std declaration
    dag/Definitions/Def_<name>.lean (+ .json)
    dag/Solutions/<slug>/Sub_<id>.lean (+ .json)
    dag/Notes/<slug>.md

and verification records live on the `records` branch, one JSON object per line in
`<env id>.jsonl`.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

# Support large exact decimal costs (e.g. 2^16384 = 4,933 digits) beyond Python 3.11's 4,300 default.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

CORE = Path(__file__).resolve().parents[1]
STD = "SigabaNeoStd"
DSL = "SigabaNeoDSL"

DEF_NAME = r"[A-Za-z_][A-Za-z0-9_]*"
THM_NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
SLUG = r"[A-Za-z_][A-Za-z0-9_']*"
SUB_ID = r"[A-Za-z0-9_]{1,64}"
NOTE_SLUG = r"[a-z0-9][a-z0-9-]{0,79}"
ENV_ID = r"[a-z0-9][a-z0-9.-]{0,63}"

PATHS = {
    "definition": re.compile(rf"dag/Definitions/Def_({DEF_NAME})\.(lean|json)"),
    "solution": re.compile(rf"dag/Solutions/({SLUG})/Sub_({SUB_ID})\.(lean|json)"),
    "note": re.compile(rf"dag/Notes/({NOTE_SLUG})\.md"),
}

# Modules a DAG file may import, by root (and the core's trusted definitions). Anything else is
# rejected, in particular `Solutions.*`, `SigabaNeo.Platform*` (its commands write files) and
# `Lake`.
IMPORT_ROOTS = {"Init", "Std", "Lean", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
                "ProofWidgets", "ImportGraph", "LeanSearchClient", "Cslib", "CslibFrontier", STD,
                DSL, "Definitions"}
IMPORT_CORE = ("SigabaNeo.Trusted",)

ACCEPTED = ("ACCEPTED", "SKETCH_ACCEPTED")
STATUSES = ("OK", "ACCEPTED", "SKETCH_ACCEPTED", "CE", "WA", "SORRY", "FAILED", "DUPLICATE",
            "LINT", "ERROR")

# One pull request may register a large batch of nodes at once (for example a whole library
# moved into the DAG). The gate's run time is the practical bound.
LIMITS = {"files": 5000, "file_bytes": 4 * 1024 * 1024, "total_bytes": 96 * 1024 * 1024}


def slug(name: str) -> str:
    """Prove2Me's module slug of a theorem name."""
    return name.replace(".", "_")


def imports_of(text: str) -> list[str]:
    """Every imported module of a Lean file (handling multiline `import\\n  Mod` and ignoring comments)."""
    return split_header(text)[0]


def _header_tokens(text: str):
    """The tokens of a Lean file from its start, skipping whitespace and comments: (token, start,
    end) for each, until the end of the file."""
    i, n = 0, len(text)
    while i < n:
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            j = i
            while j < n and not text[j].isspace() and not text.startswith("--", j) and \
                    not text.startswith("/-", j):
                j += 1
            yield text[i:j], i, j
            i = j


def split_header(text: str) -> tuple[list[str], str]:
    """The imports of a Lean file, and the rest: its header (`module`, `prelude`, and
    `[public] [meta] import [all] M` lines, with any comments) is read token by token, and the rest
    starts right after its last token."""
    imports, end, expect_name = [], 0, False
    for tok, _, stop in _header_tokens(text):
        if expect_name:
            if tok == "all":
                end = stop
                continue
            imports.append(tok)
            end, expect_name = stop, False
        elif tok in ("module", "prelude", "public", "meta", "private"):
            end = stop
        elif tok == "import":
            end, expect_name = stop, True
        else:
            break
    return imports, text[end:]


def import_problem(module: str, disproof: bool = False) -> str | None:
    """Why a DAG file may not import `module`, or None."""
    root = module.split(".")[0]
    if module.startswith(IMPORT_CORE):
        return None
    if root not in IMPORT_ROOTS:
        return f"import {module}: not allowed (allowed roots: {', '.join(sorted(IMPORT_ROOTS))}, " \
               f"{', '.join(IMPORT_CORE)})"
    if root == "Definitions" and not re.fullmatch(rf"Definitions\.Def_{DEF_NAME}", module):
        return f"import {module}: definitions are `Definitions.Def_<name>`"
    return None


def ends_in_sorry(text: str) -> bool:
    """A theorem node's statement ends in `:= by sorry` (whitespace between the tokens allowed, as
    the assembler's `p2m_apply%` rewriting allows it)."""
    return re.search(r":=\s*by\s+sorry\s*$", text) is not None


def module_of(path: str) -> str:
    """`dag/Theorems/Thm_x.lean` -> `Theorems.Thm_x`."""
    return path.removeprefix("dag/").removesuffix(".lean").replace("/", ".")


def path_of(module: str) -> str:
    return "dag/" + module.replace(".", "/") + ".lean"


def classify(path: str) -> tuple[str, re.Match] | None:
    for kind, rx in PATHS.items():
        if m := rx.fullmatch(path):
            return kind, m
    return None


# -- normalized text and hashes ------------------------------------------------------------------


def strip_comments(text: str) -> str:
    """Lean text without comments (`--` to the end of the line, nested `/- … -/`, docstrings
    included), keeping string and character literals intact."""
    out, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i: j + 1])
            i = j + 1
        elif c == "'" and i + 2 < n and (text[i + 2] == "'" or (text[i + 1] == "\\" and
                                                               i + 3 < n and text[i + 3] == "'")):
            j = i + (3 if text[i + 2] == "'" else 4)
            out.append(text[i:j])
            i = j
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def normalize(text: str) -> str:
    """The text that identifies a Lean file: comments removed, line endings unified, trailing
    spaces and blank lines dropped. Indentation is kept (it decides the structure of tactic
    blocks), so this never identifies two files that parse differently."""
    lines = strip_comments(text.replace("\r\n", "\n").replace("\r", "\n")).split("\n")
    return "\n".join(l.rstrip() for l in lines if l.strip()) + "\n"


def sha(*parts: str) -> str:
    h = hashlib.sha256()
    for p in parts:
        b = p.encode()
        h.update(f"{len(b)}:".encode() + b)
    return h.hexdigest()


def solution_hash(text: str) -> str:
    """A solution's identity: its normalized text."""
    return sha("sigaba-neo solution v1", normalize(text))


def semantic_id(data: dict) -> str:
    """The semantic ID of a node from `#sigaba_neo_platform_semantic`'s data: a Merkle hash over its
    units (SigabaNeo/Platform/SemanticId.lean)."""
    units: dict = data["units"]
    memo: dict[str, str] = {}

    def unit(key: str) -> str:
        stack, active = [(key, False)], set()
        while stack:                         # iterative post-order (closures can be deep)
            k, children_done = stack.pop()
            if k in memo:
                continue
            u = units[k]
            if children_done:
                active.discard(k)
                memo[k] = sha("unit", k, u["form"], *[f"{r} {memo[r]}" for r in u["refs"]])
                continue
            if k in active:
                raise ValueError(f"the units form a cycle through {k}")
            active.add(k)
            stack.append((k, True))
            stack.extend((r, False) for r in u["refs"] if r not in memo)
        return memo[key]

    root = data["root"]
    return sha(f"sigaba-neo {data['kind']} node v1", root["form"],
               *[f"{r} {unit(r)}" for r in root["refs"]])


def prop_semantic_ids(data: dict) -> dict[str, str]:
    """Body semantic IDs for every closed `Prop` constant declared by a definition module, computed
    against the same `units` closure returned by `#sigaba_neo_platform_semantic`."""
    props = data.get("props") or {}
    if not props:
        return {}
    units: dict = data["units"]
    memo: dict[str, str] = {}

    def unit(key: str) -> str:
        stack, active = [(key, False)], set()
        while stack:
            k, children_done = stack.pop()
            if k in memo:
                continue
            u = units[k]
            if children_done:
                active.discard(k)
                memo[k] = sha("unit", k, u["form"], *[f"{r} {memo[r]}" for r in u["refs"]])
                continue
            if k in active:
                raise ValueError(f"the units form a cycle through {k}")
            active.add(k)
            stack.append((k, True))
            stack.extend((r, False) for r in u["refs"] if r not in memo)
        return memo[key]

    return {
        name: sha("sigaba-neo prop node v1", root["form"], *[f"{r} {unit(r)}" for r in root["refs"]])
        for name, root in sorted(props.items())
    }


def text_fingerprint(core: Path = CORE) -> str:
    """The base environment's fingerprint as the core sees it: toolchain, package pins, and the
    core's own trusted and platform sources, and the definition language `SigabaNeoDSL`, whose
    vocabulary is part of every definition's meaning (not std, which `std_manifest` covers)."""
    h = hashlib.sha256(f"toolchain {(core / 'lean-toolchain').read_text().strip()}\n".encode())
    for p in json.loads((core / "lake-manifest.json").read_text())["packages"]:
        h.update(f"package {p['name']} {p.get('rev')}\n".encode())
    sources = sorted((core / "SigabaNeo").rglob("*.lean")) + [core / "SigabaNeo.lean"]
    if (core / DSL).is_dir():
        sources += sorted((core / DSL).rglob("*.lean"))
    if (core / f"{DSL}.lean").is_file():
        sources.append(core / f"{DSL}.lean")
    for f in sources:
        h.update(f"file {f.relative_to(core)} {sha(normalize(f.read_text()))}\n".encode())
    return h.hexdigest()


def std_manifest(core: Path = CORE) -> dict[str, str]:
    """Every std module and its hash: its normalized text and the hashes of the std modules it
    imports (a Merkle hash, so equal hashes mean equal meaning given the same base environment)."""
    files = {".".join(p.relative_to(core).with_suffix("").parts): p
             for p in sorted((core / STD).rglob("*.lean"))}
    files[STD] = core / f"{STD}.lean"
    texts = {m: p.read_text() for m, p in files.items()}
    deps = {m: sorted({i for i in imports_of(t) if i == STD or i.startswith(STD + ".")})
            for m, t in texts.items()}
    out: dict[str, str] = {}

    def h(m: str, path: tuple = ()) -> str:
        if m in out:
            return out[m]
        if m in path:
            raise ValueError(f"import cycle through {m}")
        if m not in texts:
            raise ValueError(f"{m} is imported but does not exist")
        ds = [f"import {d} {h(d, path + (m,))}" for d in deps[m]]
        out[m] = sha("sigaba-neo std-module v1", m, normalize(texts[m]), *ds)
        return out[m]

    for m in sorted(texts):
        h(m)
    return dict(sorted(out.items()))


def std_closure(modules: list[str], core: Path = CORE) -> list[str]:
    """The std modules `modules` import, transitively (from the core's sources)."""
    seen, todo = set(), [m for m in modules if m == STD or m.startswith(STD + ".")]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        p = core / (m.replace(".", "/") + ".lean")
        if p.exists():
            todo += [i for i in imports_of(p.read_text()) if i == STD or i.startswith(STD + ".")]
    return sorted(seen)


# -- notes ---------------------------------------------------------------------------------------

REF = re.compile(rf"(prop|definition):({THM_NAME})|solution:({SLUG})/Sub_({SUB_ID})|"
                 rf"note:({NOTE_SLUG})")


def front_matter(text: str) -> tuple[dict, str]:
    """A note's front matter (a small YAML subset: `key: value` and `key: [a, b]`) and body."""
    if not text.startswith("---\n"):
        raise ValueError("a note starts with front matter between `---` lines")
    end = text.find("\n---\n", 4)
    if end < 0:
        raise ValueError("the front matter is not closed by a `---` line")
    meta: dict = {}
    for line in text[4:end].split("\n"):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        m = re.fullmatch(r"([a-z_]+):\s*(.*)", line.strip())
        if not m:
            raise ValueError(f"front matter line not understood: {line!r}")
        k, v = m.group(1), m.group(2).strip()
        if v.startswith("["):
            if not v.endswith("]"):
                raise ValueError(f"{k}: a list is written `[a, b]` on one line")
            meta[k] = [x.strip().strip("\"'") for x in v[1:-1].split(",") if x.strip()]
        else:
            meta[k] = v.strip("\"'")
    return meta, text[end + 5:]


# -- schemas -------------------------------------------------------------------------------------

SCHEMA_DIR = CORE / "schemas"


def validate(obj, schema: dict, where: str = "$") -> list[str]:
    """The problems of `obj` against a JSON Schema subset (type, required, properties,
    additionalProperties, enum, pattern, maxLength, items, minItems, maxItems, minimum)."""
    errs: list[str] = []
    types = {"object": dict, "array": list, "string": str, "integer": int, "boolean": bool,
             "number": (int, float), "null": type(None)}
    t = schema.get("type")
    if t is not None:
        allowed = t if isinstance(t, list) else [t]
        if not any(isinstance(obj, types[x]) and not (x in ("integer", "number") and
                                                      isinstance(obj, bool)) for x in allowed):
            return [f"{where}: expected {'/'.join(allowed)}"]
    if "enum" in schema and obj not in schema["enum"]:
        errs.append(f"{where}: must be one of {schema['enum']}")
    if isinstance(obj, str):
        if "pattern" in schema and not re.fullmatch(schema["pattern"], obj):
            errs.append(f"{where}: does not match {schema['pattern']}")
        if "maxLength" in schema and len(obj) > schema["maxLength"]:
            errs.append(f"{where}: longer than {schema['maxLength']}")
    if isinstance(obj, (int, float)) and "minimum" in schema and obj < schema["minimum"]:
        errs.append(f"{where}: less than {schema['minimum']}")
    if isinstance(obj, dict):
        for k in schema.get("required", []):
            if k not in obj:
                errs.append(f"{where}: missing `{k}`")
        props = schema.get("properties", {})
        extra = schema.get("additionalProperties", True)
        for k, v in obj.items():
            if k in props:
                errs += validate(v, props[k], f"{where}.{k}")
            elif extra is False:
                errs.append(f"{where}: unknown key `{k}`")
            elif isinstance(extra, dict):
                errs += validate(v, extra, f"{where}.{k}")
    if isinstance(obj, list):
        if "minItems" in schema and len(obj) < schema["minItems"]:
            errs.append(f"{where}: fewer than {schema['minItems']} items")
        if "maxItems" in schema and len(obj) > schema["maxItems"]:
            errs.append(f"{where}: more than {schema['maxItems']} items")
        if "items" in schema:
            for i, v in enumerate(obj):
                errs += validate(v, schema["items"], f"{where}[{i}]")
    return errs


def schema(name: str) -> dict:
    return json.loads((SCHEMA_DIR / f"{name}.schema.json").read_text())


def node_meta_problems(kind: str, path: str, meta: dict | None, m) -> list[str]:
    if meta is None:
        return [f"{path}: its metadata file (.json) is missing"]
    probs = validate(meta, schema(kind), "metadata")
    if probs:
        return probs
    if kind == "definition" and meta["name"] != m.group(1):
        return [f"metadata: `name` is {meta['name']}, but the file is Def_{m.group(1)}"]
    if kind == "solution" and slug(meta["prop"]) != m.group(1):
        return [f"metadata: `prop` {meta['prop']} has the slug {slug(meta['prop'])}, "
                f"but the directory is {m.group(1)}"]
    return []


# -- a DAG checkout ------------------------------------------------------------------------------


@dataclass
class Node:
    kind: str                 # definition, theorem, solution, note
    path: str                 # repository path of the .lean or .md file
    name: str                 # definition name, theorem name, solution's theorem name, note slug
    text: str
    meta: dict = field(default_factory=dict)

    @property
    def module(self) -> str | None:
        return module_of(self.path) if self.path.endswith(".lean") else None

    @property
    def imports(self) -> list[str]:
        return imports_of(self.text) if self.path.endswith(".lean") else []


def extract_prop_decls(text: str) -> dict[str, str]:
    """Extract fully-qualified closed `def <Name> : Prop` declarations from Lean source text,
    ignoring comments, handling inline `@[...]` attributes, multiline headers, and tracking
    `namespace`/`section`/`end` scopes."""
    cleaned = strip_comments(text)
    out: dict[str, str] = {}
    ns_re = re.compile(r"^\s*namespace\s+([A-Za-z_][\w.']*)\s*$")
    sec_re = re.compile(r"^\s*section(?:\s+([A-Za-z_][\w.']*))?\s*$")
    end_re = re.compile(r"^\s*end(?:\s+([A-Za-z_][\w.']*))?\s*$")
    attr_mod = r"(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable)\s+)*"
    def_prop_re = re.compile(rf"^\s*{attr_mod}def\s+([A-Za-z_][\w.']*)\s*:\s*Prop(?:\s*:=(.*)|\s*$)")
    def_head_re = re.compile(rf"^\s*{attr_mod}def\s+([A-Za-z_][\w.']*)\s*$")
    def_bare_re = re.compile(rf"^\s*{attr_mod}def\s*$")
    scopes: list[tuple[str, list[str]]] = []
    lines = cleaned.splitlines()
    for idx, line in enumerate(lines):
        if m := ns_re.match(line):
            scopes.append(("namespace", m.group(1).split(".")))
        elif m := sec_re.match(line):
            scopes.append(("section", m.group(1).split(".") if m.group(1) else []))
        elif m := end_re.match(line):
            if m.group(1):
                parts = m.group(1).split(".")
                while parts and scopes:
                    kind_s, cur = scopes[-1]
                    if not cur:
                        break
                    if len(cur) <= len(parts) and parts[-len(cur):] == cur:
                        del parts[-len(cur):]
                        scopes.pop()
                    elif kind_s == "namespace" and len(cur) > len(parts) and cur[-len(parts):] == parts:
                        scopes[-1] = ("namespace", cur[:-len(parts)])
                        parts = []
                    else:
                        break
            elif scopes:
                scopes.pop()
        else:
            raw = None
            stmt_line = line.strip()
            need_rhs = False
            rhs_start = idx + 1
            if m := def_prop_re.match(line):
                raw = m.group(1)
                if m.group(2) is None or not m.group(2).strip():
                    need_rhs = True
            elif hm := def_head_re.match(line):
                for j in range(idx + 1, len(lines)):
                    s = lines[j].strip()
                    if not s:
                        continue
                    if pm := re.match(r"^:\s*Prop(?:\s*:=(.*)|\s*$)", s):
                        raw = hm.group(1)
                        stmt_line = f"{stmt_line} {s}"
                        if pm.group(1) is None or not pm.group(1).strip():
                            need_rhs = True
                            rhs_start = j + 1
                    break
            elif def_bare_re.match(line):
                for j in range(idx + 1, len(lines)):
                    s = lines[j].strip()
                    if not s:
                        continue
                    if nm := re.match(r"^([A-Za-z_][\w.']*)\s*:\s*Prop(?:\s*:=(.*)|\s*$)", s):
                        raw = nm.group(1)
                        stmt_line = f"{stmt_line} {s}"
                        if nm.group(2) is None or not nm.group(2).strip():
                            need_rhs = True
                            rhs_start = j + 1
                    elif nm := re.match(r"^([A-Za-z_][\w.']*)\s*$", s):
                        for k in range(j + 1, len(lines)):
                            s2 = lines[k].strip()
                            if not s2:
                                continue
                            if pm := re.match(r"^:\s*Prop(?:\s*:=(.*)|\s*$)", s2):
                                raw = nm.group(1)
                                stmt_line = f"{stmt_line} {s} {s2}"
                                if pm.group(1) is None or not pm.group(1).strip():
                                    need_rhs = True
                                    rhs_start = k + 1
                            break
                    break
            if raw is not None and need_rhs:
                for nxt in lines[rhs_start:]:
                    s = nxt.strip()
                    if not s:
                        continue
                    stmt_line = f"{stmt_line} {s}"
                    if ":=" in stmt_line and stmt_line.split(":=", 1)[1].strip():
                        break
            if raw is not None:
                ns_parts = [p for k_s, ps in scopes if k_s == "namespace" for p in ps]
                if raw.startswith("_root_."):
                    full = raw.removeprefix("_root_.")
                elif ns_parts:
                    full = ".".join(ns_parts) + "." + raw
                else:
                    full = raw
                out[full] = stmt_line
    return out


class Dag:
    """A DAG checkout (or any directory with its layout)."""

    def __init__(self, root: Path):
        self.root = Path(root)
        self._nodes: list[Node] | None = None

    def read_json(self, rel: str, default=None):
        p = self.root / rel
        return json.loads(p.read_text()) if p.exists() else default

    def nodes(self) -> list[Node]:
        if self._nodes is None:
            self._nodes = []
            base = self.root / "dag"
            files = sorted(p for p in base.rglob("*") if p.is_file()) if base.is_dir() else []
            for p in files:
                rel = str(p.relative_to(self.root))
                c = classify(rel)
                if c is None or rel.endswith(".json"):
                    continue
                kind, m = c
                text = p.read_text()
                meta = {}
                if kind == "note":
                    try:
                        meta = front_matter(text)[0]
                    except ValueError:
                        meta = {}
                    name = m.group(1)
                else:
                    js = p.with_suffix(".json")
                    meta = json.loads(js.read_text()) if js.exists() else {}
                    name = m.group(1) if kind == "definition" else meta.get("prop", m.group(1))
                self._nodes.append(Node(kind, rel, name, text, meta))
        return self._nodes

    def by_kind(self, kind: str) -> list[Node]:
        return [n for n in self.nodes() if n.kind == kind]

    def definition(self, name: str) -> Node | None:
        return next((n for n in self.by_kind("definition") if n.name == name), None)

    def solutions(self, prop_name: str) -> list[Node]:
        d = slug(prop_name)
        return [
            n for n in self.by_kind("solution")
            if n.path.startswith(f"dag/Solutions/{d}/")
            and (not n.meta.get("prop") or n.meta.get("prop") == prop_name)
        ]

    def resolve_ref(self, ref: str, known_props: set[str] | None = None) -> Node | str | None:
        """A note's reference (`prop:<LeanName>`, `definition:<name>`, `solution:<slug>/Sub_<id>`,
        `note:<slug>`)."""
        m = REF.fullmatch(ref)
        if not m:
            return None
        if m.group(1) == "prop":
            pname = m.group(2)
            if known_props is not None:
                return pname if pname in known_props else None
            # Without records, check if any definition file declares this closed Prop or a solution exists.
            if self.solutions(pname):
                return pname
            for n in self.by_kind("definition"):
                if pname in extract_prop_decls(n.text):
                    return n
            return None
        if m.group(1) == "definition":
            return self.definition(m.group(2))
        if m.group(3):
            p = f"dag/Solutions/{m.group(3)}/Sub_{m.group(4)}.lean"
            return next((n for n in self.by_kind("solution") if n.path == p), None)
        return next((n for n in self.by_kind("note") if n.name == m.group(5)), None)

    def config(self) -> dict:
        return self.read_json("meta/config.json", {})

    def environments(self) -> list[dict]:
        cfg = self.config()
        if isinstance(cfg.get("env"), dict):
            return [{**cfg["env"], "state": cfg["env"].get("state", "default")}]
        return self.read_json("env/environments.json", {"environments": []})["environments"]

    def environment(self, env_id: str | None = None) -> dict | None:
        envs = self.environments()
        if env_id is None:
            return next((e for e in envs if e.get("state") == "default"), envs[0] if envs else None)
        return next((e for e in envs if e.get("id") == env_id), None)

    def std_release(self, tag: str | None) -> dict[str, str]:
        rel = self.read_json("env/std.json", {"releases": {}})["releases"]
        if tag and tag in rel:
            return rel[tag]
        if (CORE / "SigabaNeoStd").is_dir():
            return std_manifest(CORE)
        return {}

    def trusted(self) -> dict:
        return self.read_json("meta/trusted.json", {"mode": "allowlist", "accept": [],
                                                     "automerge": []})


# -- records and status --------------------------------------------------------------------------


def read_records(d: Path | None) -> dict[str, list[dict]]:
    """env id -> its records, in order."""
    out: dict[str, list[dict]] = {}
    if d is None or not Path(d).is_dir():
        return out
    for p in sorted(Path(d).glob("*.jsonl")):
        out[p.stem] = [json.loads(l) for l in p.read_text().splitlines() if l.strip()]
    return out


def id_record(r: dict, kind: tuple[str, ...] = ("definition",)) -> bool:
    """A record that establishes a definition node's semantic ID (and its closed `Prop` IDs):
    a definition that passed (`OK`)."""
    return r.get("kind") in kind and bool(r.get("id")) and r.get("status") == "OK"


def compatible(stds: list[dict[str, str]]) -> dict[str, tuple[str, str]]:
    """The std modules on which `stds` (records' `std` fields) disagree: module -> two hashes.
    Records that agree can be combined in one proof; the others are `INCOMPATIBLE`."""
    seen: dict[str, str] = {}
    bad: dict[str, tuple[str, str]] = {}
    for s in stds:
        for m, h in s.items():
            if m in seen and seen[m] != h:
                bad[m] = (seen[m], h)
            seen.setdefault(m, h)
    return bad


@dataclass
class EnvStatus:
    """The derived state of the DAG in one environment, under its std release."""
    env: str
    props: dict[str, dict]               # prop name -> {status, path, solutions, id, drifted}
    solutions: dict[str, dict]           # solution path -> its valid record
    stale: list[str]                     # solutions verified only under other std hashes
    needs_port: list[str]                # solutions verified in other environments only
    claims: list[dict] = field(default_factory=list)
    declared_primitives: dict[str, list[str]] = field(default_factory=dict)   # def path -> [prim_id]
    declared_assumptions: dict[str, list[str]] = field(default_factory=dict)  # def path -> [a_id]
    initial_strengths: dict[tuple[str, str], int] = field(default_factory=dict)  # (a_id, p_id) -> H0
    proved_times: dict[str, str] = field(default_factory=dict)                # prop -> ISO timestamp


def status(dag: Dag, records: dict[str, list[dict]], env: dict) -> EnvStatus:
    """Statuses in `env`: a solution counts if it has an accepted record there whose std modules
    have the hashes of the environment's std release; a closed `Prop` definition is `Proved` when
    one of its counting proofs uses only `Proved` propositions (a cycle proves nothing), `Disproved`
    when a disproof counts, and `Open` otherwise."""
    eid = env["id"]
    recs = records.get(eid, [])
    first: dict[str, tuple[tuple, set]] = {}
    for rs in records.values():
        for r in rs:
            if id_record(r, ("definition",)):
                key = (r.get("author") == "reverify", r.get("time") or "~")
                for pname, pid in (r.get("props") or {}).items():
                    if pname not in first or key < first[pname][0]:
                        first[pname] = (key, {pid})
                    elif key == first[pname][0]:
                        first[pname][1].add(pid)
    ambiguous = {n for n, (_, ids) in first.items() if len(ids) > 1}
    first_ids = {n: next(iter(ids)) for n, (_, ids) in first.items() if len(ids) == 1}
    env_props: dict[str, tuple[str, str]] = {}
    claims: list[dict] = []
    seen_claims: set[tuple] = set()
    decl_prims: dict[str, list[str]] = {}
    decl_assumps: dict[str, list[str]] = {}
    init_h0: dict[tuple[str, str], int] = {}
    existing_defs = {n.path for n in dag.by_kind("definition")}
    for r in recs:
        if id_record(r, ("definition",)) and r["path"] in existing_defs:
            for pname, pid in (r.get("props") or {}).items():
                env_props[pname] = (r["path"], pid)
            if r.get("declared_primitives"):
                decl_prims[r["path"]] = list(r["declared_primitives"])
            if r.get("declared_assumptions"):
                decl_assumps[r["path"]] = list(r["declared_assumptions"])
            for c in r.get("claims") or []:
                ck = (c.get("prop"), c.get("claim_kind"), r["path"])
                if ck not in seen_claims:
                    seen_claims.add(ck)
                    claims.append(dict(c, path=r["path"]))
                if c.get("H0") is not None and c.get("assumption_id") and c.get("p_id"):
                    key_ap = (c["assumption_id"], c["p_id"])
                    h0_v = int(c["H0"])
                    if key_ap not in init_h0 or h0_v < init_h0[key_ap]:
                        init_h0[key_ap] = h0_v
                for prem in c.get("premises") or []:
                    if prem.get("H0") is not None and prem.get("assumption_id") and prem.get("p_id"):
                        key_ap = (prem["assumption_id"], prem["p_id"])
                        h0_v = int(prem["H0"])
                        if key_ap not in init_h0 or h0_v < init_h0[key_ap]:
                            init_h0[key_ap] = h0_v
    existing_sols = {n.path for n in dag.by_kind("solution")}
    valid: dict[str, dict] = {}
    stale: list[str] = []
    # Without a pinned release this hashes the entire Std tree. Load it once, on first use.
    release: dict[str, str] | None = None
    for r in recs:
        if r.get("kind") != "solution" or r.get("status") not in ACCEPTED:
            continue
        if r["path"] not in existing_sols:
            continue
        if imports := r.get("std"):
            if release is None:
                release = dag.std_release(env.get("std"))
            if any(release.get(m) != h for m, h in imports.items()):
                stale.append(r["path"])
                continue
        valid[r["path"]] = r
    stale = sorted(set(stale) - set(valid))
    others = {r["path"] for e, rs in records.items() if e != eid for r in rs
              if r.get("kind") == "solution" and r.get("status") in ACCEPTED}
    needs_port = sorted(p for p in others - set(valid) - set(stale)
                        if (dag.root / p).exists())
    by_prop: dict[str, list[dict]] = {}
    for p, r in valid.items():
        target = r.get("prop") or r.get("theorem")
        if target:
            by_prop.setdefault(target, []).append(r)
    all_props = set(env_props) | set(by_prop)
    drifted = {n for n in all_props if n in ambiguous or
               (n in env_props and n in first_ids and env_props[n][1] != first_ids[n])}
    checked = {n for n in all_props if n in env_props and n not in drifted}
    # Iterative bottom-up fixed-point over checked propositions (avoids RecursionError on deep
    # proof chains AND avoids circular sketch alternatives backdating the first grounded proof).
    out: dict[str, dict] = {}
    grounded: dict[str, str | None] = {}
    changed = True
    sorted_checked = sorted(checked)
    while changed:
        changed = False
        for name in sorted_checked:
            for r in by_prop.get(name, []):
                if r.get("proof_type", "prove") != "prove":
                    continue
                uses = r.get("uses", [])
                if not all(u in grounded for u in uses):
                    continue
                cand_parts = [t for t in [r.get("time"), *(grounded[u] for u in uses)] if t]
                cand = max(cand_parts) if cand_parts else None
                if name not in grounded:
                    grounded[name] = cand
                    changed = True
                elif cand is not None and (grounded[name] is None or cand < grounded[name]):
                    grounded[name] = cand
                    changed = True
    proved_times: dict[str, str] = {k: v for k, v in grounded.items() if v is not None}

    for name in sorted(all_props):
        rs = by_prop.get(name, [])
        st = "Open"
        if name in drifted:
            st = "Drifted"
        elif name not in checked:
            st = "Unchecked"
        elif any(r.get("proof_type") == "disprove" for r in rs):
            st = "Disproved"
        elif name in grounded:
            st = "Proved"
        path, pid = env_props.get(name, ("", None))
        out[name] = {"status": st, "path": path,
                     "solutions": sorted(r["path"] for r in rs),
                     "id": pid, "drifted": name in drifted}
    return EnvStatus(eid, out, valid, stale, needs_port, claims,
                     decl_prims, decl_assumps, init_h0, proved_times)


def effective_strengths(st: EnvStatus) -> dict[tuple[str, str], dict]:
    """Derive `H_eff(assumption_id, p_id)` from initial strengths `H₀` (where known) and all
    `Proved` `attack` and `refute_premise` claims. Returns `(a_id, p_id) -> {"bits": int, "by": [prop, ...]}`."""
    bounds: dict[tuple[str, str], dict] = {}
    for key, h0 in st.initial_strengths.items():
        bounds[key] = {"bits": h0, "by": ["initial"]}
    for c in st.claims:
        p = c.get("prop")
        if not p or st.props.get(p, {}).get("status") != "Proved":
            continue
        ck = c.get("claim_kind")
        a_id, p_id = c.get("assumption_id"), c.get("p_id")
        if not a_id or not p_id:
            continue
        bits: int | None = None
        if ck == "attack" and c.get("c") is not None:
            bits = int(c["c"])
        elif ck == "refute_premise" and c.get("k") is not None:
            bits = max(0, int(c["k"]) - 1)
        if bits is None:
            continue
        key = (a_id, p_id)
        cur = bounds.get(key)
        if cur is None or bits < cur["bits"]:
            bounds[key] = {"bits": bits, "by": [p]}
        elif bits == cur["bits"] and p not in cur["by"]:
            if cur["by"] == ["initial"]:
                cur["by"] = [p]
            else:
                cur["by"].append(p)
    return bounds


def submission_states(st: EnvStatus, h_eff: dict[tuple[str, str], dict]) -> list[dict]:
    """Evaluate every `submission` claim against current `H_eff`."""
    out = []
    for c in st.claims:
        if c.get("claim_kind") != "submission":
            continue
        p = c["prop"]
        p_st = st.props.get(p, {}).get("status", "Open")
        broken_by: list[str] = []
        for prem in c.get("premises") or []:
            a_id, p_id, k = prem.get("assumption_id"), prem.get("p_id"), prem.get("k")
            if a_id and p_id and k is not None:
                eff = h_eff.get((a_id, p_id))
                if eff is not None and int(k) > eff["bits"]:
                    broken_by.extend(eff["by"])
        n_val = int(c["N"]) if c.get("N") is not None else None
        out.append({
            "prop": p,
            "path": c.get("path", ""),
            "primitive_id": c.get("primitive_id"),
            "submission": c.get("submission"),
            "N": n_val,
            "cost": c.get("cost"),
            "premises": c.get("premises") or [],
            "status": p_st,
            "valid_now": not broken_by,
            "invalidated_by": sorted(set(broken_by)),
        })
    return out


def best_valid_cost(subs: list[dict], primitive_id: str | None = None) -> tuple[int | None, dict | None]:
    """`N*(G)`: minimum `N` among `Proved` and currently valid submissions (matching `primitive_id`
    when given), or `(None, None)`."""
    best_n: int | None = None
    best_s: dict | None = None
    for s in subs:
        if primitive_id is not None and s.get("primitive_id") != primitive_id:
            continue
        if s["status"] == "Proved" and s["valid_now"] and s["N"] is not None:
            if best_n is None or s["N"] < best_n:
                best_n, best_s = s["N"], s
    return best_n, best_s


def open_leaves(st: EnvStatus, roots: str | list[str]) -> list[str]:
    """The `Open` propositions reachable from `roots` through counting solutions' `uses` that have
    no counting solution of their own."""
    root_list = [roots] if isinstance(roots, str) else list(roots)
    seen, leaves, todo = set(), [], list(root_list)
    by_prop: dict[str, list[dict]] = {}
    for r in st.solutions.values():
        target = r.get("prop") or r.get("theorem")
        if target:
            by_prop.setdefault(target, []).append(r)
    while todo:
        t = todo.pop()
        if t in seen:
            continue
        seen.add(t)
        info = st.props.get(t)
        if info is None or info["status"] != "Open":
            continue
        rs = by_prop.get(t, [])
        if not rs:
            leaves.append(t)
        for r in rs:
            todo += r.get("uses", [])
    return sorted(leaves)


def reachable_props(st: EnvStatus, roots: list[str], extra_solutions: list[dict] | None = None) -> set[str]:
    """All propositions reachable from `roots` via solution `uses` edges of open (unsettled) nodes,
    consistent with `open_leaves`."""
    by_prop: dict[str, list[dict]] = {}
    extra_targets: set[str] = set()
    for r in st.solutions.values():
        target = r.get("prop") or r.get("theorem")
        if target:
            by_prop.setdefault(target, []).append(r)
    for r in (extra_solutions or []):
        target = r.get("prop") or r.get("theorem")
        if target:
            by_prop.setdefault(target, []).append(r)
            extra_targets.add(target)
    seen: set[str] = set()
    todo = list(roots)
    while todo:
        t = todo.pop()
        if t in seen:
            continue
        seen.add(t)
        info = st.props.get(t)
        if info is not None and info["status"] in ("Proved", "Disproved") and t not in extra_targets:
            continue
        for r in by_prop.get(t, []):
            todo.extend(r.get("uses", []))
    return seen


def scope_backup_props(dag: Dag, goal_fp: str, descriptors: list[dict] | None = None) -> set[str]:
    """Collect proposition names designated as explicit backups by task `title`/`scope` or by
    merged `research-summary` notes for `goal_fp`."""
    out: set[str] = set()
    prop_ref_re = re.compile(r"prop:([A-Za-z_][A-Za-z0-9_'.]*)")
    for d in descriptors or ():
        if d.get("goal") and d.get("goal") != goal_fp:
            continue
        txt = f"{d.get('title', '')} {d.get('scope', '')}"
        if re.search(r"\bbackup\b", txt, flags=re.I):
            tgt = d.get("target") or ""
            if tgt.startswith("prop:"):
                out.add(tgt.removeprefix("prop:"))
            for m in prop_ref_re.finditer(txt):
                out.add(m.group(1))
    goal_ref = f"note:goal-{goal_fp}"
    for n in dag.by_kind("note"):
        if "research-summary" not in (n.meta.get("tags") or []):
            continue
        refs = n.meta.get("refs") or []
        if goal_ref not in refs:
            continue
        if re.search(r"\bbackup\b", f"{n.meta.get('title', '')} {n.text}", flags=re.I):
            for r in refs:
                if isinstance(r, str) and r.startswith("prop:"):
                    out.add(r.removeprefix("prop:"))
    return out


def resolve_goal_anchors(dag: Dag, goal: dict, st: EnvStatus | None = None,
                         added: dict[str, str] | None = None,
                         require_verified_base: bool = False) -> list[str]:
    """Resolve canonical anchor definition refs (`definition:<Name>`) for a `primitive` or
    `assumption` goal from declaration metadata (verified records and tags), independent of
    list order in `goal["definitions"]`. When `st` has verified records, verified declarations
    take precedence; with `require_verified_base=True`, definitions already on `dag` must have
    verified declaration metadata in `st` (tags alone are accepted only for new definitions in
    `added`, which `decide()` then verifies against Lean output)."""
    kind = goal.get("kind")
    if kind not in ("primitive", "assumption"):
        return []
    verified: list[str] = []
    tagged: list[str] = []
    for dref in sorted(set(goal.get("definitions") or [])):
        if not dref.startswith("definition:"):
            continue
        name = dref.removeprefix("definition:")
        dpath = f"dag/Definitions/Def_{name}.lean"
        jpath = f"dag/Definitions/Def_{name}.json"
        is_added = bool(added and dpath in added)
        tags: list[str] = []
        if added and jpath in added:
            try:
                tags = json.loads(added[jpath]).get("tags") or []
            except Exception:
                tags = []
        elif (node := dag.definition(name)) is not None:
            tags = node.meta.get("tags") or []
        declared = False
        if st is not None:
            if kind == "primitive":
                declared = bool(st.declared_primitives.get(dpath))
            else:
                declared = bool(st.declared_assumptions.get(dpath))
        if declared:
            verified.append(dref)
        elif kind in tags and (is_added or not require_verified_base or st is None):
            tagged.append(dref)
    return verified if verified else tagged


def goal_cone(dag: Dag, st: EnvStatus, goal: dict, h_eff: dict[tuple[str, str], dict] | None = None,
              backup_props: set[str] | None = None) -> dict:
    """Compute `Cone(G)` and active research state for a goal (`primitive`, `assumption`, or
    `statement`)."""
    h_eff = h_eff if h_eff is not None else effective_strengths(st)
    subs = submission_states(st, h_eff)
    kind = goal.get("kind", "statement")
    seed_roots = [r.removeprefix("prop:") for r in goal.get("roots", []) if r.startswith("prop:")]
    defs = list(goal.get("definitions", []))
    active_roots: list[str] = []
    invalidated_roots: list[str] = []
    dominated_roots: list[str] = []
    active_premises: list[dict] = []
    best_n: int | None = None
    best_sub: dict | None = None
    prim_ids: set[str] = set()
    assump_ids: set[str] = set()
    sub_by_prop = {s["prop"]: s for s in subs}
    def_by_path = {n.path: n for n in dag.by_kind("definition")}

    if kind == "primitive":
        # Resolve canonical anchored primitive_id(s) from the goal's primitive definition records;
        # only fall back to seed submission roots if no definition in `defs` declares a primitive.
        for dref in defs:
            if dref.startswith("definition:"):
                dpath = f"dag/Definitions/Def_{dref.removeprefix('definition:')}.lean"
                prim_ids.update(st.declared_primitives.get(dpath, []))
        if not prim_ids:
            for s in subs:
                if s["prop"] in seed_roots and s.get("primitive_id"):
                    prim_ids.add(s["primitive_id"])
        matched = [
            s for s in subs
            if (prim_ids and s.get("primitive_id") in prim_ids)
            or (not prim_ids and s["prop"] in seed_roots)
        ]
        best_n, best_sub = best_valid_cost(matched)
        best_assumps = {prem.get("assumption_id") for prem in (best_sub or {}).get("premises", [])
                        if prem.get("assumption_id")}
        for s in matched:
            if not s["valid_now"]:
                invalidated_roots.append(s["prop"])
                continue
            s_assumps = {prem.get("assumption_id") for prem in s.get("premises", [])
                         if prem.get("assumption_id")}
            s_node = def_by_path.get(s.get("path", ""))
            s_tags = set((s_node.meta.get("tags") or []) if s_node else [])
            marked_backup = (
                ("backup" in s_tags)
                or (s["prop"] in seed_roots)
                or (s["prop"] in (backup_props or ()))
            )
            is_backup = bool(best_sub and s_assumps != best_assumps and marked_backup)
            if (s["status"] == "Open" and best_n is not None and s["N"] is not None
                    and s["N"] >= best_n and not is_backup):
                dominated_roots.append(s["prop"])
                continue
            if s["prop"] not in active_roots:
                active_roots.append(s["prop"])
            for prem in s["premises"]:
                active_premises.append(dict(prem, submission=s["prop"]))
        for r in seed_roots:
            if r not in sub_by_prop and r not in active_roots:
                active_roots.append(r)
    elif kind == "assumption":
        for dref in defs:
            if dref.startswith("definition:"):
                dpath = f"dag/Definitions/Def_{dref.removeprefix('definition:')}.lean"
                assump_ids.update(st.declared_assumptions.get(dpath, []))
        handled: set[str] = set()
        for c in st.claims:
            if c.get("claim_kind") not in ("attack", "attack_family", "refute_premise"):
                continue
            p = c["prop"]
            if not ((assump_ids and c.get("assumption_id") in assump_ids) or p in seed_roots):
                continue
            handled.add(p)
            if c["claim_kind"] == "attack" and c.get("c") is not None:
                eff = h_eff.get((c.get("assumption_id"), c.get("p_id")))
                if st.props.get(p, {}).get("status") == "Open" and eff is not None and int(c["c"]) >= eff["bits"]:
                    dominated_roots.append(p)
                    continue
            if p not in active_roots:
                active_roots.append(p)
        for r in seed_roots:
            if r not in handled and r not in active_roots:
                active_roots.append(r)
    else:
        active_roots = list(seed_roots)

    cone_props = reachable_props(st, active_roots)
    leaves = open_leaves(st, active_roots)
    # Assumption definitions imported by nodes in the cone or declaring active premises.
    assumptions: set[str] = set()
    def_by_path = {n.path: n for n in dag.by_kind("definition")}
    for n in def_by_path.values():
        if "assumption" in (n.meta.get("tags") or []):
            if f"definition:{n.name}" in defs:
                assumptions.add(f"definition:{n.name}")
    for p in cone_props:
        path = st.props.get(p, {}).get("path")
        node = def_by_path.get(path) if path else None
        if node:
            for imp in node.imports:
                if imp.startswith("Definitions.Def_"):
                    dn = dag.definition(imp.removeprefix("Definitions.Def_"))
                    if dn and ("assumption" in (dn.meta.get("tags") or []) or dn.path in st.declared_assumptions):
                        assumptions.add(f"definition:{dn.name}")
    active_aids = {prem.get("assumption_id") for prem in active_premises if prem.get("assumption_id")}
    if active_aids:
        for dpath, aids in st.declared_assumptions.items():
            if active_aids.intersection(aids):
                if (dn := def_by_path.get(dpath)):
                    assumptions.add(f"definition:{dn.name}")
    return {
        "kind": kind,
        "anchors": resolve_goal_anchors(dag, goal, st=st) if kind in ("primitive", "assumption") else [],
        "primitive_ids": sorted(prim_ids),
        "assumption_ids": sorted(assump_ids),
        "active_roots": sorted(set(active_roots)),
        "invalidated_roots": sorted(set(invalidated_roots)),
        "dominated_roots": sorted(set(dominated_roots)),
        "props": sorted(cone_props),
        "leaves": leaves,
        "assumptions": sorted(assumptions),
        "active_premises": active_premises,
        "best_cost": best_n,
        "best_submission": best_sub,
    }


def in_degrees(dag: Dag) -> dict[str, int]:
    """How many solutions and definitions import each definition module."""
    deg: dict[str, int] = {}
    for n in dag.nodes():
        for m in set(n.imports):
            if m.startswith("Definitions."):
                deg[m] = deg.get(m, 0) + 1
    return deg
