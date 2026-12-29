#!/usr/bin/env python3
"""Deterministic metadata for a provisioned Core release. Verification uses exact source bytes."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

CORE = Path(__file__).resolve().parents[1]
STD = "SigabaNeoStd"


def imports_of(text: str) -> list[str]:
    """Read the module names of a Lean header for release hashing and generic fixture checks.

    Project verification uses Lake and Lean's parser, including the actual loaded import closure.
    """
    tokens = iter(strip_comments(text).split())
    imports = []
    for token in tokens:
        if token in {"prelude", "module", "public", "private", "meta"}:
            continue
        if token != "import":
            break
        name = next(tokens, "")
        if name == "all":
            name = next(tokens, "")
        if name:
            imports.append(name)
    return imports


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
    """Keep indentation while ignoring comments, blank lines and trailing spaces."""
    lines = strip_comments(text.replace("\r\n", "\n").replace("\r", "\n")).split("\n")
    return "\n".join(line.rstrip() for line in lines if line.strip()) + "\n"


def sha(*parts: str) -> str:
    h = hashlib.sha256()
    for part in parts:
        data = part.encode()
        h.update(f"{len(data)}:".encode() + data)
    return h.hexdigest()


def text_fingerprint(core: Path = CORE) -> str:
    """Identify the pinned environment and the sources outside the Std manifest."""
    h = hashlib.sha256()
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        h.update(sha(name, (core / name).read_text()).encode())
    for name in ("SigabaNeo", "SigabaNeoDSL", "SigabaNeoLatex"):
        for path in [core / f"{name}.lean", *sorted((core / name).rglob("*.lean"))]:
            h.update(sha(str(path.relative_to(core)), path.read_text()).encode())
    for name in ("Resolve.lean", "sigaba_cli.py", "sigaba_project.py", "sigaba_runtime.py",
                 "sigaba_verify.py", "sigaba_statement.py", "sigaba_release.py", "sigaba_circuit.py",
                 "sigaba_ledger.py"):
        h.update(sha(name, (core / "python" / name).read_text()).encode())
    h.update(sha("bin/sigaba", (core / "bin/sigaba").read_text()).encode())
    return h.hexdigest()


def std_manifest(core: Path = CORE) -> dict[str, str]:
    """Hash normalized source and the hashes of directly imported Std modules."""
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


def environment(core: Path = CORE) -> dict:
    return dict(leanToolchain=(core / "lean-toolchain").read_text().strip(),
                fingerprint=text_fingerprint(core), std=std_manifest(core))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag")
    parser.add_argument("--image")
    args = parser.parse_args()
    result = environment()
    if args.tag:
        result["tag"] = args.tag
    if args.image:
        result["image"] = args.image
    print(json.dumps(result, sort_keys=True, indent=2))
