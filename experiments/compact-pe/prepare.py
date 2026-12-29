#!/usr/bin/env python3
"""Materialize an ordinary Lake project from the unchanged PE and a source overlay."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ROOT / "AdvancedCryptography"
BUILDS = ROOT / ".lake" / "pe-runs"
CONFIG = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")


def sources(directory: Path) -> dict[str, bytes]:
    """Include the same package inputs as Sigaba, even unimported local modules."""
    files = {name: (directory / name).read_bytes() for name in CONFIG}
    for parent, dirs, names in os.walk(directory):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake", "__pycache__"}]
        modules = [n for n in names if n.endswith(".lean")]
        for name in dirs + modules:
            path = Path(parent) / name
            if path.is_symlink():
                raise ValueError(f"unexpected symlink in project sources: {path}")
        for name in modules:
            path = Path(parent) / name
            files[path.relative_to(directory).as_posix()] = path.read_bytes()
    return files


def digest(files: dict[str, bytes]) -> str:
    """Hash the sorted paths and contents, including the Lake configuration."""
    value = hashlib.sha256()
    for path, data in sorted(files.items()):
        value.update(path.encode("utf-8") + b"\0" + hashlib.sha256(data).digest())
    return value.hexdigest()


def overlay(directory: Path) -> dict[str, bytes]:
    result = {}
    for path in directory.rglob("*.lean"):
        rel = path.relative_to(directory).as_posix()
        if path.is_symlink() or not (rel.startswith("PE/ExpLUT/") or rel == "PE/ExpLUT.lean"):
            raise ValueError(f"unexpected overlay file {path}")
        result[rel] = path.read_bytes()
    if not result:
        raise ValueError(f"empty overlay {directory}")
    return result


def materialize(variant: str) -> dict[str, bytes]:
    manifest = json.loads((HERE / "manifest.json").read_bytes())
    files = sources(BASE)
    if digest(files) != manifest["base"]:
        raise ValueError("AdvancedCryptography differs from the recorded source tree")
    for name in ("lakefile.toml", "lake-manifest.json"):
        config = files[name]
        if config.count(b'".."') != 1 or config.count(b'"../.lake/packages"') != 1:
            raise ValueError(f"unexpected package paths in {name}")
        files[name] = config.replace(b'".."', b'"../../.."').replace(
            b'"../.lake/packages"', b'"../../../.lake/packages"')
    for layer in manifest["variants"][variant]["layers"]:
        if not re.fullmatch(r"[a-z][a-z0-9-]*", layer):
            raise ValueError(f"invalid layer {layer!r}")
        files.update(overlay(HERE / layer))
    for rel in manifest["variants"][variant].get("omit", []):
        if not rel.startswith("PE/ExpLUT/") or not rel.endswith(".lean"):
            raise ValueError(f"unexpected variant exclusion {rel}")
        del files[rel]
    if digest(files) != manifest["variants"][variant]["sources"]:
        raise ValueError(f"the {variant} sources do not match the recorded digest")
    return files


def main() -> None:
    variants = json.loads((HERE / "manifest.json").read_bytes())["variants"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", nargs="?", choices=sorted(variants), default="timeline")
    parser.add_argument("--name", help="new directory name below .lake/pe-runs")
    parser.add_argument("--check", action="store_true", help="check inputs without writing files")
    args = parser.parse_args()
    name = args.name or args.variant
    if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_-]*", name):
        parser.error("use a single directory name containing letters, digits, '-' or '_'")
    try:
        files = materialize(args.variant)
        if args.check:
            print(f"{args.variant} {digest(files)}")
            return
        dest = BUILDS / name
        if dest.is_symlink():
            parser.error(f"refusing to use a symlink at {dest}")
        if dest.exists():
            if sources(dest) != files:
                parser.error(f"{dest} differs from the expected project, choose a fresh --name")
        else:
            BUILDS.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=BUILDS) as temp:
                project = Path(temp) / "project"
                for rel, data in files.items():
                    target = project / rel
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(data)
                project.rename(dest)
        print(dest.relative_to(ROOT))
    except (OSError, ValueError, KeyError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
