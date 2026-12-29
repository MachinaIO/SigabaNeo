"""Check source layout without running Lean or loading a project's Lake configuration."""

import argparse
import os
import re
import sys
from collections import deque
from pathlib import Path

from sigaba_release import CORE, imports_of, strip_comments

# Other library roots each library may import. DSL and rendering are independent.
LIBRARIES = {
    "SigabaNeo": (),
    "SigabaNeoDSL": ("SigabaNeo",),
    "SigabaNeoLatex": ("SigabaNeo",),
    "SigabaNeoStd": ("SigabaNeo", "SigabaNeoDSL", "SigabaNeoLatex"),
}
HEADER = re.compile(r"^\s*sigaba\s+(primitive|assumption|oracle|problem|submission)\s+([^\s:]+)", re.M)
EXTRA = re.compile(r"^[ \t]*(?:@\[[^\n]*?\]\s*)?(?:(?:private|noncomputable|protected|partial|unsafe)\s+)*"
                   r"(def|abbrev|instance|theorem|lemma|example|structure|class|inductive|opaque|axiom)\b", re.M)


def sources(project: Path) -> dict[str, Path]:
    files = {}
    for lib in LIBRARIES:
        files[lib] = CORE / f"{lib}.lean"
        for path in (CORE / lib).rglob("*.lean"):
            files[".".join(path.relative_to(CORE).with_suffix("").parts)] = path
    count = 0
    for directory, folders, names in os.walk(project):
        folders[:] = sorted(d for d in folders if not d.startswith("."))
        for name in sorted(names):
            if name.endswith(".lean") and name != "lakefile.lean":
                path = Path(directory) / name
                module = ".".join(path.relative_to(project).with_suffix("").parts)
                if module in files and module.split(".")[0] not in LIBRARIES:
                    raise ValueError(f"{path} and {files[module]} both define module {module}")
                if module.split(".")[0] in LIBRARIES:
                    raise ValueError(f"{path} would shadow Core. Use the project's own module root.")
                files[module] = path
                count += 1
    if not count:
        raise ValueError(f"No Lean modules found in {project}. Pass the Lean source root.")
    return files


def dependency_path(imports, start, forbidden):
    """Return a shortest import chain to a forbidden module, including indirect imports."""
    queue, seen = deque([(start,)]), {start}
    while queue:
        chain = queue.popleft()
        for dep in imports.get(chain[-1], []):
            if dep in seen:
                continue
            seen.add(dep)
            if forbidden(dep):
                return " -> ".join((*chain, dep))
            if dep in imports:
                queue.append((*chain, dep))
    return None


def extra_command(text):
    # An indented DSL row such as "def blackBox" is part of the primitive's game.
    indent = None
    for line in text.splitlines():
        if not line.strip():
            continue
        depth = len(line) - len(line.lstrip())
        if indent is not None and depth > indent:
            continue
        indent = depth if HEADER.match(line) else None
        if command := EXTRA.match(line):
            return command[1]
    return None


def check(files: dict[str, Path]) -> list[str]:
    errors, imports, kinds = [], {}, {}
    for mod, path in sorted(files.items()):
        source = path.read_text()
        imports[mod] = imports_of(source)
        if mod.startswith("SigabaNeoDSL.Tests."):  # Includes deliberately invalid DSL examples.
            continue
        parts = mod.split(".")
        std = parts[0] == "SigabaNeoStd"
        area = parts[1] if std and len(parts) > 1 else ""
        if std and ("Trusted" in parts or area in {"Examples", "Foundations", "Foundation"}
                    or parts[1:3] in (["Machines", "Graph"], ["Machines", "Circuit"])):
            errors.append(f"{path}: use SigabaNeo/Trusted, Std/Primitives, Std/Graph, Std/Circuit or the scheme's directory")
        text = strip_comments(source) if "sigaba" in source or area == "Primitives" else ""
        headers = HEADER.findall(text)
        if len(headers) > 1:
            errors.append(f"{path}: use one sigaba declaration per file")
        if headers:
            kind, name = headers[0]
            kinds[mod] = kind
            if name != path.stem or "." in name:
                errors.append(f"{path}: expected sigaba {kind} {path.stem} with exact case and no namespace")
            if name.casefold() == kind:
                errors.append(f"{path}: choose a specific name for this {kind} and its file")
            if len(parts) > 1 and parts[-2] == name:
                errors.append(f"{path}: put the declaration in {path.parent.with_suffix('.lean')} and helpers below it")
            if std and kind in {"primitive", "oracle"}:
                section = "Primitives" if kind == "primitive" else "Oracles"
                if parts[1:] != [section, name]:
                    errors.append(f"{path}: move this {kind} to SigabaNeoStd/{section}/{name}.lean")
            if area in {"Graph", "Circuit", "Machines", "Encode"}:
                errors.append(f"{path}: keep declarations with the scheme or specification, outside {area}")
        if area == "Primitives" and len(parts) > 2 and kinds.get(mod) != "primitive":
            errors.append(f"{path}: Primitives contains only sigaba primitive declarations")
        if area == "Oracles" and len(parts) == 3 and kinds.get(mod) != "oracle":
            errors.append(f"{path}: put oracle helpers under Oracles/<Name>/")
        if area == "Primitives" or kinds.get(mod) == "primitive":
            if extra := extra_command(text):
                errors.append(f"{path}: move {extra} out of the primitive into a separate module")

    for area in ("Primitives", "Oracles"):
        root = f"SigabaNeoStd.{area}"
        if root in files:
            expected = {m for m in files if m.rpartition(".")[0] == root}
            if set(imports[root]) != expected:
                errors.append(f"{files[root]}: import exactly the public {area} modules {sorted(expected)}")

    submissions = {m for m, k in kinds.items() if k == "submission"}
    owners = {m: next((s for s in submissions if m == s or m.startswith(s + ".")), None)
              for m in files}
    for mod, direct in imports.items():
        top = mod.split(".")[0]
        for dep in direct:
            target = dep.split(".")[0]
            if target in LIBRARIES and dep not in files:
                errors.append(f"{files[mod]}: missing library module {dep}")
            if (top in LIBRARIES and target != top and (target in LIBRARIES or dep in files)
                    and target not in LIBRARIES[top]):
                errors.append(f"{files[mod]}: {top} must not import {dep}")
        if mod.startswith("SigabaNeoStd.Tests."):
            continue
        kind, owner = kinds.get(mod), owners[mod]
        area = mod.split(".")[1] if mod.startswith("SigabaNeoStd.") else ""
        shared = area in {"Graph", "Circuit", "Machines", "Encode"}
        # Only the Std, Codes and Lattices entry points re-export whole schemes. Check every other
        # Std module, including utilities that no current submission imports.
        if not kind and not owner and (not area or mod in {"SigabaNeoStd.Codes", "SigabaNeoStd.Lattices"}):
            continue

        def forbidden(dep):
            dest = dep.split(".")[1] if dep.startswith("SigabaNeoStd.") else ""
            if owners.get(dep) and owners[dep] != owner:
                return True
            if shared and dep.startswith("SigabaNeoStd.Lattices.PKE."):
                return True
            if area == "Machines" and dest in {"Graph", "Circuit"}:
                return True
            if kind == "primitive" and (kinds.get(dep) in {"problem", "oracle", "assumption"}
                                        or dest == "Lattices"):
                return True
            if kind in {"primitive", "assumption", "oracle", "problem"}:
                return dest in {"Machines", "Graph", "Circuit"} or bool(
                    {"Impl", "Implementation"} & set(dep.split(".")))
            return False

        if chain := dependency_path(imports, mod, forbidden):
            errors.append(f"{files[mod]}: move shared definitions outside the implementation. {chain}")
    return errors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=CORE / "AdvancedCryptography",
                        help="Lean source root to check alongside Core (default: AdvancedCryptography)")
    args = parser.parse_args()
    try:
        project = args.project.resolve()
        files = sources(CORE / "AdvancedCryptography" if project == CORE else project)
        errors = check(files)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        sys.exit(1)
    print(f"Layout OK ({len(files)} Lean modules)")
