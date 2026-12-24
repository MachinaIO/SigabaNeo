"""Hardware opcode verification (Bubblewrap) and runtime CLI wrappers (plan/bench/run)."""

from __future__ import annotations

import argparse
import json
import math
import os
import secrets
import shutil
import stat
import subprocess
import tempfile
from pathlib import Path

from sigaba_project import (
    MAX_SOURCE,
    MAX_TOTAL,
    Project,
    _check_core,
    _closure,
    _local_path,
    _options,
    _package_sources,
    _path,
    _pin,
    compile_module,
    lean_name,
    module_file,
    module_name,
    select_project,
    source_text,
)
from sigaba_runtime import (
    AXIOMS,
    CORE,
    LIB,
    Failure,
    Runtime,
    _git,
    digest,
    fingerprint,
    package_name,
    read_object,
)
import sigaba_verify

AUDIT_FORMAT = "sigaba-opcode-audit-v1"
HW_ROOT = CORE / "hardware-verify"
HW_LIB = HW_ROOT / LIB
RUNTIME_ROOT = CORE / "runtime"
VALID_SCOPES = {
    "opcodes_symbolic",
    "opcodes_profile",
    "submission_bound",
    "approved_submission_bound",
}


class _Parser(argparse.ArgumentParser):
    def error(self, message):
        raise Failure("usage", message)


def _parse_grants(specs: list[str], flag_name: str = "--dependency") -> dict[str, Path]:
    grants: dict[str, Path] = {}
    for spec in specs:
        name, _, directory = spec.partition("=")
        if not name or not directory or name in grants:
            raise Failure("usage", f"expected one {flag_name} NAME=DIR per external package")
        grants[name] = Path(directory).resolve()
    return grants


def _hardware_verify_digest() -> str:
    inputs: list[Path] = []
    for rel in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "SigabaNeoHardware.lean"):
        p = HW_ROOT / rel
        if p.is_file():
            inputs.append(p)
    pkg_dir = HW_ROOT / "SigabaNeoHardware"
    if pkg_dir.is_dir():
        inputs.extend(sorted(pkg_dir.rglob("*.lean")))
    lachesis_dir = HW_ROOT / "lachesis"
    if lachesis_dir.is_dir():
        inputs.extend(sorted(lachesis_dir.rglob("*.lean")))
    return fingerprint({str(p.relative_to(HW_ROOT)): digest(p.read_bytes()) for p in inputs})


class _HardwareRuntime:
    """Extends Core `Runtime` with read-only mounts for provisioned `SigabaNeoHardware`."""

    def __init__(self, core_runtime: Runtime):
        self.core = core_runtime
        if not (HW_ROOT / "lakefile.toml").is_file():
            raise Failure("environment", "missing hardware-verify package in SigabaNeo checkout")
        for mod in ("SigabaNeoHardware/Equiv", "SigabaNeoHardware/X86",
                    "SigabaNeoHardware/PTX", "SigabaNeoHardware/Audit"):
            if not (HW_LIB / (mod + ".olean")).is_file():
                raise Failure(
                    "environment",
                    f"missing {mod}.olean, run `lake build` in hardware-verify",
                )
        self.hw_digest = _hardware_verify_digest()
        self.locations: dict[str, Path] = dict(core_runtime.locations)
        self.libraries: dict[str, Path] = dict(core_runtime.libraries)
        self.pins: dict[str, dict] = dict(core_runtime.pins)
        self.locations["SigabaNeoHardware"] = HW_ROOT
        self.libraries["SigabaNeoHardware"] = HW_LIB
        # Hardware and Core share a packagesDir. Resolve it from the installed
        # lock, never the untrusted project's manifest or a candidate checkout.
        manifest = read_object(HW_ROOT / "lake-manifest.json", "environment")
        packages = _path(HW_ROOT, manifest["packagesDir"])
        required = {
            "x86": ("X86", "Elf", "Prelude/Execution"),
            "x86proofs": ("X86Proofs/Step/Decode", "X86Proofs/Program/Execution",
                          "X86Proofs/Instructions/Call/Step"),
        }
        for entry in manifest["packages"]:
            name = package_name(entry)
            if name in core_runtime.locations:
                if name in core_runtime.pins and _pin(entry) != _pin(core_runtime.pins[name]):
                    raise Failure("dependencies", f"hardware lock differs from Core for {name}")
                continue
            if (name not in required or name in self.locations or entry.get("type") != "git"
                    or not entry.get("rev") or entry.get("inputRev") != entry["rev"]):
                raise Failure("dependencies", f"unexpected or unpinned hardware dependency {name}")
            loc = (packages / name).resolve()
            if not (loc / entry["configFile"]).is_file() or not (loc / ".git").exists():
                raise Failure("dependencies", f"unavailable hardware dependency {name}")
            if _git(loc, "rev-parse", "HEAD") != entry["rev"]:
                raise Failure("dependencies", f"revision mismatch for {name}, expected {entry['rev']}")
            if _git(loc, "status", "--porcelain", "--untracked-files=all", "--",
                    "*.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                raise Failure("dependencies", f"modified sources in pinned dependency {name}")
            for mod in required[name]:
                if not (loc / LIB / (mod + ".olean")).is_file():
                    raise Failure("environment", f"missing {mod}.olean, build hardware-verify")
            self.locations[name] = loc
            self.libraries[name] = loc / LIB
            self.pins[name] = entry
        if required.keys() - self.locations.keys():
            raise Failure("dependencies", "incomplete hardware lock")
        self.search = [core_runtime.install / "lib/lean", *self.libraries.values()]
        self.extra_mounts = {
            f"/libroot/{name}": path
            for name, path in self.libraries.items()
            if name not in core_runtime.libraries
        }
        self.lean_path = ":".join(
            ["/lean/lib/lean", *(f"/libroot/{k}" for k in self.libraries)]
        )

    def run(
        self,
        phase: str,
        command: list[str],
        *,
        readonly: dict | None = None,
        writable: dict | None = None,
        cwd: str = "/tmp",
        search: str | None = None,
    ) -> None:
        ro = {**self.extra_mounts, **(readonly or {})}
        self.core.run(
            phase,
            command,
            readonly=ro,
            writable=writable,
            cwd=cwd,
            search=search or self.lean_path,
        )


def _check_hardware_pkg(root: Path, entry: dict) -> None:
    if entry.get("configFile") != "lakefile.toml" or entry.get("copy"):
        raise Failure("dependencies", "unsupported SigabaNeoHardware configuration")
    if entry.get("type") == "path":
        if _path(root, entry.get("dir")) != HW_ROOT:
            raise Failure(
                "dependencies",
                f"SigabaNeoHardware path mismatch, expected {HW_ROOT}",
            )
    else:
        raise Failure(
            "dependencies",
            "expected a local path dependency for SigabaNeoHardware",
        )


class _HardwareProject:
    """Stages and resolves an audit Lake project that depends on `SigabaNeo` and `SigabaNeoHardware`."""

    def __init__(
        self,
        hw_runtime: _HardwareRuntime,
        scratch: Path,
        root: Path,
        target: str,
        grants: dict[str, Path],
    ):
        lock = read_object(root / "lake-manifest.json", "dependencies")
        packages = lock.get("packages")
        if not isinstance(packages, list) or not all(isinstance(e, dict) for e in packages):
            raise Failure("dependencies", "invalid Lake package list")
        entries = {package_name(e): e for e in packages}
        name = package_name(lock)
        if len(entries) != len(packages) or name in entries:
            raise Failure("dependencies", "duplicate package name in Lake manifest")
        if "SigabaNeo" not in entries:
            raise Failure("dependencies", "missing SigabaNeo dependency")
        _check_core(hw_runtime.core, root, entries["SigabaNeo"])
        if "SigabaNeoHardware" not in entries:
            raise Failure("dependencies", "missing SigabaNeoHardware dependency")
        _check_hardware_pkg(root, entries["SigabaNeoHardware"])
        for key, pin in hw_runtime.core.pins.items():
            if key not in entries or _pin(entries[key]) != _pin(pin):
                raise Failure("dependencies", f"missing or mismatched pinned dependency {key}")
        for key, pin in hw_runtime.pins.items():
            if key not in hw_runtime.core.pins and (
                key not in entries or _pin(entries[key]) != _pin(pin)
                or entries[key].get("inputRev") != pin["rev"]
            ):
                raise Failure("dependencies", f"missing or mismatched hardware dependency pin {key}")
        # Reject extraneous unused grants identically to sigaba_project.py
        if grants.keys() - (entries.keys() - hw_runtime.locations.keys()):
            raise Failure("dependencies", "unexpected external dependency grant")
        roots: dict[str, Path] = {name: root}
        for key, entry in entries.items():
            if key not in hw_runtime.locations:
                roots[key] = _local_path(root, key, entry, grants)
        if len(set(roots.values())) != len(roots):
            raise Failure("dependencies", "ambiguous local package directories")
        if any(scratch.is_relative_to(p) for p in roots.values()):
            raise Failure("project", "choose a TMPDIR outside the selected input directories")

        sources = scratch / "hw-sources"
        sources.mkdir()
        budget = [MAX_TOTAL, 5000]
        files = {}
        for key, directory in roots.items():
            exclude = set(roots.values()) | set(hw_runtime.locations.values())
            files[key] = _package_sources(directory, sources / key, exclude, budget)
            (sources / key / ".lake").mkdir()
            pin = sources / key / "lean-toolchain"
            if (key == name or pin.is_file()) and source_text(pin).strip() != hw_runtime.core.pin:
                raise Failure(
                    "environment",
                    f"toolchain mismatch for {key}, expected {hw_runtime.core.pin}",
                )
        if read_object(sources / name / "lake-manifest.json", "dependencies") != lock:
            raise Failure("dependencies", "manifest changed while staging")
        self.name = name
        self.source_digest = fingerprint(files)
        self.dependency_digest = fingerprint(
            dict(
                core=hw_runtime.core.core_digest,
                hardware=hw_runtime.hw_digest,
                local={k: v for k, v in files.items() if k != name},
            )
        )

        pinned = scratch / "hw-pinned"
        locations = []
        for key, entry in entries.items():
            location = "/sources/" + key
            if key in hw_runtime.locations:
                config = entry["configFile"]
                (pinned / key / ".lake").mkdir(parents=True)
                (pinned / key / config).write_bytes(
                    (hw_runtime.locations[key] / config).read_bytes()
                )
                location = "/pinned/" + key
            locations.append(
                dict(
                    name=entry["name"],
                    type="path",
                    dir=location,
                    inherited=entry["inherited"],
                    configFile=entry["configFile"],
                )
            )
        overrides = scratch / "hw-locations.json"
        overrides.write_text(json.dumps(dict(lock, packages=locations)))
        output = scratch / "hw-resolution"
        output.mkdir()
        lake_dir = scratch / "hw-lake"
        lake_dir.mkdir()
        cwd = "/sources/" + name
        hw_runtime.core.run(
            "resolution",
            [
                "/lean/bin/lean",
                "--load-dynlib=/lean/lib/lean/libLake_shared.so",
                "--run",
                "/Resolve.lean",
                target,
            ],
            readonly={
                "/sources": sources,
                "/pinned": pinned,
                "/locations.json": overrides,
                "/Resolve.lean": CORE / "python/Resolve.lean",
            },
            writable={"/out": output, cwd + "/.lake": lake_dir},
            cwd=cwd,
            search="/lean/lib/lean",
        )
        plan = read_object(output / "plan.json", "resolution", MAX_SOURCE)
        _check_hw_packages(plan, name, roots, entries, hw_runtime.locations)
        self.modules = _closure(hw_runtime, sources, target, name, plan, files)


def _check_hw_packages(
    plan: dict, root: str, roots: dict[str, Path], entries: dict[str, dict], provisioned: dict[str, Path]
) -> None:
    seen = set()
    graph: dict[str, list[str]] = {}
    for pkg in plan["packages"]:
        name = pkg["name"]
        if name not in roots or name in seen or pkg["declared"] != name:
            raise Failure("dependencies", f"unexpected or duplicate Lake package {name}")
        seen.add(name)
        dependencies = [dep["name"] for dep in pkg["dependencies"]]
        graph[name] = dependencies
        if len(set(dependencies)) != len(dependencies):
            raise Failure("dependencies", f"duplicate dependency in {name}")
        for dep in pkg["dependencies"]:
            key = dep["name"]
            lock = entries.get(key)
            if not lock:
                raise Failure("dependencies", f"{name} requires missing dependency {key}")
            if lock["type"] == "path":
                location = provisioned[key] if key in provisioned else roots[key]
                if not dep.get("path") or _path(roots[name], dep["path"]) != location:
                    raise Failure("dependencies", f"configured path for {key} differs from lock")
            elif dep.get("url") != lock.get("url") or dep.get("revision") != lock.get("inputRev"):
                raise Failure("dependencies", f"configured Git pin for {key} differs from lock")
    if seen != set(roots):
        raise Failure("dependencies", "Lake dependency closure differs from manifest")
    reachable, stack = set(), [root]
    while stack:
        cur = stack.pop()
        if cur in reachable:
            continue
        reachable.add(cur)
        stack.extend(
            dep for dep in graph.get(cur, ()) if dep in graph or dep in provisioned
        )
    if set(roots) - reachable:
        raise Failure("dependencies", "unreachable local dependency")
    if "SigabaNeoHardware" not in reachable:
        raise Failure("dependencies", "the selected audit project must require SigabaNeoHardware")


def _compile_hw_module(
    hw_runtime: _HardwareRuntime, scratch: Path, library: Path, item: dict
) -> None:
    name = item["module"]
    rel = module_file(name)
    source = scratch / f"hw-input-{name}.lean"
    source.write_bytes(item["text"].encode())
    out = scratch / f"hw-output-{name}"
    out.mkdir()
    dest = library / rel.with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists():
        raise Failure("build", f"duplicate output {name}")
    hw_runtime.run(
        "build",
        [
            "/lean/bin/lean",
            *_options(item["options"]),
            "-R",
            "/src",
            "-o",
            f"/out/{dest.name}",
            f"/src/{rel}",
        ],
        readonly={"/modules": library, f"/src/{rel}": source},
        writable={"/out": out},
        search=hw_runtime.lean_path + ":/modules",
    )
    for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
        artifact = out / (rel.stem + suffix)
        if suffix != ".olean" and not os.path.lexists(artifact):
            continue
        try:
            fd = os.open(artifact, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
            try:
                st = os.fstat(fd)
                if not stat.S_ISREG(st.st_mode) or st.st_size > 512 << 20:
                    raise Failure("build", f"unsafe or oversized output for {name}")
                with os.fdopen(fd, "rb", closefd=False) as src:
                    with (dest.parent / artifact.name).open("xb") as dst:
                        shutil.copyfileobj(src, dst)
            finally:
                os.close(fd)
        except OSError as exc:
            raise Failure("build", f"missing or unsafe build artifact for {name}: {exc}") from exc


def _load_manifest(path: Path) -> dict[tuple[str, str], dict]:
    doc = read_object(path, "manifest")
    entries: dict[tuple[str, str], dict] = {}
    root = doc.get("opcodes", doc)
    if isinstance(root, list):
        for item in root:
            if not isinstance(item, dict):
                raise Failure("manifest", "expected object entry in kernel manifest list")
            op_id = item.get("opId") or item.get("op_id")
            backend = item.get("backend")
            if not isinstance(op_id, str) or not isinstance(backend, str):
                raise Failure("manifest", "manifest entry missing opId or backend")
            if (op_id, backend) in entries:
                raise Failure("manifest", "duplicate opcode entry", rejected=True)
            entries[(op_id, backend)] = item
    elif isinstance(root, dict):
        for op_id, backends in root.items():
            if not isinstance(backends, dict):
                continue
            for backend, item in backends.items():
                if not isinstance(item, dict):
                    raise Failure("manifest", f"invalid manifest entry for ({op_id}, {backend})")
                entries[(op_id, backend)] = item
    else:
        raise Failure("manifest", "unsupported kernel manifest structure")
    return entries


def _verify_manifest(manifest_path: Path, opcodes: list[dict]) -> None:
    manifest = _load_manifest(manifest_path)
    base_dir = manifest_path.resolve().parent
    for op in opcodes:
        op_id = op["opId"]
        backend = op["backend"]
        symbol = op["symbol"]
        expected_sha = op["payloadSha256"]
        entry = manifest.get((op_id, backend))
        if entry is None:
            raise Failure(
                "manifest",
                f"kernel manifest missing entry for ({op_id}, {backend})",
                rejected=True,
            )
        m_sym = entry.get("symbol")
        m_sha = entry.get("sha256")
        if m_sym != symbol:
            raise Failure(
                "manifest",
                f"symbol mismatch for ({op_id}, {backend}): manifest={m_sym!r} audited={symbol!r}",
                rejected=True,
            )
        if m_sha != expected_sha:
            raise Failure(
                "manifest",
                f"SHA-256 mismatch for ({op_id}, {backend}): manifest={m_sha!r} audited={expected_sha!r}",
                rejected=True,
            )
        rel_path = entry.get("path")
        if not isinstance(rel_path, str) or not rel_path:
            raise Failure("manifest", f"invalid path for ({op_id}, {backend})", rejected=True)
        artifact_path = Path(rel_path)
        if not artifact_path.is_absolute():
            artifact_path = (base_dir / artifact_path).resolve()
        if not artifact_path.is_file():
            raise Failure(
                "manifest",
                f"missing kernel artifact file for ({op_id}, {backend}): {artifact_path}",
                rejected=True,
            )
        actual_sha = digest(artifact_path.read_bytes())
        if actual_sha != expected_sha:
            raise Failure(
                "manifest",
                f"on-disk artifact SHA-256 mismatch for ({op_id}, {backend}): "
                f"disk={actual_sha} audited={expected_sha}",
                rejected=True,
            )


def _validate_audit_response(response: dict, request: dict) -> dict:
    def require(ok: bool, detail: str) -> None:
        if not ok:
            raise Failure("evidence", "invalid opcode audit evidence: " + detail)

    for key in ("requestId", "scope", "module", "cert"):
        require(response.get(key) == request[key], key)
    if response.get("verdict") == "rejected":
        require(
            response.get("phase") in {"ownership", "binding", "replay", "axioms", "approval"}
            and isinstance(response.get("diagnostic"), str)
            and bool(response["diagnostic"]),
            "rejection",
        )
        raise Failure(response["phase"], response["diagnostic"][:4096], rejected=True)
    require(response.get("verdict") == "verified", "verdict")
    axioms = response.get("axioms")
    require(
        isinstance(axioms, list)
        and all(isinstance(a, str) and a in AXIOMS for a in axioms)
        and len(set(axioms)) == len(axioms),
        "axioms",
    )
    replay = response.get("replayed")
    count = response.get("replayedModules")
    require(
        type(count) is int
        and isinstance(replay, list)
        and all(isinstance(m, str) for m in replay)
        and len(set(replay)) == count == len(replay)
        and request["module"] in replay
        and set(request["localModules"]).issubset(replay),
        "replay coverage",
    )
    opcodes = response.get("opcodes")
    require(isinstance(opcodes, list) and len(opcodes) > 0, "opcodes")
    for op in opcodes:
        require(
            isinstance(op, dict)
            and isinstance(op.get("opId"), str)
            and bool(op["opId"])
            and op.get("backend") in {"x86_64", "ptx"}
            and isinstance(op.get("symbol"), str)
            and isinstance(op.get("payloadSha256"), str)
            and len(op["payloadSha256"]) == 64
            and op.get("abiVersion") == 1
            and isinstance(op.get("authorizedProfiles"), list),
            "opcode entry",
        )
    out = {
        key: response[key]
        for key in ("verdict", "axioms", "replayedModules", "replayed", "opcodes")
    }
    if "submission" in response:
        out["submission"] = response["submission"]
    return out


def _check_shared_modules(submission: list[dict], audit: list[dict]) -> None:
    by_name = {item["module"]: item for item in submission}
    for item in audit:
        name = item["module"]
        if name in by_name and by_name[name] != item:
            raise Failure("ownership", f"shared module mismatch between submission and audit closures: {name}",
                          rejected=True)


def verify_opcodes(
    *,
    project: Path | None,
    module: str,
    cert: str,
    manifest: Path,
    scope: str = "opcodes_profile",
    opcode_spec_const: str | None = None,
    hw_spec_const: str | None = None,
    submission_project: Path | None = None,
    submission_module: str | None = None,
    submission_theorem: str | None = None,
    compiler_const: str | None = None,
    protocol_const: str | None = None,
    submission_grants: dict[str, Path] | None = None,
    against: Path | None = None,
    emit_audit_record: Path | None = None,
    grants: dict[str, Path] | None = None,
    timeout: float = 900,
) -> tuple[int, dict]:
    info: dict = dict(scope=scope, module=module, cert=cert)
    try:
        if scope not in VALID_SCOPES:
            raise Failure("usage", f"unsupported --scope {scope!r}")
        module_name(module)
        lean_name(cert)
        if not math.isfinite(timeout) or timeout <= 0:
            raise Failure("usage", "expected a positive finite timeout")
        if opcode_spec_const:
            lean_name(opcode_spec_const)
        if hw_spec_const:
            lean_name(hw_spec_const)
        if submission_module:
            module_name(submission_module)
        if submission_theorem:
            lean_name(submission_theorem)
        if compiler_const:
            lean_name(compiler_const)
        if protocol_const:
            lean_name(protocol_const)

        is_bound = scope in {"submission_bound", "approved_submission_bound"}
        if is_bound:
            missing = [
                flag
                for flag, val in (
                    ("--submission-project", submission_project),
                    ("--submission-module", submission_module),
                    ("--submission-theorem", submission_theorem),
                    ("--opcode-spec-const", opcode_spec_const),
                    ("--hw-spec-const", hw_spec_const),
                    ("--compiler-const", compiler_const),
                    ("--protocol-const", protocol_const),
                )
                if not val
            ]
            if missing:
                raise Failure("usage", f"scope {scope} requires {', '.join(missing)}")
        if against is not None and scope != "approved_submission_bound":
            raise Failure("usage", "--against requires approved_submission_bound")
        if not is_bound and (submission_project or submission_grants):
            raise Failure("usage", "submission inputs require a bound scope")
        if scope == "approved_submission_bound" and against is None:
            raise Failure("usage", "scope approved_submission_bound requires --against PROBLEM.json")

        audit_root = select_project(project)
        sub_root = select_project(submission_project) if submission_project is not None else None

        snapshot = None
        if against is not None:
            snapshot = sigaba_verify._snapshot(against)
            info["approvalDigest"] = snapshot["approvalDigest"]
            against_resolved = against.resolve()
            for root in (audit_root, sub_root):
                if root is not None and against_resolved.is_relative_to(root):
                    raise Failure("approval", "use an independent reference outside the project")

        core_runtime = Runtime(timeout)
        hw_runtime = _HardwareRuntime(core_runtime)
        info.update(core_runtime.identity)
        info["hardwareVerifyDigest"] = hw_runtime.hw_digest

        with tempfile.TemporaryDirectory(prefix="sigaba-verify-opcodes-") as tmp:
            scratch = Path(tmp)
            library = scratch / "modules"
            library.mkdir()

            sub_modules: list[dict] = []
            approved: list[dict] = []
            sub_source_digest: str | None = None
            audit_grants = dict(grants or {})

            if is_bound:
                assert sub_root is not None and submission_module is not None
                sub_scratch = scratch / "sub"
                sub_scratch.mkdir()
                sub_proj = Project(
                    core_runtime,
                    sub_scratch,
                    sub_root,
                    submission_module,
                    submission_grants or {},
                )
                sub_modules = sub_proj.modules
                sub_source_digest = sub_proj.source_digest
                if snapshot is not None:
                    approved = sigaba_verify._approved_modules(core_runtime, sub_proj, snapshot)
                sub_lock = read_object(sub_root / "lake-manifest.json", "dependencies")
                sub_pkg_name = package_name(sub_lock)
                if sub_pkg_name in audit_grants and audit_grants[sub_pkg_name] != sub_root:
                    raise Failure(
                        "ownership",
                        f"conflicting grant for submission package {sub_pkg_name}",
                        rejected=True,
                    )
                audit_grants[sub_pkg_name] = sub_root

            audit_proj = _HardwareProject(hw_runtime, scratch, audit_root, module, audit_grants)
            info["sourceDigest"] = audit_proj.source_digest
            info["dependencyDigest"] = audit_proj.dependency_digest

            # Enforce shared-closure identity between submission and audit resolvers
            _check_shared_modules(sub_modules, audit_proj.modules)

            # Staged compilation:
            # 1. Approved problem modules from snapshot bytes
            frozen_names = {m["module"] for m in approved}
            for item in approved:
                compile_module(core_runtime, scratch, library, item, approved=True)

            # 2. Remaining submission closure modules (Core-only Lean path, frozen read-only after)
            compiled_names = set(frozen_names)
            for item in sub_modules:
                if item["module"] not in compiled_names:
                    compile_module(core_runtime, scratch, library, item, approved=False)
                    compiled_names.add(item["module"])

            # 3. Remaining audit-exclusive modules against frozen submission .oleans + SigabaNeoHardware
            all_local_modules: list[str] = [m["module"] for m in sub_modules]
            for item in audit_proj.modules:
                if item["module"] not in compiled_names:
                    _compile_hw_module(hw_runtime, scratch, library, item)
                    compiled_names.add(item["module"])
                if item["module"] not in all_local_modules:
                    all_local_modules.append(item["module"])

            request = dict(
                scope=scope,
                module=module,
                cert=cert,
                localModules=all_local_modules,
                approvedModules=[m["module"] for m in approved],
                opcodeSpecConst=opcode_spec_const or "",
                hwSpecConst=hw_spec_const or "",
                submissionModule=submission_module or "",
                submissionTheorem=submission_theorem or "",
                compilerConst=compiler_const or "",
                protocolConst=protocol_const or "",
                problem=snapshot["problem"] if snapshot else "",
                problemModule=snapshot["module"] if snapshot else "",
            )
            request["requestId"] = fingerprint([request, secrets.token_hex(32)])
            control = scratch / "request.json"
            control.write_text(json.dumps(request))
            driver = scratch / "AuditDriver.lean"
            driver.write_text("import SigabaNeoHardware.Audit\n#sigaba_verify_opcodes\n")
            result_dir = scratch / "audit-out"
            result_dir.mkdir()
            hw_runtime.run(
                "checker",
                ["/lean/bin/lean", "/AuditDriver.lean"],
                readonly={
                    "/modules": library,
                    "/request.json": control,
                    "/AuditDriver.lean": driver,
                },
                writable={"/out": result_dir},
                search=hw_runtime.lean_path + ":/modules",
            )
            evidence = _validate_audit_response(
                read_object(result_dir / "result.json", "evidence"), request
            )

            # Verify extracted payload digests & symbols against --manifest
            _verify_manifest(manifest, evidence["opcodes"])

            submission_record = None
            if "submission" in evidence:
                submission_record = dict(
                    module=evidence["submission"]["module"],
                    theorem=evidence["submission"]["theorem"],
                    problem=evidence["submission"]["problem"],
                    problemModule=evidence["submission"]["problemModule"],
                    approvalDigest=snapshot["approvalDigest"] if snapshot else None,
                    sourceDigest=sub_source_digest,
                )

            audit_body = dict(
                format=AUDIT_FORMAT,
                scope=scope,
                leanToolchain=core_runtime.pin,
                coreDigest=core_runtime.core_digest,
                hardwareVerifyDigest=hw_runtime.hw_digest,
                verifierDigest=core_runtime.identity["verifierDigest"],
                submission=submission_record,
                opcodes=evidence["opcodes"],
            )
            audit_digest = fingerprint(audit_body)
            audit_record = dict(audit_body, auditDigest=audit_digest)

            if emit_audit_record is not None:
                out_path = emit_audit_record.resolve()
                for root in (audit_root, sub_root):
                    if root is not None and out_path.is_relative_to(root):
                        raise Failure(
                            "output",
                            "refusing to write audit-record inside a candidate project root",
                        )
                out_path.parent.mkdir(parents=True, exist_ok=True)
                out_path.write_text(
                    json.dumps(audit_record, ensure_ascii=False, indent=2) + "\n",
                    encoding="utf-8",
                )
                info["auditRecord"] = str(out_path)

            info["auditDigest"] = audit_digest
            return 0, {**info, **evidence, "submission": submission_record}
    except Failure as e:
        status, phase, diagnostic = e.status, e.phase, str(e)
    except (OSError, KeyError, ValueError, TypeError, AttributeError, RecursionError) as e:
        status, phase, diagnostic = 2, "setup", f"{type(e).__name__}: {e}"
    return status, dict(
        info,
        verdict="rejected" if status == 1 else "error",
        phase=phase,
        diagnostic=diagnostic,
    )


def _find_runtime_binary() -> Path:
    env_bin = os.environ.get("SIGABA_RUNTIME_BIN")
    if env_bin:
        p = Path(env_bin).resolve()
        if p.is_file():
            return p
    for profile in ("release", "debug"):
        candidate = RUNTIME_ROOT / "target" / profile / "sigaba-runtime"
        if candidate.is_file():
            return candidate
    found = shutil.which("sigaba-runtime")
    if found:
        return Path(found).resolve()
    raise Failure(
        "environment",
        "sigaba-runtime binary not found; build it with `cargo build --manifest-path runtime/Cargo.toml`",
    )


def _invoke_runtime(subcmd: str, args: list[str]) -> tuple[int, dict]:
    binary = _find_runtime_binary()
    proc = subprocess.run(
        [str(binary), subcmd, *args],
        capture_output=True,
        text=True,
        stdin=subprocess.DEVNULL,
    )
    stdout = proc.stdout.strip()
    if stdout:
        try:
            payload = json.loads(stdout)
        except ValueError as exc:
            return (
                2,
                {
                    "verdict": "error",
                    "phase": "runtime",
                    "diagnostic": f"malformed JSON from sigaba-runtime {subcmd}: {exc}",
                },
            )
        if not isinstance(payload, dict):
            return (
                2,
                {
                    "verdict": "error",
                    "phase": "runtime",
                    "diagnostic": f"expected JSON object from sigaba-runtime {subcmd}",
                },
            )
        return proc.returncode, payload
    if proc.returncode == 0:
        return (
            2,
            {
                "verdict": "error",
                "phase": "runtime",
                "diagnostic": f"empty output from sigaba-runtime {subcmd}",
            },
        )
    detail = (proc.stderr.strip() or stdout or f"sigaba-runtime {subcmd} exited {proc.returncode}")
    return (
        1 if proc.returncode == 1 else 2,
        {"verdict": "error", "phase": "runtime", "diagnostic": detail},
    )


def dispatch(argv: list[str]) -> tuple[int, dict]:
    if not argv:
        raise Failure("usage", "expected hardware subcommand")
    cmd = argv[0]
    rest = argv[1:]
    if cmd == "verify-opcodes":
        p = _Parser(
            prog="sigaba verify-opcodes",
            allow_abbrev=False,
            description="Independently audit hardware opcode equivalence proofs in Bubblewrap.",
        )
        p.add_argument("--project", type=Path, help="Audit Lake package root")
        p.add_argument("--module", required=True, help="Declaring audit Lean module")
        p.add_argument("--cert", required=True, help="Fully qualified OpcodeAuditCert declaration")
        p.add_argument("--manifest", type=Path, required=True, help="Kernel manifest JSON")
        p.add_argument(
            "--scope",
            default="opcodes_profile",
            choices=sorted(VALID_SCOPES),
            help="Audit scope",
        )
        p.add_argument("--opcode-spec-const", help="Pure IR semantic opcode spec constant (S_sem)")
        p.add_argument("--hw-spec-const", help="Hardware opcode spec constant (S_hw)")
        p.add_argument("--submission-project", type=Path, help="Submission Lake package root")
        p.add_argument("--submission-module", help="Submission Lean module")
        p.add_argument("--submission-theorem", help="Submission closed theorem")
        p.add_argument("--compiler-const", help="Designated IR compiler constant (C)")
        p.add_argument("--protocol-const", help="Protocol constant (P)")
        p.add_argument(
            "--submission-dependency",
            action="append",
            default=[],
            metavar="NAME=DIR",
            help="External local dependency for submission resolver",
        )
        p.add_argument("--against", type=Path, help="Caller-approved external problem snapshot")
        p.add_argument("--emit-audit-record", type=Path, help="Output path for audit-record.json")
        p.add_argument(
            "--dependency",
            action="append",
            default=[],
            metavar="NAME=DIR",
            help="External local dependency for audit resolver",
        )
        p.add_argument("--timeout", type=float, default=900, help="Wall time limit in seconds")
        p.add_argument("--json", action="store_true", help="Emit JSON output")
        ns = p.parse_args(rest)
        return verify_opcodes(
            project=ns.project,
            module=ns.module,
            cert=ns.cert,
            manifest=ns.manifest,
            scope=ns.scope,
            opcode_spec_const=ns.opcode_spec_const,
            hw_spec_const=ns.hw_spec_const,
            submission_project=ns.submission_project,
            submission_module=ns.submission_module,
            submission_theorem=ns.submission_theorem,
            compiler_const=ns.compiler_const,
            protocol_const=ns.protocol_const,
            submission_grants=_parse_grants(ns.submission_dependency, "--submission-dependency"),
            against=ns.against,
            emit_audit_record=ns.emit_audit_record,
            grants=_parse_grants(ns.dependency, "--dependency"),
            timeout=ns.timeout,
        )

    if cmd == "plan":
        p = _Parser(
            prog="sigaba plan",
            allow_abbrev=False,
            description="Validate ExecGraph, run GPU (W, C) auto-planning, and emit FrozenGpuPlan.",
        )
        p.add_argument("--graph", type=Path, required=True)
        p.add_argument("--kernels", type=Path, required=True)
        p.add_argument("--audit-record", type=Path)
        p.add_argument("--allow-unaudited", action="store_true")
        p.add_argument("--out", type=Path)
        p.add_argument("--profile-nodes", action="store_true")
        p.add_argument("--json", action="store_true")
        ns = p.parse_args(rest)
        if (ns.audit_record is not None) == ns.allow_unaudited:
            raise Failure("usage", "choose either --audit-record A.json or --allow-unaudited")
        cli_args = ["--graph", str(ns.graph), "--kernels", str(ns.kernels)]
        if ns.audit_record is not None:
            cli_args += ["--audit-record", str(ns.audit_record)]
        if ns.allow_unaudited:
            cli_args.append("--allow-unaudited")
        if ns.out is not None:
            cli_args += ["--out", str(ns.out)]
        if ns.profile_nodes:
            cli_args.append("--profile-nodes")
        return _invoke_runtime("plan", cli_args)

    if cmd == "bench":
        p = _Parser(
            prog="sigaba bench",
            allow_abbrev=False,
            description="Run 1/2-probe linear-interpolation benchmark estimation.",
        )
        p.add_argument("--graph", type=Path, required=True)
        p.add_argument("--kernels", type=Path, required=True)
        p.add_argument("--audit-record", type=Path)
        p.add_argument("--allow-unaudited", action="store_true")
        p.add_argument("--json", action="store_true")
        ns = p.parse_args(rest)
        if (ns.audit_record is not None) == ns.allow_unaudited:
            raise Failure("usage", "choose either --audit-record A.json or --allow-unaudited")
        cli_args = ["--graph", str(ns.graph), "--kernels", str(ns.kernels)]
        if ns.audit_record is not None:
            cli_args += ["--audit-record", str(ns.audit_record)]
        if ns.allow_unaudited:
            cli_args.append("--allow-unaudited")
        return _invoke_runtime("bench", cli_args)

    if cmd == "run":
        p = _Parser(
            prog="sigaba run",
            allow_abbrev=False,
            description="Execute an ExecGraph on CPU or GPU at native speed.",
        )
        p.add_argument("--graph", type=Path, required=True)
        p.add_argument("--kernels", type=Path, required=True)
        p.add_argument("--audit-record", type=Path)
        p.add_argument("--allow-unaudited", action="store_true")
        p.add_argument("--plan", type=Path)
        p.add_argument("--inputs", type=Path, required=True)
        p.add_argument("--outputs", type=Path, required=True)
        p.add_argument("--backend", default=None, choices=["cpu", "gpu"])
        p.add_argument("--coins-file", type=Path)
        p.add_argument("--json", action="store_true")
        ns = p.parse_args(rest)
        if (ns.audit_record is not None) == ns.allow_unaudited:
            raise Failure("usage", "choose either --audit-record A.json or --allow-unaudited")
        cli_args = [
            "--graph",
            str(ns.graph),
            "--kernels",
            str(ns.kernels),
            "--inputs",
            str(ns.inputs),
            "--outputs",
            str(ns.outputs),
        ]
        if ns.backend is not None:
            cli_args += ["--backend", ns.backend]
        if ns.audit_record is not None:
            cli_args += ["--audit-record", str(ns.audit_record)]
        if ns.allow_unaudited:
            cli_args.append("--allow-unaudited")
        if ns.plan is not None:
            cli_args += ["--plan", str(ns.plan)]
        if ns.coins_file is not None:
            cli_args += ["--coins-file", str(ns.coins_file)]
        return _invoke_runtime("run", cli_args)

    raise Failure("usage", f"unknown hardware subcommand: {cmd}")
