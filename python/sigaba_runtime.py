"""Local, offline runtime for verification. Only the provisioned Core is trusted."""

from __future__ import annotations

import hashlib
import json
import os
import selectors
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
from contextlib import contextmanager
from pathlib import Path

CORE = Path(__file__).resolve().parents[1]
VERSION = "0.9.0"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIB = Path(".lake/build/lib/lean")


class Failure(Exception):
    """A rejected proof has exit status 1. An inconclusive check always has status 2."""

    def __init__(self, phase: str, message: str, *, rejected: bool = False):
        super().__init__(message)
        self.phase = phase
        self.status = 1 if rejected else 2


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def fingerprint(value) -> str:
    return digest(json.dumps(value, ensure_ascii=False, sort_keys=True,
                             separators=(",", ":"), allow_nan=False).encode())


def read_regular(path: Path, limit: int = 1 << 20) -> str | None:
    """Read a bounded regular file. Never follow an output link or wait for a writer."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode) or st.st_size > limit:
                return None
            with os.fdopen(fd, "rb", closefd=False) as f:
                data = f.read(limit + 1)
            if len(data) == st.st_size:
                return data.decode("utf-8")
        finally:
            os.close(fd)
    except (OSError, UnicodeError):
        pass
    return None


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate field {key}")
        result[key] = value
    return result


def _nonfinite(token):
    raise ValueError(f"invalid JSON constant {token}")


def read_object(path: Path, phase: str, limit: int = 1 << 20) -> dict:
    text = read_regular(path, limit)
    if text is None:
        raise Failure(phase, f"missing, unsafe or oversized file: {path.name}")
    try:
        obj = json.loads(text, object_pairs_hook=_unique, parse_constant=_nonfinite)
    except (ValueError, RecursionError) as e:
        raise Failure(phase, f"invalid JSON in {path.name}: {e}") from e
    if not isinstance(obj, dict):
        raise Failure(phase, f"expected an object in {path.name}")
    return obj


def package_name(entry: dict) -> str:
    name = entry.get("name")
    if not isinstance(name, str):
        raise Failure("dependencies", "missing package name in manifest")
    if name.startswith("«") and name.endswith("»"):
        name = name[1:-1]
    if not name or not all(c.isalnum() or c in "_-" for c in name):
        raise Failure("dependencies", f"unsupported Lake package name: {name!r}")
    return name


def _trusted_command(command: list[str], directory: Path = CORE) -> str:
    # No candidate path is ever used as the cwd of a host process.
    try:
        proc = subprocess.run(command, cwd=directory, capture_output=True, text=True,
                              stdin=subprocess.DEVNULL, timeout=30, env={
                                  "PATH": "/usr/bin:/bin", "HOME": "/nonexistent",
                                  "GIT_CONFIG_NOSYSTEM": "1", "GIT_OPTIONAL_LOCKS": "0",
                                  "GIT_NO_LAZY_FETCH": "1", "GIT_ALLOW_PROTOCOL": "",
                              })
    except (OSError, subprocess.TimeoutExpired) as e:
        raise Failure("environment", f"cannot run {command[0]}: {e}") from e
    if proc.returncode:
        raise Failure("environment", f"cannot inspect {directory.name}: {proc.stderr[-600:]}")
    return proc.stdout.strip()


def _git(directory: Path, *args: str) -> str:
    return _trusted_command(["git", "-c", f"safe.directory={directory}", *args], directory)


def toolchain_root(pin: str) -> Path:
    # Resolve an installed toolchain only. Running the Elan shim can initiate a download.
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    install = home / "toolchains" / pin.replace("/", "--").replace(":", "---")
    if not (install / "bin/lean").is_file():
        lean = shutil.which("lean")
        if not lean or Path(lean).resolve().name != "lean":
            raise Failure("environment", f"install {pin} first or set ELAN_HOME")
        install = Path(lean).resolve().parents[1]
    if not all((install / f).is_file() for f in
               ("bin/lake", "lib/lean/Init.olean", "lib/lean/libLake_shared.so")):
        raise Failure("environment", f"incomplete Lean/Lake installation for {pin}")
    version = _trusted_command([str(install / "bin/lean"), "--version"])
    if not version.startswith("Lean (version " + pin.split(":v")[-1] + ","):
        raise Failure("environment", f"toolchain mismatch, expected {pin}, found {version}")
    return install.resolve()


class Runtime:
    """The pinned Lean search path, derived exclusively from the selected installation."""

    def __init__(self, timeout: float = 900):
        self.deadline = time.monotonic() + timeout
        self._lock = threading.Lock()
        self._running = set()
        self._cancelled = False
        self.pin = (CORE / "lean-toolchain").read_text().strip()
        self.install = toolchain_root(self.pin)
        self.manifest = read_object(CORE / "lake-manifest.json", "environment")
        self.pins = {package_name(p): p for p in self.manifest["packages"]}
        self.locations = {"SigabaNeo": CORE}
        self.libraries = {"SigabaNeo": CORE / LIB}
        for name, pin in self.pins.items():
            path = (CORE / ".lake/packages" / name).resolve()
            if not (path / pin["configFile"]).is_file() or not (path / ".git").exists():
                raise Failure("dependencies", f"unavailable pinned dependency {name}, provision Core")
            if _git(path, "rev-parse", "HEAD") != pin["rev"]:
                raise Failure("dependencies", f"revision mismatch for {name}, expected {pin['rev']}")
            # HEAD alone does not identify a dependency with edited or additional sources.
            if _git(path, "status", "--porcelain", "--untracked-files=all", "--",
                    "*.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                raise Failure("dependencies", f"modified sources in pinned dependency {name}")
            self.locations[name] = path
            # Some packages only provide tooling and have no compiled Lean modules.
            if (path / LIB).is_dir():
                self.libraries[name] = path / LIB
        for name, module in [("mathlib", "Mathlib"), ("cslib", "Cslib"),
                             ("cslib-frontier", "CslibFrontier")]:
            if name not in self.libraries or not (self.libraries[name] / module).is_dir():
                raise Failure("dependencies", f"missing build for {name}, run lake build in Core")
        for module in ["SigabaNeo/Trusted/Check", "SigabaNeo/Trusted/Submission", "SigabaNeoDSL"]:
            if not (CORE / LIB / (module + ".olean")).is_file():
                raise Failure("environment", f"missing {module}, run lake build in Core")
        inputs = [CORE / x for x in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]
        for lib in ("SigabaNeo", "SigabaNeoDSL", "SigabaNeoStd", "SigabaNeoLatex"):
            inputs += [CORE / (lib + ".lean"), *(CORE / lib).rglob("*.lean")]
        self.core_digest = fingerprint({str(p.relative_to(CORE)): digest(p.read_bytes())
                                        for p in inputs})
        self.revision = (_git(CORE, "rev-parse", "HEAD") if (CORE / ".git").exists()
                         else "sha256:" + self.core_digest)
        verifier_files = ("bin/sigaba", "python/sigaba_cli.py", "python/sigaba_verify.py",
                          "python/sigaba_project.py", "python/sigaba_runtime.py",
                          "python/sigaba_statement.py", "python/sigaba_ledger.py",
                          "python/Resolve.lean")
        self.identity = dict(coreRevision=self.revision, coreDigest=self.core_digest,
                             leanToolchain=self.pin, verifierDigest=fingerprint({
                                 f: digest((CORE / f).read_bytes())
                                 for f in verifier_files}))
        self.search = [self.install / "lib/lean", *self.libraries.values()]
        self.mounts = {"/lean/bin": self.install / "bin", "/lean/lib": self.install / "lib"}
        self.mounts.update({f"/libroot/{name}": path for name, path in self.libraries.items()})
        self.lean_path = ":".join(["/lean/lib/lean", *(f"/libroot/{k}" for k in self.libraries)])
        self.run("isolation", ["/usr/bin/true"])

    def check_imports(self) -> None:
        """Exercise the installed imports as the verifier user, without a consumer package."""
        with tempfile.TemporaryDirectory(prefix="sigaba-doctor-") as tmp:
            probe = Path(tmp) / "Doctor.lean"
            probe.write_text("import SigabaNeo.Trusted.Check\n"
                             "import SigabaNeo.Trusted.Submission\nimport SigabaNeoDSL\n")
            self.run("dependencies", ["/lean/bin/lean", "/Doctor.lean"],
                     readonly={"/Doctor.lean": probe})

    def cancel(self):
        """Stop sibling sandboxes on interruption or a failed parallel build."""
        with self._lock:
            self._cancelled = True
            for proc in self._running:
                proc.kill()

    @contextmanager
    def _track(self, proc):
        with self._lock:
            if self._cancelled:
                proc.kill()
                raise Failure("interrupted", "verification cancelled")
            self._running.add(proc)
        try:
            yield
        finally:
            with self._lock:
                self._running.discard(proc)

    def run(self, phase: str, command: list[str], *, readonly: dict | None = None,
            writable: dict | None = None, cwd: str = "/tmp", search: str | None = None) -> None:
        mounts = {**self.mounts, **(readonly or {})}
        args = sandbox_prefix(mounts, writable or {}, cwd, search or self.lean_path)
        remaining = self.deadline - time.monotonic()
        if remaining <= 0:
            raise Failure(phase, "verification timed out")
        try:
            with subprocess.Popen([*args, *command], env={}, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  start_new_session=True) as proc, self._track(proc):
                try:
                    # Keep only a bounded diagnostic tail. Do not give build code a writable
                    # file descriptor to a host log or forward its output to the caller.
                    tail = b""
                    with selectors.DefaultSelector() as selector:
                        selector.register(proc.stdout, selectors.EVENT_READ)
                        while True:
                            left = self.deadline - time.monotonic()
                            if left <= 0 or not selector.select(min(left, 86400)):
                                raise Failure(phase, "verification timed out")
                            data = os.read(proc.stdout.fileno(), 65536)
                            if not data:
                                break
                            tail = (tail + data)[-4096:]
                    status = proc.wait(timeout=max(0, self.deadline - time.monotonic()))
                except BaseException:
                    # Bubblewrap also tears down the nested PID namespace.
                    proc.kill()
                    proc.wait()
                    raise
        except subprocess.TimeoutExpired as e:
            raise Failure(phase, "verification timed out") from e
        except OSError as e:
            raise Failure("isolation", f"cannot start bubblewrap: {e}") from e
        if status:
            message = tail.decode("utf-8", "replace").strip()
            if "bwrap:" in message or phase == "isolation":
                raise Failure("isolation", f"bubblewrap unavailable: {message}")
            # Lean also exits 1 if an installed transitive import is missing or unreadable.
            if any(f"{error} '{root}" in message
                   for error in ("failed to open file", "object file", "failed to read file")
                   for root in ("/libroot/", "/lean/lib/lean/")):
                raise Failure("dependencies", message)
            # A compiler diagnostic is a candidate error. A crash is inconclusive.
            rejected = phase == "build" and status == 1 and "error" in message.lower()
            raise Failure(phase, message or f"{phase} exited {status}", rejected=rejected)


def sandbox_prefix(readonly: dict, writable: dict, cwd: str, search: str) -> list[str]:
    """Start from an empty root. The only writable host mounts are disposable outputs."""
    bwrap = shutil.which("bwrap")
    if sys.platform != "linux" or not bwrap or Path(bwrap).resolve() != Path("/usr/bin/bwrap").resolve():
        raise Failure("isolation", "verification requires Linux and bubblewrap (bwrap)")
    # Lean looks up both /proc/self/exe and /proc/<pid>/exe. It is PID 1 of a new
    # namespace. Supply just those two links, without mounting procfs in a nested container.
    args = [bwrap, "--unshare-all", "--as-pid-1", "--die-with-parent", "--new-session",
            "--clearenv", "--dev", "/dev", "--tmpfs", "/tmp", "--dir", "/proc/self",
            "--symlink", "/lean/bin/lean", "/proc/self/exe", "--symlink", "self", "/proc/1"]
    for top in ("/usr/bin", "/usr/lib", "/usr/lib64", "/bin", "/lib", "/lib64",
                "/etc/ld.so.cache"):
        path = Path(top)
        if path.is_symlink():
            args += ["--symlink", os.readlink(path), top]
        elif path.exists():
            args += ["--ro-bind", top, top]
    for mode, mounts in (("--ro-bind", readonly), ("--bind", writable)):
        for target, source in mounts.items():
            args += [mode, str(source), target]
    for key, value in {"PATH": "/lean/bin:/usr/bin:/bin", "HOME": "/tmp", "LANG": "C.UTF-8",
                       "LEAN_PATH": search, "LEAN_SYSROOT": "/lean", "LEAN_NUM_THREADS": "2",
                       "LAKE_NO_CACHE": "1",
                       "GIT_ALLOW_PROTOCOL": "", "GIT_TERMINAL_PROMPT": "0"}.items():
        args += ["--setenv", key, value]
    return [*args, "--chdir", cwd, "--"]
