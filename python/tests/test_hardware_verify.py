"""Hardware verifier regressions using the installed libraries and disposable projects."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from hardware_fixtures import elf_image, hardware_pins

ROOT = Path(__file__).resolve().parents[2]
HW = ROOT / "hardware-verify"
CLI = ROOT / "bin/sigaba"
HW_BUILT = (HW / ".lake/build/lib/lean/SigabaNeoHardware/Audit.olean").is_file()
REQUIRE_HW = os.environ.get("SIGABA_REQUIRE_HARDWARE_TESTS") == "1"
sys.path.insert(0, str(ROOT / "python"))
from sigaba_hardware import _invoke_runtime, _verify_manifest
from sigaba_runtime import AXIOMS, Failure, fingerprint

CORE_DIGEST = "f9625ec38c9d423be171830a3cc4a20b9dbb6fef564fea158273cc073edf850d"


def package(directory, name, deps, modules):
    directory.mkdir()
    shutil.copy(ROOT / "lean-toolchain", directory)
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    lock.update(name=name, packages=[
        *(dict(name=k, type="path", scope="", dir=str(v), inherited=False,
               configFile="lakefile.toml", manifestFile="lake-manifest.json")
          for k, v in deps.items()),
        *hardware_pins(deps),
        *(dict(d, inherited=True) for d in lock["packages"])])
    (directory / "lake-manifest.json").write_text(json.dumps(lock))
    config = f'name = "{name}"\n'
    for key, path in deps.items():
        config += f'[[require]]\nname = "{key}"\npath = "{path}"\n'
    for module in modules:
        config += f'[[lean_lib]]\nname = "{module}"\n'
    (directory / "lakefile.toml").write_text(config)


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.project = self.root / "candidate"
        package(self.project, "Candidate", {"SigabaNeo": ROOT, "SigabaNeoHardware": HW},
                ["Smoke"])
        self.source = self.project / "Smoke.lean"
        shutil.copy(HW / "tests/Smoke.lean", self.source)
        self.record = self.root / "audit-record.json"
        self.manifest = self.root / "kernel-manifest.json"
        self.binary = self.root / "zero.bin"
        payload = elf_image(bytes.fromhex("b8 00 00 00 00 c3"))
        self.binary.write_bytes(payload)
        self.entry = dict(symbol="zero", path=self.binary.name,
                          sha256=hashlib.sha256(payload).hexdigest())
        self.write_manifest(self.entry)

    def write_manifest(self, entry):
        self.manifest.write_text(json.dumps({"zero": {"x86_64": entry}}))

    def require_hardware_build(self):
        if not HW_BUILT and not REQUIRE_HW:
            self.skipTest("hardware-verify package not built (run `lake -d hardware-verify build`)")

    def audit(self, scope="opcodes_symbolic", *args, cert="Smoke.cert", status=0,
              module="Smoke"):
        self.require_hardware_build()
        if cert == "Smoke.cert":
            self.source.write_text(self.source.read_text().split("theorem terminates")[0] +
                                   "\nend Smoke\n")
        proc = subprocess.run([CLI, "verify-opcodes", "--project", self.project,
                               "--module", module, "--cert", cert, "--manifest", self.manifest,
                               "--scope", scope, "--emit-audit-record", self.record, "--json", *args],
                              text=True, capture_output=True)
        self.assertEqual(proc.returncode, status, proc.stdout + proc.stderr)
        result = json.loads(proc.stdout)
        if status:
            self.assertFalse(self.record.exists())
            return result
        self.assertEqual(result["verdict"], "verified")
        self.assertLessEqual(set(result["axioms"]), AXIOMS)
        record = json.loads(self.record.read_text())
        checksum = record.pop("auditDigest")
        self.assertEqual(fingerprint(record), checksum)
        self.assertEqual(result["auditDigest"], checksum)
        self.assertEqual(record["coreDigest"], CORE_DIGEST)
        self.assertEqual(record["scope"], scope)
        self.assertEqual(record["opcodes"][0]["payloadSha256"], self.entry["sha256"])
        return record

    def test_ptx_profiles(self):
        shutil.copy(HW / "tests/PtxFixtures.lean", self.source)
        payload = (HW / "tests/zero.ptx").read_bytes()
        (self.root / "zero.ptx").write_bytes(payload)
        self.entry = dict(symbol="zero", path="zero.ptx", sha256=hashlib.sha256(payload).hexdigest())
        self.manifest.write_text(json.dumps({op: {"ptx": self.entry} for op in ("zero", "sample")}))
        record = self.audit("opcodes_profile", cert="PtxFixtures.cert")
        profiles = {op["opId"]: op["authorizedProfiles"] for op in record["opcodes"]}
        fixed, tiles = profiles["zero"]
        sample, = profiles["sample"]
        for profile, count in ((fixed, 0), (sample, 1)):
            self.assertEqual(profile["kind"], "exact")
            self.assertEqual(profile["coinBytes"], count)
            self.assertEqual(profile["scalarParams"], [0, 1])
            self.assertEqual(profile["ptxLaunch"]["grid"], [1, 1, 1])
        self.assertEqual(tiles["kind"], "tile_range")
        self.assertEqual(tiles["tileStartRange"], [0, 7])
        self.assertEqual(tiles["tileLenRange"], [1, 16])
        self.assertEqual(tiles["ptxLaunch"]["grid"][0], dict(base=0, startCoeff=0, lenCoeff=1))

    def test_symbolic(self):
        self.assertEqual(self.audit()["opcodes"][0]["authorizedProfiles"], [])

    def test_vacuous_profile(self):
        result = self.audit("opcodes_profile", status=1)
        self.assertEqual(result["phase"], "binding")
        self.assertIn("AuthorizedProfile", result["diagnostic"])

    def test_manifest(self):
        ops = [dict(opId="zero", backend="x86_64", symbol="zero",
                    payloadSha256=self.entry["sha256"])]
        _verify_manifest(self.manifest, ops)
        for key, value in [("symbol", "other"), ("sha256", "0" * 64), ("path", "absent"),
                           ("path", None)]:
            with self.subTest(key=key, value=value), self.assertRaises(Failure):
                self.write_manifest({**self.entry, key: value})
                _verify_manifest(self.manifest, ops)
        self.write_manifest(self.entry)
        self.binary.write_bytes(b"changed")
        with self.assertRaisesRegex(Failure, "on-disk"):
            _verify_manifest(self.manifest, ops)

    def test_minimal_installation(self):
        (self.root / "bin").mkdir()
        (self.root / "python").mkdir()
        cli = self.root / "bin/sigaba"
        shutil.copy(CLI, cli)
        for path in (ROOT / "python").glob("*.py"):
            if path.name != "sigaba_hardware.py":
                shutil.copy(path, self.root / "python")
        for cmd in ("verify-opcodes", "plan", "bench", "run"):
            with self.subTest(cmd=cmd):
                proc = subprocess.run([cli, cmd, "--json"], capture_output=True, text=True)
                self.assertEqual(proc.returncode, 2, proc.stderr)
                self.assertEqual(json.loads(proc.stdout)["phase"], "environment")

    def concrete(self):
        self.manifest.write_text(json.dumps({k: {"x86_64": self.entry}
                                             for k in ("zero", "sample")}))

    def test_profile(self):
        self.concrete()
        record = self.audit("opcodes_profile", cert="Smoke.concrete")
        self.assertEqual([o["opId"] for o in record["opcodes"]], ["zero", "sample"])
        for op in record["opcodes"]:
            self.assertEqual(op["authorizedProfiles"][0]["kind"], "exact")

    def bound_project(self):
        self.concrete()
        ir = self.root / "ir"
        package(ir, "Pure", {"SigabaNeo": ROOT}, ["Opcodes"])
        shutil.copy(HW / "tests/Opcodes.lean", ir)
        sub = self.root / "submission"
        deps = {"SigabaNeo": ROOT, "Pure": ir}
        package(sub, "ExampleProject", deps, ["ExampleProject"])
        example = ROOT / "tests/integration/ExampleProject/ExampleProject"
        shutil.copytree(example, sub / "ExampleProject")
        result = sub / "ExampleProject/Result.lean"
        result.write_text("import Opcodes\n" + result.read_text().replace(
            "sigaba submission", """def protocol := idleImpl 0
def compileTable (_ : Fin 2 → Unit → SigabaNeo.Machine 0)
    (p : ℕ → SigabaNeo.Impl Example.sig 0) := p

sigaba submission""").replace("implementation := idleImpl 0",
                              "implementation := compileTable PureTable.spec.tmFamily protocol"))
        self.project = self.root / "bound"
        package(self.project, "Bound", {**deps, "ExampleProject": sub, "SigabaNeoHardware": HW},
                ["Smoke", "AuditCase"])
        self.source = self.project / "Smoke.lean"
        shutil.copy(HW / "tests/Smoke.lean", self.source)
        body = self.source.read_text()
        body, cert = body.split("def concrete", 1)
        self.source.write_text("import Opcodes\n" + body + """
def hw : HardwareOpcodeSpec (Fin 2) PureTable.spec.Param PureTable.spec.In PureTable.spec.Out :=
  ⟨fun _ _ => abi, fun _ _ => params, fun _ _ => launch⟩
end Smoke
""")
        (self.project / "AuditCase.lean").write_text(
            "import Smoke\nimport ExampleProject.Result\nopen SigabaNeo.Hardware\n"
            "namespace Smoke\ndef concrete" + cert)
        return ["--submission-project", sub, "--submission-module", "ExampleProject.Result",
                "--submission-theorem", "ExampleProject.result", "--opcode-spec-const",
                "PureTable.spec", "--hw-spec-const", "Smoke.hw", "--compiler-const",
                "ExampleProject.compileTable", "--protocol-const", "ExampleProject.protocol",
                "--dependency", f"Pure={ir}", "--submission-dependency", f"Pure={ir}"]

    def test_bound(self):
        args = self.bound_project()
        record = self.audit("submission_bound", *args, module="AuditCase", cert="Smoke.concrete")
        self.assertIsNone(record["submission"]["approvalDigest"])

    def test_approved(self):
        args = self.bound_project()
        snapshot = self.root / "approved.json"
        proc = subprocess.run([CLI, "statement", "snapshot", "--project", args[1],
                               "--module", "ExampleProject.Spec", "--problem", "ExampleProject.Fixed",
                               "--dependency", args[-1], "--out", snapshot, "--json"],
                              text=True, capture_output=True)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        args.extend(["--against", snapshot])
        record = self.audit("approved_submission_bound", *args, module="AuditCase",
                            cert="Smoke.concrete")
        self.assertEqual(record["submission"]["approvalDigest"],
                         json.loads(snapshot.read_text())["approvalDigest"])
        self.record.unlink()
        with (args[1] / "ExampleProject/Spec.lean").open("a") as f:
            f.write("\n-- changed\n")
        result = self.audit("approved_submission_bound", *args, module="AuditCase",
                            cert="Smoke.concrete", status=1)
        self.assertEqual(result["phase"], "approval")

    def test_forbidden_code(self):
        original = self.source.read_text()
        for kind, code in [("unsafe", "unsafe def bad : Nat := 0"),
                           ("unsafe", "inductive Fake | mk\nunsafe def Fake.ctorIdx._impl : Nat := 0"),
                           ("partial", "partial def bad (n : Nat) : Nat := bad n")]:
            with self.subTest(kind=kind, code=code):
                self.source.write_text(original.replace("def cert", code + "\n\ndef cert"))
                result = self.audit(status=1)
                self.assertEqual(result["phase"], "replay")
                self.assertIn(kind, result["diagnostic"])

    def test_nonstandard_axiom(self):
        text = self.source.read_text().replace("theorem symbolic", "axiom cheat : False\ntheorem symbolic")
        start = text.index("  ⟨fun _ h => h.elim")
        self.source.write_text(text[:start] + "  cheat.elim\n\n" + text[text.index("def cert"):])
        result = self.audit(status=1)
        self.assertEqual(result["phase"], "axioms")
        self.assertIn("cheat", result["diagnostic"])

    def test_x86_dependency_pins(self):
        path = self.project / "lake-manifest.json"
        original = path.read_text()
        for key, field in [("x86", None), ("x86", "inputRev"), ("x86proofs", "rev")]:
            with self.subTest(key=key, field=field):
                lock = json.loads(original)
                entry = next(p for p in lock["packages"] if p["name"] == key)
                if field:
                    entry[field] = "0" * 40
                else:
                    lock["packages"].remove(entry)
                path.write_text(json.dumps(lock))
                result = self.audit(status=2)
                self.assertEqual(result["phase"], "dependencies")
                self.assertIn(key, result["diagnostic"])

    def test_candidate_semantics(self):
        self.source.write_text(self.source.read_text().replace(
            "theorem symbolic", """def fake : RelationalSemantics X86Program where
  decode := decodeImage
  Terminates := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True

theorem symbolic""").replace("x86Semantics fits", "fake fits"))
        result = self.audit(status=1)
        self.assertEqual(result["phase"], "binding")
        self.assertIn("trusted", result["diagnostic"])

    def test_changed_binary(self):
        self.binary.write_bytes(b"modified")
        result = self.audit(status=1)
        self.assertEqual(result["phase"], "manifest")
        self.assertIn("on-disk", result["diagnostic"])

    def table_case(self, edit, diagnostic=None):
        self.concrete()
        self.project = self.root / "table"
        package(self.project, "Tables", {"SigabaNeo": ROOT, "SigabaNeoHardware": HW},
                ["Opcodes", "Adapter", "Smoke"])
        pure = (HW / "tests/Opcodes.lean").read_text().replace("=> True", "=> False")
        body = (HW / "tests/Smoke.lean").read_text().split("def cert")[0]
        adapter = "import Opcodes\n" + body + """
def hw : HardwareOpcodeSpec (Fin 2) PureTable.spec.Param PureTable.spec.In PureTable.spec.Out :=
  ⟨fun _ _ => abi, fun _ _ => params, fun _ _ => launch⟩
end Smoke
"""
        cert = """import Adapter
open SigabaNeo.Hardware
namespace Smoke
def table : OpcodeAuditCert := ⟨[
  { opId := "zero", backend := .x86_64, kind := .det, equivTheorem := ``symbolic,
    specKeyIndex := some 0 },
  { opId := "sample", backend := .x86_64, kind := .det, equivTheorem := ``symbolic,
    specKeyIndex := some 1 }]⟩
end Smoke
"""
        pure, adapter, cert = edit(pure, adapter, cert)
        (self.project / "Opcodes.lean").write_text(pure)
        (self.project / "Adapter.lean").write_text(adapter)
        (self.project / "Smoke.lean").write_text(cert)
        result = self.audit("opcodes_symbolic", "--opcode-spec-const", "PureTable.spec",
                            "--hw-spec-const", "Smoke.hw", cert="Smoke.table",
                            status=1 if diagnostic else 0)
        if diagnostic:
            self.assertEqual(result["phase"], "binding")
            self.assertIn(diagnostic, result["diagnostic"])

    def test_swapped_ids(self):
        self.table_case(lambda p, a, c: (p, a, c.replace('"zero"', '"tmp"').replace(
            '"sample"', '"zero"').replace('"tmp"', '"sample"')), "disagrees")

    def test_duplicate_ids(self):
        self.table_case(lambda p, a, c: (p.replace('"sample"', '"zero"'), a, c), "duplicate opId")

    def test_missing_coverage(self):
        self.table_case(lambda p, a, c: (p, a, c.split('},\n  { opId')[0] +
                                         '}]⟩\nend Smoke\n'), "incomplete opcode table")

    def test_restricted_domain(self):
        def restrict(p, a, c):
            return (p.replace("In := fun _ _ => Unit", "In := fun _ _ => Bool"),
                    a.replace("PureTable.spec.In", "(fun _ _ => Unit)"), c)
        self.table_case(restrict, "In mismatch")

    def test_nullary_dispatch(self):
        def constructors(p, a, c):
            p = p.replace("def spec", "inductive Op where | zero | sample\ndef spec")
            p = p.replace("(Fin 2)", "Op").replace("if i.val = 0 then", "if isZero i then")
            p = p.replace("def spec", "def isZero : Op → Bool | .zero => true | _ => false\ndef spec")
            a = a.replace("(Fin 2)", "PureTable.Op")
            for i, name in enumerate(("zero", "sample")):
                c = c.replace(f"specKeyIndex := some {i}", f"specKeyName := some ``PureTable.Op.{name}")
            return p, a, c
        self.table_case(constructors)

    def test_shared_closure(self):
        from sigaba_hardware import _check_shared_modules
        item = dict(module="Opcodes", package="Pure", text="import SigabaNeo",
                    imports=["SigabaNeo"], options={}, source="Opcodes.lean")
        _check_shared_modules([item], [item.copy()])
        for field, value in dict(package="Other", text="", imports=[], options={"autoImplicit": False},
                                 source="Other/Opcodes.lean").items():
            with self.subTest(field=field), self.assertRaises(Failure) as caught:
                _check_shared_modules([item], [{**item, field: value}])
            self.assertEqual((caught.exception.status, caught.exception.phase), (1, "ownership"))

    def test_empty_domain(self):
        code = self.source.read_text().split("def concrete")[0] + """
def emptyAbi (p : Unit) : AbiLayout Empty Unit where
  numInputs := 0
  numOutputs := 0
  paramCount := 0
  inSizes := Fin.elim0
  outSizes := Fin.elim0
  inAligns := Fin.elim0
  outAligns := Fin.elim0
  scratchBytes := 0
  coinBytes := 0
  aligns_valid := (abi p).aligns_valid
  aliases_compat := by simp
  footprint_fits := by simp
  encodeIn := fun e => e.elim
  encodeIn_len := fun e => e.elim
  encodeIn_inj := fun e => e.elim
  encodeOut := (abi p).encodeOut
  encodeOut_len := (abi p).encodeOut_len
  decodeVal := (abi p).decodeVal
  decode_encode := (abi p).decode_encode

theorem emptyProof : DetEquiv (In := fun _ => Empty) (Out := fun _ => Unit)
    x86Semantics valid tm (fun _ e => e.elim) enc (fun _ _ e => e.elim)
    uniqueEnc emptyAbi params launch art :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, program, decoded,
    fun p _ => ⟨safe p, fun e => e.elim⟩⟩

def emptyCert : OpcodeAuditCert := ⟨[{
  opId := "zero", backend := .x86_64, kind := .det, equivTheorem := ``emptyProof,
  profiles := [``profile] }]⟩
end Smoke
"""
        self.source.write_text(code)
        result = self.audit("opcodes_profile", cert="Smoke.emptyCert", status=1)
        self.assertEqual(result["phase"], "binding")
        self.assertIn("profile witness", result["diagnostic"])

    def test_malformed_runtime_json(self):
        with mock.patch("sigaba_hardware._find_runtime_binary", return_value=Path("/fake/runtime")):
            for stdout in ("not json", "", "[]"):
                with self.subTest(stdout=stdout):
                    completed = subprocess.CompletedProcess(
                        ["/fake/runtime", "run"], 0, stdout=stdout, stderr=""
                    )
                    with mock.patch("sigaba_hardware.subprocess.run", return_value=completed):
                        code, payload = _invoke_runtime("run", [])
                    self.assertEqual(code, 2)
                    self.assertEqual(payload["verdict"], "error")
                    self.assertEqual(payload["phase"], "runtime")
            ok_proc = subprocess.CompletedProcess(
                ["/fake/runtime", "run"], 0, stdout='{"ok": true}\n', stderr=""
            )
            with mock.patch("sigaba_hardware.subprocess.run", return_value=ok_proc):
                code, payload = _invoke_runtime("run", [])
            self.assertEqual((code, payload), (0, {"ok": True}))

    def test_decoder_vectors(self):
        self.require_hardware_build()
        for module in ("Decoder", "Process", "Launch"):
            with self.subTest(module=module):
                proc = subprocess.run(["lake", "env", "lean", f"tests/{module}.lean"],
                                      cwd=HW, capture_output=True, text=True)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_linked_elf(self):
        self.require_hardware_build()
        if not REQUIRE_HW and (shutil.which("as") is None or shutil.which("ld") is None):
            self.skipTest("GNU assembler/linker not installed")
        obj, image = self.root / "status.o", self.root / "status.elf"
        subprocess.run(["as", "--64", "-o", obj, HW / "tests/Status.s"], check=True)
        subprocess.run(["ld", "-shared", "-Bsymbolic", "-z", "defs", "-z",
                        "max-page-size=4096", "--build-id=none", "-T", HW / "x86-kernel.ld",
                        "-o", image, obj], check=True)
        subprocess.run(["lake", "env", "lean", "--run", "tests/LinkedElf.lean", image],
                       check=True, cwd=HW)

    def test_assembler(self):
        if not REQUIRE_HW and (shutil.which("as") is None or shutil.which("objcopy") is None):
            self.skipTest("GNU assembler/objcopy not installed")
        import re
        obj = self.root / "vectors.o"
        raw = self.root / "vectors.bin"
        subprocess.run(["as", "--64", "-o", obj, HW / "tests/Vectors.s"], check=True)
        subprocess.run(["objcopy", "-O", "binary", "-j", ".text", obj, raw], check=True)
        source = (HW / "tests/Decoder.lean").read_text()
        vectors = re.findall(r"#guard checks #\[([^\]]+)\]", source)
        expected = bytes(int(v, 0) for row in vectors for v in row.split(","))
        self.assertEqual(raw.read_bytes(), expected)

    def test_coin_load(self):
        self.source.write_text((HW / "tests/Coin.lean").read_text())
        text = bytes.fromhex("41 0f b6 00 b8 00 00 00 00 c3")
        image = elf_image(text)
        self.binary.write_bytes(image)
        self.entry.update(symbol="sample", sha256=hashlib.sha256(image).hexdigest())
        self.manifest.write_text(json.dumps({"sample": {"x86_64": self.entry}}))
        record = self.audit("opcodes_profile", cert="Coin.concrete")
        self.assertEqual(record["opcodes"][0]["authorizedProfiles"][0]["coinBytes"], 1)

    def test_copy(self):
        self.source.write_text((HW / "tests/Copy.lean").read_text())
        text = bytes.fromhex("4c 8b 16 4c 8b 1a 41 8a 02 41 88 03 b8 00 00 00 00 c3")
        image = elf_image(text)
        self.binary.write_bytes(image)
        self.entry.update(symbol="copy", sha256=hashlib.sha256(image).hexdigest())
        self.manifest.write_text(json.dumps({"copy": {"x86_64": self.entry}}))
        record = self.audit("opcodes_profile", cert="CopyByte.cert")
        profile = record["opcodes"][0]["authorizedProfiles"][0]
        self.assertEqual((profile["inSizes"], profile["outSizes"]), ([1], [1]))
