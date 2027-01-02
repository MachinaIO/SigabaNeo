"""Negative tests for the submission-bound GPU audit. No CUDA device is needed."""

from io import BytesIO
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

PROJECT = Path(__file__).resolve().parents[2]
CUDA = PROJECT / "SigabaNeoStd/Lattices/GPU/cuda"
sys.path.insert(0, str(CUDA))
import check_gpu  # noqa: E402
import gpu_driver  # noqa: E402
from gpu_runtime import KERNELS, Ring, export_manifest, plan  # noqa: E402


class DeviceTransport(unittest.TestCase):
    def setUp(self):
        self.symbol = KERNELS["widen_add"]
        data = (CUDA / "generated/runtime.ptx").read_bytes()
        self.entry = check_gpu.extract_entry(data, self.symbol)
        self.header = f"image {self.symbol} {len(self.entry)}\n".encode()
        self.call = f"run {self.symbol} 1 256 8 2 4 4 1 1 1 1 8 0\n".encode()
        self.gpu = Mock(symbols={self.symbol: ("Runtime", data)})
        self.gpu.execute.return_value = b"\xff" * 8

    def transact(self, stream):
        output = BytesIO()
        gpu_driver.serve(self.gpu, BytesIO(stream), output)
        return output.getvalue()

    def test_exact_call(self):
        data = self.header + self.entry + self.call + b"abcdefghend\n"
        self.assertEqual(self.transact(data), b"ok\n" + b"\xff" * 8)
        self.gpu.execute.assert_called_once_with(plan("widen_add", Ring(1, (1 << 64,))),
                                                 [b"abcd", b"efgh"], standalone=True)

    def test_bad_image_launch_or_bytes(self):
        registered = self.header + self.entry
        bad = [
            self.call,
            self.header + self.entry[:-1] + b"x",
            registered + registered,
            registered + self.call.replace(b"256 ", b"32 "),
            registered + self.call.replace(b"4 4 ", b"8 4 "),
            registered + self.call.replace(b"8 0\n", b"8 7\n"),
            registered + self.call + b"abc",
        ]
        for stream in bad:
            with self.subTest(suffix=stream[-30:]), self.assertRaises((EOFError, ValueError)):
                self.transact(stream)
        self.gpu.execute.assert_not_called()

    def test_short_reply(self):
        self.gpu.execute.return_value = b""
        with self.assertRaises(ValueError):
            self.transact(self.header + self.entry + self.call + b"abcdefghend\n")


class DeviceContexts(unittest.TestCase):
    def test_driver_restores_callers_context(self):
        # Model two physical devices and a pre-existing caller context. Raw
        # operations must see their owner even when another driver is active.
        stack, released = [42], []

        def call(driver, name, *args):
            if name == "cuDeviceGet":
                args[0]._obj.value = args[1]
            elif name == "cuDevicePrimaryCtxRetain":
                args[0]._obj.value = 100 + args[1].value
            elif name == "cuDevicePrimaryCtxRelease_v2":
                self.assertEqual(stack, [42])
                released.append(args[0].value)
            elif name == "cuCtxPushCurrent_v2":
                stack.append(args[0].value)
            elif name == "cuCtxPopCurrent_v2":
                args[0]._obj.value = stack.pop()
            elif hasattr(driver, "device"):
                self.assertEqual(stack[-1], 100 + driver.device.value, name)
                if name == "cuEventCreate" and driver.device.value == 2:
                    raise RuntimeError("event creation failed")
                if name == "cuMemAllocHost_v2":
                    raise RuntimeError("allocation failed")

        request = plan("widen_add", Ring(1, (1 << 64,)))
        symbol = request.launches[0].symbol
        bound = request.bind([(8, 4), (16, 4)], (24, 8), (32, request.workspace_bytes))
        with (patch.object(gpu_driver.ct, "CDLL"), patch.object(gpu_driver.Driver, "call", call),
              patch("builtins.print")):
            first = gpu_driver.Driver(device_id=0)
            second = gpu_driver.Driver(device_id=1)
            self.assertEqual(stack, [42])
            first.symbols[symbol] = ("Runtime", b"test")
            with second.context():
                first.enqueue(bound)
                self.assertEqual(stack, [42, 101])
                with self.assertRaisesRegex(RuntimeError, "allocation failed"):
                    first.execute(request, (bytes(4), bytes(4)))
                self.assertEqual(stack, [42, 101])
            first.close()
            first.close()
            self.assertEqual(stack, [42])
            with self.assertRaisesRegex(RuntimeError, "closed"):
                first.enqueue(bound)
            second.close()
            with self.assertRaisesRegex(RuntimeError, "event creation failed"):
                gpu_driver.Driver(device_id=2)
        self.assertEqual(stack, [42])
        self.assertEqual(released, [0, 1, 2])


class Catalog(unittest.TestCase):
    def setUp(self):
        self.catalog = check_gpu.read_catalog(CUDA)

    def test_mandatory_target(self):
        for args in (["--lean"], ["--rebuild", "--lean"], ["--submission"] + ["A"] * 6):
            with self.subTest(args=args):
                result = subprocess.run([sys.executable, "-B", CUDA / "check_gpu.py", *args],
                                        cwd=PROJECT, text=True, capture_output=True)
                self.assertEqual(result.returncode, 2)
                self.assertIn("--lean requires --submission", result.stderr)

    def test_suite_requires_the_submission(self):
        # Exercise the real suite entry point in isolation. The stand-ins for
        # the build tools record the audit request and always fail that audit.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            run = root / "tests/run.sh"
            run.parent.mkdir()
            run.write_bytes((PROJECT / "tests/run.sh").read_bytes())
            env = dict(os.environ, PATH=tmp + os.pathsep + os.environ["PATH"])
            for command in ("lake", "python3"):
                tool = root / command
                tool.write_text("""#!/bin/sh
case "$2" in
  */cuda/check_gpu.py) echo "$@"; exit 42 ;;
esac
exit 0
""")
                tool.chmod(0o755)
            project = root / "AdvancedCryptography"
            cache = project / ".lake/build/lib/lean/PE/ExpLUT/GPU.olean"
            cache.parent.mkdir(parents=True)
            cache.touch()
            missing = subprocess.run(["bash", run], env=env, capture_output=True, text=True)
            self.assertEqual(missing.returncode, 1)
            self.assertIn("Missing proof source AdvancedCryptography/PE/ExpLUT/GPU.lean", missing.stderr)
            source = project / "PE/ExpLUT/GPU.lean"
            source.parent.mkdir(parents=True)
            source.touch()
            for args in ([], ["--serial"], ["-j", "2", "test_gpu_audit"]):
                with self.subTest(args=args):
                    failed = subprocess.run(["bash", run, *args], env=env, capture_output=True, text=True)
                    self.assertEqual(failed.returncode, 42)
                    self.assertIn("--lean --submission PE.ExpLUT AdvancedCryptography.ExpLUT PE.ExpLUT.GPU "
                                  "AdvancedCryptography.ExpLUT.GPU.backend AdvancedCryptography.ExpLUT.GPU.images "
                                  "AdvancedCryptography.ExpLUT.GPU.correct", failed.stdout)

    def test_catalog_cannot_qualify_a_proof(self):
        check_gpu.check_dispatch(CUDA, self.catalog)
        runtime = self.catalog["runtime"]
        for key in ("tapeModel", "archivedProfile", "reference", "skip", "kappa", "parameters",
                    "fixtures", "modules"):
            with self.subTest(key=key):
                with self.assertRaises(ValueError):
                    check_gpu.check_dispatch(CUDA, {**self.catalog, key: 136})
                with self.assertRaises(ValueError):
                    check_gpu.runtime_module(CUDA, {**runtime, key: 136})

    def test_runtime_image_and_sources(self):
        runtime = self.catalog["runtime"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for f in [*runtime["sources"], "generated/runtime.ptx"]:
                (root / f).parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(CUDA / f, root / f)
            data = check_gpu.runtime_module(root, runtime)
            self.assertEqual(check_gpu.digest(data), runtime["sha256"])
            with self.assertRaises(ValueError):
                check_gpu.runtime_module(root, {**runtime, "flags": ["-O0"]})
            extra = root / "generated" / "extra.ptx"
            extra.write_bytes(data)
            with self.assertRaises(ValueError):
                check_gpu.runtime_module(root, runtime)
            extra.unlink()
            (root / "runtime.cu").write_bytes(b"")
            with self.assertRaises(ValueError):
                check_gpu.runtime_module(root, runtime)

    def test_every_driver_is_required(self):
        check_gpu.check_dispatch(CUDA, self.catalog)
        stages = self.catalog["controllers"]["lattice.preimage_sample"]
        stages.reverse()
        with self.assertRaises(ValueError):
            check_gpu.check_dispatch(CUDA, self.catalog)
        self.catalog["controllers"].pop("lattice.preimage_sample")
        with self.assertRaises(ValueError):
            check_gpu.check_dispatch(CUDA, self.catalog)

    def test_single_dispatch_table(self):
        mod = self.catalog["runtime"]
        check_gpu.runtime_module(CUDA, mod)
        exported = export_manifest(mod["sha256"])["opcodes"]
        self.assertEqual(len(exported), len(mod["bindings"]))
        self.assertEqual({item["opId"]: item["symbol"] for item in exported}, mod["bindings"])
        mod["bindings"]["lattice.gaussian_sample"] = KERNELS["cbd_sample"]
        with self.assertRaises(ValueError):
            check_gpu.runtime_module(CUDA, mod)

    def test_project_matches_roots_per_modulus(self):
        src = Ring(2, (5, 13), roots=(2, 5))
        same = Ring(2, (13, 5), roots=(5, 2))
        changed = Ring(2, (13, 5), roots=(5, 3))
        for dst, evaluation, symbols in [(same, True, ["modulus_reduce"]),
                                         (changed, False, ["modulus_reduce"]),
                                         (changed, True, ["ntt", "modulus_reduce", "ntt"])]:
            request = plan("modulus_switch", src, destination=dst, evaluation=evaluation)
            self.assertEqual([x.symbol for x in request.launches], [KERNELS[k] for k in symbols])
        with self.assertRaises(ValueError):
            plan("modulus_switch", src, destination=Ring(2, (5, 13), roots=(1, 5)), evaluation=True)

    def test_parameters_are_runtime_data(self):
        a = plan("matrix_mul", Ring(7, (17, 37), 4), rows=2, cols=3, inner=9)
        b = plan("matrix_mul", Ring(1 << 17, (2**64-59,)), rows=5, cols=137, inner=1)
        self.assertEqual(a.launches[0].symbol, b.launches[0].symbol)
        self.assertNotEqual(a.launches[0].params, b.launches[0].params)
        self.assertEqual(b.output_bytes, 5 * 137 * (1 << 17) * 8)
        for degree in ((1 << 31) + 1, (1 << 32) + 3):
            product = plan("matrix_mul", Ring(degree, (17,), 4), form="coefficient")
            self.assertEqual(product.launches[0].params[2], degree)
            self.assertEqual(product.output_bytes, 4 * degree)
        for base, digits in [(3, 15), (1001, 7), (2**43, 4)]:
            r = Ring(9, (257, 2**64-59))
            call = plan("gadget_decompose", r, base=base, digits=digits)
            self.assertEqual(call.output_bytes, r.limbs * digits * r.bytes)


# This deliberately invalid claim is compiled in a temporary directory.
# The sample submission is real. Its one random bit also rules out a
# correct implementation with the empty tape supplied by this controller.
PROBE = """import SigabaNeoStd.GPU.Family
import SigabaNeoStd.Circuit.Examples.FixedSubmission
import SigabaNeoStd.Lattices.GPU.Runtime.Images
open SigabaNeo SigabaNeo.Hardware SigabaNeo.Fixed.Example
namespace Probe

noncomputable def backend : FixedBackend addAndSample := fun κ i => .controller {
  coinBytes := 0
  program := fun x _ => .pure ((demo.data.circuits κ i).run x 0)
}

def images : List Artifact := [Lattices.GPU.Runtime.matrixAddArt]

theorem noHostOnly {Γ Δ : List Fixed.Ty} (s : Fixed.Subcircuit Γ Δ)
    (f : Fixed.Env Γ → Fixed.Env Δ) (x : Fixed.Env Γ) :
    ¬ Device.Correct (.controller ⟨0, fun y _ => .pure (f y)⟩) s images := by
  intro h
  have impossible : 0 < 0 := (h.2 x ByteArray.empty rfl).1
  exact Nat.lt_irrefl 0 impossible

theorem profile (κ : ℕ) (h : κ = 136) (i : Fin addAndSample.count) :
    (demo.data.algorithm κ i).circuit.coins = (demo.data.algorithm 136 i).circuit.coins := by
  subst κ
  rfl

theorem conditional (κ : ℕ) (h : κ = 136) (bad : κ < 136) :
    FixedCorrect demo.data backend images := False.elim (by omega)

axiom forbidden : FixedCorrect demo.data backend images
theorem illicit : FixedCorrect demo.data backend images := forbidden
end Probe
"""


class CompiledSubmission(unittest.TestCase):
    def test_reject_specialization_guard_and_unapproved_axiom(self):
        with tempfile.TemporaryDirectory() as tmp:
            module = Path(tmp) / "GPUAuditProbe.lean"
            module.write_text(PROBE)
            subprocess.run(["lake", "env", "lean", "--root=" + tmp, "-o",
                            module.with_suffix(".olean"), module], cwd=PROJECT, check=True)
            env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ.get("LEAN_PATH", ""))
            args = ["lake", "env", "lean", "--run", "tests/GPU.lean", "--submission",
                    "SigabaNeoStd.Circuit.Examples.FixedSubmission", "SigabaNeo.Fixed.Example.demo",
                    "GPUAuditProbe", "Probe.backend", "Probe.images"]
            for theorem, reason in [("profile", "expected the exact GPU family goal"),
                                    ("conditional", "expected the exact GPU family goal"),
                                    ("illicit", "depends on Probe.forbidden")]:
                with self.subTest(theorem=theorem):
                    result = subprocess.run([*args, "Probe." + theorem], cwd=PROJECT, env=env,
                                            text=True, capture_output=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertNotIn("Verified GPU family", result.stdout)
                    self.assertIn(reason, result.stdout + result.stderr)
