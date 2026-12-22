"""End-to-end integration tests connecting `sigaba verify-opcodes` to `sigaba plan`/`bench`/`run`."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import struct
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HW = ROOT / "hardware-verify"
CLI = ROOT / "bin/sigaba"
HW_BUILT = (HW / ".lake/build/lib/lean/SigabaNeoHardware/Audit.olean").is_file()
REQUIRE_HW = os.environ.get("SIGABA_REQUIRE_HARDWARE_TESTS") == "1"
REQUIRE_GPU = os.environ.get("SIGABA_REQUIRE_GPU_TESTS") == "1"
RUNTIME_BIN = next(
    (
        p
        for p in (
            ROOT / "runtime/target/release/sigaba-runtime",
            ROOT / "runtime/target/debug/sigaba-runtime",
        )
        if p.is_file()
    ),
    None,
)


def _make_package(directory: Path, name: str, deps: dict[str, Path], modules: list[str]) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    shutil.copy(ROOT / "lean-toolchain", directory)
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    lock.update(
        name=name,
        packages=[
            *(
                dict(
                    name=k,
                    type="path",
                    scope="",
                    dir=str(v),
                    inherited=False,
                    configFile="lakefile.toml",
                    manifestFile="lake-manifest.json",
                )
                for k, v in deps.items()
            ),
            *(dict(d, inherited=True) for d in lock["packages"]),
        ],
    )
    (directory / "lake-manifest.json").write_text(json.dumps(lock))
    config = f'name = "{name}"\n'
    for key, path in deps.items():
        config += f'[[require]]\nname = "{key}"\npath = "{path}"\n'
    for module in modules:
        config += f'[[lean_lib]]\nname = "{module}"\n'
    (directory / "lakefile.toml").write_text(config)


def _build_x86_image(code: bytes) -> bytes:
    header = struct.pack("<8s6I", b"SGBX8601", 1, 0, 4096, len(code), 8192, 0)
    return (header.ljust(4096, b"\0") + code).ljust(8192, b"\0")


def _gpu_unavailable_reason(output: str) -> str | None:
    lower = output.lower()
    if "rebuild with --features gpu" in lower:
        return "sigaba-runtime built without GPU feature"
    for marker in (
        "no cuda-capable device",
        "cuda_error_no_device",
        "no device",
        "hip error",
        "gpu 100:",
        "gpu 35:",
        "sigabagpusetdevice(d) failed: 100",
        "sigabagpusetdevice(d) failed: 35",
    ):
        if marker in lower:
            return "no GPU device available"
    return None


@unittest.skipIf(RUNTIME_BIN is None, "sigaba-runtime binary not built")
class HardwareE2E(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="sigaba-hw-e2e-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def _require_hardware_build(self) -> None:
        if not HW_BUILT and not REQUIRE_HW:
            self.skipTest("hardware-verify package not built (run `lake -d hardware-verify build`)")

    def _run_cli(self, args: list[str], expected_code: int) -> dict:
        proc = subprocess.run(
            [str(CLI), *args, "--json"],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
        )
        self.assertEqual(
            proc.returncode,
            expected_code,
            f"cmd={args}\nstdout={proc.stdout}\nstderr={proc.stderr}",
        )
        return json.loads(proc.stdout)

    def test_x86_copy_verify_opcodes_to_cpu_run(self) -> None:
        self._require_hardware_build()
        proj = self.root / "copy-proj"
        _make_package(proj, "CopyProj", {"SigabaNeo": ROOT, "SigabaNeoHardware": HW}, ["Copy"])
        shutil.copy(HW / "tests/Copy.lean", proj / "Copy.lean")

        code = bytes.fromhex("4c 8b 16 4c 8b 1a 41 8a 02 41 88 03 b8 00 00 00 00 c3")
        image = _build_x86_image(code)
        sha = hashlib.sha256(image).hexdigest()
        bin_path = self.root / "copy.bin"
        bin_path.write_bytes(image)
        manifest = self.root / "kernels.json"
        manifest.write_text(
            json.dumps({"copy": {"x86_64": {"path": "copy.bin", "symbol": "copy", "sha256": sha}}})
        )
        audit_path = self.root / "audit.json"

        # 1. Independently audit the x86-64 opcode proof in Bubblewrap and emit audit-record.json
        audit_res = self._run_cli(
            [
                "verify-opcodes",
                "--project",
                str(proj),
                "--module",
                "Copy",
                "--cert",
                "CopyByte.cert",
                "--manifest",
                str(manifest),
                "--scope",
                "opcodes_profile",
                "--emit-audit-record",
                str(audit_path),
            ],
            0,
        )
        self.assertEqual(audit_res["verdict"], "verified")
        self.assertTrue(audit_path.is_file())

        # 2. Execute the verified image through `sigaba run --backend cpu --audit-record`
        graph = {
            "format_version": 1,
            "abi_version": 1,
            "name": "e2e_copy_byte",
            "buffers": [
                {"id": 0, "element_bytes": 1, "align": 8},
                {"id": 1, "element_bytes": 1, "align": 8},
            ],
            "inputs": [{"name": "x", "buffer": 0}],
            "outputs": [{"name": "y", "buffer": 1}],
            "root": {
                "Call": {
                    "op_id": "copy",
                    "artifacts": {"x86_64": {"sha256": sha, "symbol": "copy"}},
                    "inputs": [{"buffer": 0, "byte_offset": {"Const": 0}, "byte_len": {"Const": 1}}],
                    "outputs": [{"buffer": 1, "byte_offset": {"Const": 0}, "byte_len": {"Const": 1}}],
                }
            },
        }
        graph_path = self.root / "graph.json"
        graph_path.write_text(json.dumps(graph))
        in_dir = self.root / "in"
        out_dir = self.root / "out"
        in_dir.mkdir()
        (in_dir / "x").write_bytes(bytes([42]))

        run_res = self._run_cli(
            [
                "run",
                "--graph",
                str(graph_path),
                "--kernels",
                str(manifest),
                "--audit-record",
                str(audit_path),
                "--inputs",
                str(in_dir),
                "--outputs",
                str(out_dir),
                "--backend",
                "cpu",
            ],
            0,
        )
        self.assertTrue(run_res["ok"])
        self.assertTrue(run_res["audited"])
        self.assertEqual((out_dir / "y").read_bytes(), bytes([42]))

        # 3. Reject tampered SigabaX86Image bytes at load time
        tampered = bytearray(image)
        tampered[4096] ^= 0x01
        bin_path.write_bytes(bytes(tampered))
        err_tamper = self._run_cli(
            [
                "run",
                "--graph",
                str(graph_path),
                "--kernels",
                str(manifest),
                "--audit-record",
                str(audit_path),
                "--inputs",
                str(in_dir),
                "--outputs",
                str(out_dir),
                "--backend",
                "cpu",
            ],
            2,
        )
        self.assertFalse(err_tamper.get("ok", True))
        bin_path.write_bytes(image)

        # 4. Reject unaudited in_place alias at plan time
        inplace_graph = json.loads(json.dumps(graph))
        inplace_graph["buffers"] = [{"id": 0, "element_bytes": 1, "align": 8}]
        inplace_graph["outputs"] = [{"name": "y", "buffer": 0}]
        inplace_graph["root"]["Call"]["outputs"][0]["buffer"] = 0
        inplace_graph["root"]["Call"]["in_place"] = [[0, 0]]
        inplace_path = self.root / "inplace.json"
        inplace_path.write_text(json.dumps(inplace_graph))
        self._run_cli(
            [
                "run",
                "--graph",
                str(inplace_path),
                "--kernels",
                str(manifest),
                "--audit-record",
                str(audit_path),
                "--inputs",
                str(in_dir),
                "--outputs",
                str(out_dir),
                "--backend",
                "cpu",
            ],
            2,
        )

        # 5. Reject opcodes_symbolic audit record
        sym_audit = self.root / "sym-audit.json"
        self._run_cli(
            [
                "verify-opcodes",
                "--project",
                str(proj),
                "--module",
                "Copy",
                "--cert",
                "CopyByte.cert",
                "--manifest",
                str(manifest),
                "--scope",
                "opcodes_symbolic",
                "--emit-audit-record",
                str(sym_audit),
            ],
            0,
        )
        self._run_cli(
            [
                "run",
                "--graph",
                str(graph_path),
                "--kernels",
                str(manifest),
                "--audit-record",
                str(sym_audit),
                "--inputs",
                str(in_dir),
                "--outputs",
                str(out_dir),
                "--backend",
                "cpu",
            ],
            2,
        )

    def test_x86_coin_verify_opcodes_to_cpu_run(self) -> None:
        self._require_hardware_build()
        proj = self.root / "coin-proj"
        _make_package(proj, "CoinProj", {"SigabaNeo": ROOT, "SigabaNeoHardware": HW}, ["Coin"])
        shutil.copy(HW / "tests/Coin.lean", proj / "Coin.lean")

        code = bytes.fromhex("41 0f b6 00 b8 00 00 00 00 c3")
        image = _build_x86_image(code)
        sha = hashlib.sha256(image).hexdigest()
        (self.root / "coin.bin").write_bytes(image)
        manifest = self.root / "kernels.json"
        manifest.write_text(
            json.dumps({"sample": {"x86_64": {"path": "coin.bin", "symbol": "sample", "sha256": sha}}})
        )
        audit_path = self.root / "coin-audit.json"

        self._run_cli(
            [
                "verify-opcodes",
                "--project",
                str(proj),
                "--module",
                "Coin",
                "--cert",
                "Coin.concrete",
                "--manifest",
                str(manifest),
                "--scope",
                "opcodes_profile",
                "--emit-audit-record",
                str(audit_path),
            ],
            0,
        )

        graph = {
            "format_version": 1,
            "abi_version": 1,
            "name": "e2e_coin_sample",
            "buffers": [],
            "inputs": [],
            "outputs": [],
            "root": {
                "Call": {
                    "op_id": "sample",
                    "artifacts": {"x86_64": {"sha256": sha, "symbol": "sample"}},
                    "coin_bytes": {"Const": 1},
                }
            },
        }
        graph_path = self.root / "coin-graph.json"
        graph_path.write_text(json.dumps(graph))
        coins_path = self.root / "coins.bin"
        coins_path.write_bytes(bytes([0x5A]))
        in_dir = self.root / "in"
        out_dir = self.root / "out"
        in_dir.mkdir()

        run_res = self._run_cli(
            [
                "run",
                "--graph",
                str(graph_path),
                "--kernels",
                str(manifest),
                "--audit-record",
                str(audit_path),
                "--inputs",
                str(in_dir),
                "--outputs",
                str(out_dir),
                "--coins-file",
                str(coins_path),
                "--backend",
                "cpu",
            ],
            0,
        )
        self.assertTrue(run_res["ok"])
        self.assertTrue(run_res["audited"])

    def test_audited_ptx_plan_bench_run(self) -> None:
        self._require_hardware_build()
        project = self.root / "candidate"
        _make_package(project, "Candidate", {"SigabaNeo": ROOT, "SigabaNeoHardware": HW},
                      ["PtxFixtures"])
        shutil.copy(HW / "tests/PtxFixtures.lean", project)
        kernel = self.root / "zero.ptx"
        shutil.copy(HW / "tests/zero.ptx", kernel)
        sha = hashlib.sha256(kernel.read_bytes()).hexdigest()
        artifact = dict(symbol="zero", path=kernel.name, sha256=sha)
        manifest = self.root / "kernels.json"
        manifest.write_text(json.dumps({op: {"ptx": artifact} for op in ("zero", "sample")}))
        audit = self.root / "audit-record.json"
        result = self._run_cli([
            "verify-opcodes", "--project", str(project), "--module", "PtxFixtures",
            "--cert", "PtxFixtures.cert", "--manifest", str(manifest),
            "--scope", "opcodes_profile", "--emit-audit-record", str(audit),
        ], 0)
        self.assertEqual(result["verdict"], "verified")
        record = json.loads(audit.read_text())
        self.assertEqual(record["auditDigest"], result["auditDigest"])
        self.assertEqual([p["kind"] for p in record["opcodes"][0]["authorizedProfiles"]],
                         ["exact", "tile_range"])

        one, zero = {"Const": 1}, {"Const": 0}
        start = {"Affine": dict(axis_var=0, base=0, start_coeff=1, len_coeff=0)}
        length = {"Affine": dict(axis_var=0, base=0, start_coeff=0, len_coeff=1)}

        def call(offset, size):
            launch = dict(grid=[size, one, one], block=[one] * 3,
                          shared_bytes=zero, cooperative=False)
            return {"Call": dict(op_id="zero", scalar_params=[offset, size], inputs=[], outputs=[],
                                 artifacts={"ptx": dict(symbol="zero", sha256=sha,
                                                        ptx_launch=launch)})}

        tiles = {"TileParallel": dict(total=7, axis_var=0, min_tile=1, max_tile=4,
                                      body=call(start, length))}
        graph = self.root / "graph.json"
        graph.write_text(json.dumps(dict(format_version=1, abi_version=1, name="returns",
            buffers=[], inputs=[], outputs=[], root={"Seq": {"nodes": [call(zero, one), tiles]}})))
        common = ["--graph", str(graph), "--kernels", str(manifest), "--audit-record", str(audit)]
        plan = self.root / "plan.json"
        plan_proc = subprocess.run(
            [str(CLI), "plan", *common, "--out", str(plan), "--profile-nodes", "--json"],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
        )
        if plan_proc.returncode != 0 and not REQUIRE_GPU:
            reason = _gpu_unavailable_reason(plan_proc.stdout + plan_proc.stderr)
            if reason:
                self.skipTest(reason)
        self.assertEqual(plan_proc.returncode, 0, plan_proc.stdout + plan_proc.stderr)
        planned = json.loads(plan_proc.stdout)
        bench = self._run_cli(["bench", *common], 0)
        self.addCleanup(Path(bench["profileHtmlPath"]).unlink, missing_ok=True)
        inputs = self.root / "inputs"
        inputs.mkdir()
        run = ["run", *common, "--inputs", str(inputs), "--outputs", str(self.root / "outputs"),
               "--plan", str(plan)]
        ran = self._run_cli(run, 0)
        for response in (planned, bench, ran):
            self.assertTrue(response["ok"])
            self.assertTrue(response["audited"])
        kernel.write_bytes(kernel.read_bytes() + b"\n")
        rejected = self._run_cli(run, 2)
        self.assertFalse(rejected["ok"])

    def test_gpu_plan_bench_and_run_cli(self) -> None:
        ptx_src = (
            ".version 7.0\n"
            ".target sm_80\n"
            ".address_size 64\n"
            ".visible .entry add1(\n"
            "  .param .u64 p, .param .u64 i, .param .u64 o,\n"
            "  .param .u64 s, .param .u64 c, .param .u64 t\n"
            ") {\n"
            "  .reg .u64 %rd<7>; .reg .u32 %r<2>;\n"
            "  ld.param.u64 %rd0, [i];\n"
            "  ld.param.u64 %rd1, [o];\n"
            "  ld.param.u64 %rd2, [t];\n"
            "  ld.global.u64 %rd3, [%rd0];\n"
            "  ld.global.u64 %rd4, [%rd1];\n"
            "  ld.global.u8 %r0, [%rd3];\n"
            "  add.u32 %r0, %r0, 1;\n"
            "  st.global.u8 [%rd4], %r0;\n"
            "  st.global.u32 [%rd2], 0;\n"
            "  ret;\n"
            "}\n"
        ).encode()
        sha = hashlib.sha256(ptx_src).hexdigest()
        (self.root / "add1.ptx").write_bytes(ptx_src)
        manifest = self.root / "gpu-kernels.json"
        manifest.write_text(
            json.dumps({"add1": {"ptx": {"path": "add1.ptx", "symbol": "add1", "sha256": sha}}})
        )
        graph = {
            "format_version": 1,
            "abi_version": 1,
            "name": "e2e_gpu_add1",
            "buffers": [
                {"id": 0, "element_bytes": 1, "align": 8, "family_count": 3},
                {"id": 1, "element_bytes": 1, "align": 8, "family_count": 3},
            ],
            "inputs": [{"name": "x", "buffer": 0}],
            "outputs": [{"name": "y", "buffer": 1}],
            "root": {
                "Parallel": {
                    "count": 3,
                    "loop_var": 0,
                    "body": {
                        "Call": {
                            "op_id": "add1",
                            "artifacts": {
                                "ptx": {
                                    "sha256": sha,
                                    "symbol": "add1",
                                    "ptx_launch": {
                                        "grid": [{"Const": 1}, {"Const": 1}, {"Const": 1}],
                                        "block": [{"Const": 1}, {"Const": 1}, {"Const": 1}],
                                        "shared_bytes": {"Const": 0},
                                        "cooperative": False,
                                    },
                                }
                            },
                            "inputs": [
                                {
                                    "buffer": 0,
                                    "byte_offset": {"Const": 0},
                                    "byte_len": {"Const": 1},
                                    "family_index": {"LoopVar": {"loop_var": 0, "scale": 1, "offset": 0}},
                                }
                            ],
                            "outputs": [
                                {
                                    "buffer": 1,
                                    "byte_offset": {"Const": 0},
                                    "byte_len": {"Const": 1},
                                    "family_index": {"LoopVar": {"loop_var": 0, "scale": 1, "offset": 0}},
                                }
                            ],
                        }
                    },
                }
            },
        }
        graph_path = self.root / "gpu-graph.json"
        graph_path.write_text(json.dumps(graph))
        plan_path = self.root / "frozen-plan.json"

        proc = subprocess.run(
            [
                str(CLI),
                "plan",
                "--graph",
                str(graph_path),
                "--kernels",
                str(manifest),
                "--allow-unaudited",
                "--out",
                str(plan_path),
                "--profile-nodes",
                "--json",
            ],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
        )
        if proc.returncode != 0 and not REQUIRE_GPU:
            reason = _gpu_unavailable_reason(proc.stdout + proc.stderr)
            if reason:
                self.skipTest(reason)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        planned = json.loads(proc.stdout)
        self.assertTrue(planned["ok"])
        self.assertFalse(planned["audited"])
        self.assertEqual(planned["selectedW"], 3)
        self.assertTrue(Path(planned["profileHtmlPath"]).is_file())

        bench = self._run_cli(
            [
                "bench",
                "--graph",
                str(graph_path),
                "--kernels",
                str(manifest),
                "--allow-unaudited",
            ],
            0,
        )
        self.assertIn("predictedSeconds", bench)
        self.assertIn("ioPredictedSeconds", bench)
        self.assertTrue(Path(bench["profileHtmlPath"]).is_file())
        if os.path.exists(bench["profileHtmlPath"]):
            os.unlink(bench["profileHtmlPath"])

        in_dir = self.root / "gpu-in"
        out_dir = self.root / "gpu-out"
        in_dir.mkdir()
        (in_dir / "x").write_bytes(bytes([10, 20, 30]))

        ran = self._run_cli(
            [
                "run",
                "--graph",
                str(graph_path),
                "--kernels",
                str(manifest),
                "--allow-unaudited",
                "--plan",
                str(plan_path),
                "--inputs",
                str(in_dir),
                "--outputs",
                str(out_dir),
                "--backend",
                "gpu",
            ],
            0,
        )
        self.assertTrue(ran["ok"])
        self.assertFalse(ran["audited"])
        self.assertEqual((out_dir / "y").read_bytes(), bytes([11, 21, 31]))


if __name__ == "__main__":
    unittest.main()
