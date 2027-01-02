"""CUDA driver for exported runtime plans and for guarded certificate tests."""

import ctypes as ct
import hashlib
import json
import secrets
import struct
import subprocess
import tempfile
from contextlib import ExitStack, contextmanager
from pathlib import Path

from gpu_runtime import BLOCK, KERNELS, U64 as U64_MODULUS, Ring, export_manifest, extract_entry, plan

ROOT = Path(__file__).resolve().parent

CANARY = b"\xa7" * 64
U64 = ct.c_uint64
PTR = ct.c_void_p
SIZE = ct.c_size_t


def words(xs):
    return struct.pack(f"<{len(xs)}Q", *xs)


class KernelStatus(RuntimeError):
    """An operation failed. Callers must discard every output of the plan."""

    def __init__(self, name, status):
        super().__init__(f"{name} returned device status {status}")
        self.status = status


class Buffers:
    """Guard each view separately, including empty views and the descriptor arrays."""

    def __init__(self):
        self.data = bytearray()
        self.fixups = []
        self.mutable = []
        self.statuses = []

    def put(self, data, writable=False):
        self.data.extend(bytes(-len(self.data) % 8))
        self.data.extend(CANARY)
        offset = len(self.data)
        self.data.extend(data)
        self.data.extend(CANARY)
        if writable:
            self.mutable.append((offset, len(data)))
        return offset

    def table(self, views):
        at = self.put(bytes(16 * len(views)))
        self.fixups.append((at, views))
        return at

    def append(self, launch, src, coins):
        dst = self.put(b"\x5b" * launch.output_bytes, True), launch.output_bytes
        err = self.put(bytes(4))
        self.statuses.append(err)
        row = (self.put(words(launch.params)), self.table(src), self.table([dst]),
               self.put(b"\x5b" * launch.scratch_bytes, True), self.put(coins), err)
        return row, dst

    def encode(self, base):
        for start, views in self.fixups:
            for i, (offset, size) in enumerate(views):
                struct.pack_into("<QQ", self.data, start + 16*i, base + offset, size)
        return self.data

    def verify(self, name, raw, output):
        failure = 0
        for at in self.statuses:
            status, = struct.unpack_from("<I", raw, at)
            failure = failure or status
            struct.pack_into("<I", self.data, at, status)
        for at, size in self.mutable:
            self.data[at:at+size] = raw[at:at+size]
        if self.data != raw:
            i = next(i for i, (x, y) in enumerate(zip(raw, self.data, strict=True)) if x != y)
            raise AssertionError(f"{name}, byte {i} of guarded batch, got {raw[i]}, expected {self.data[i]}")
        if failure:
            raise KernelStatus(name, failure)
        # Keep only the final result. It must outlive this pinned slab.
        at, size = output
        return bytes(raw[at:at+size])


def argv(args):
    return (PTR * len(args))(*(ct.addressof(a) for a in args))


class Driver:
    def __init__(self, root=ROOT, *, device_id=0):
        self.lib = ct.CDLL("libcuda.so.1")
        self.call("cuInit", 0)
        device = ct.c_int()
        self.call("cuDeviceGet", ct.byref(device), device_id)
        name = ct.create_string_buffer(256)
        version = ct.c_int()
        self.call("cuDeviceGetName", name, len(name), device)
        self.call("cuDriverGetVersion", ct.byref(version))
        major, minor = ct.c_int(), ct.c_int()
        self.call("cuDeviceGetAttribute", ct.byref(major), 75, device)
        self.call("cuDeviceGetAttribute", ct.byref(minor), 76, device)
        self.arch = f"sm_{major.value}{minor.value}"
        print(f"{name.value.decode()}, {self.arch}, CUDA driver API {version.value}")
        self.modules = {}
        self.functions = {}
        self.symbols = {}
        self.count = self.submissions = self.readbacks = 0
        if (root / "catalog.json").exists():
            from check_gpu import read_catalog, runtime_module
            runtime = read_catalog(root)["runtime"]
            data = runtime_module(root, runtime)
            for symbol in runtime["bindings"].values():
                self.symbols[symbol] = ("Runtime", data)
        else:
            exported = json.loads((root / "kernels.json").read_text())
            data = (root / "ptx/runtime.ptx").read_bytes()
            if exported != export_manifest(hashlib.sha256(data).hexdigest()):
                raise ValueError("runtime manifest, PTX and planner disagree")
            for entry in exported["opcodes"]:
                self.symbols[entry["symbol"]] = ("Runtime", data)

        self.capacity = 0
        self.host, self.base = PTR(), None
        self.stream, self.ready = PTR(), PTR()
        self.device, self.ctx = device, PTR()
        self.call("cuDevicePrimaryCtxRetain", ct.byref(self.ctx), device)
        try:
            with self.context(), ExitStack() as resources:
                self.call("cuStreamCreate", ct.byref(self.stream), 1)  # CU_STREAM_NON_BLOCKING
                resources.callback(self.call, "cuStreamDestroy_v2", self.stream)
                self.call("cuEventCreate", ct.byref(self.ready), 2)  # CU_EVENT_DISABLE_TIMING
                resources.callback(self.call, "cuEventDestroy_v2", self.ready)
                self.buffers = resources.enter_context(ExitStack())
                self.resources = resources.pop_all()
        except BaseException:
            self.call("cuDevicePrimaryCtxRelease_v2", device)
            raise

    @contextmanager
    def context(self):
        """Scope raw driver calls to this device and restore the caller's context."""
        if not self.ctx:
            raise RuntimeError("CUDA driver is closed")
        self.call("cuCtxPushCurrent_v2", self.ctx)
        try:
            yield
        finally:
            self.call("cuCtxPopCurrent_v2", ct.byref(PTR()))

    def call(self, name, *args):
        err = getattr(self.lib, name)(*args)
        if err:
            desc = ct.c_char_p()
            self.lib.cuGetErrorString(err, ct.byref(desc))
            raise RuntimeError(f"{name} failed with {err} {desc.value!r}")

    def close(self):
        if not self.ctx:
            return
        try:
            with self.context():
                self.resources.close()
        finally:
            self.ctx = None
            self.call("cuDevicePrimaryCtxRelease_v2", self.device)

    def _reserve(self, size):
        if size <= self.capacity:
            return
        self.buffers.close()
        self.capacity = 0
        capacity = 1 << (size - 1).bit_length()
        self.call("cuMemAllocHost_v2", ct.byref(self.host), SIZE(capacity))
        self.buffers.callback(self.call, "cuMemFreeHost", self.host)
        self.staging = memoryview((ct.c_uint8 * capacity).from_address(self.host.value)).cast("B")
        self.buffers.callback(self.staging.release)
        self.base = None
        self.capacity = capacity

    def _function(self, name, standalone=False):
        key = (name, standalone)
        if key in self.functions:
            return self.functions[key]
        mod, ptx = self.symbols[name]
        if standalone:
            mod = name
            ptx = extract_entry(ptx, name)
        if mod not in self.modules:
            # Drivers supporting only PTX 9.0 cannot JIT CUDA 13.1's 9.1 header.
            # Assemble precisely the same text as the Lean decoder, without rewriting it.
            if b".version 9.1" in ptx:
                with tempfile.TemporaryDirectory() as tmp:
                    path = Path(tmp) / "kernel.ptx"
                    path.write_bytes(ptx)
                    cubin = path.with_suffix(".cubin")
                    subprocess.run(["ptxas", "-arch=" + self.arch, path, "-o", cubin], check=True)
                    ptx = cubin.read_bytes()
            handle = PTR()
            self.call("cuModuleLoadData", ct.byref(handle), ct.c_char_p(ptx))
            self.resources.callback(self.call, "cuModuleUnload", handle)
            self.modules[mod] = handle
        result = PTR()
        self.call("cuModuleGetFunction", ct.byref(result), self.modules[mod], name.encode())
        self.functions[key] = result
        return result

    def _readback(self):
        self.call("cuEventRecord", self.ready, self.stream)
        self.call("cuEventSynchronize", self.ready)
        self.readbacks += 1

    def _submit(self, name, buffers, calls, output):
        """Run the dependent phases in order on the transfer stream."""
        n = len(buffers.data)
        self._reserve(n)
        if self.base is None:
            ptr = U64()
            self.call("cuMemAllocAsync", ct.byref(ptr), SIZE(self.capacity), self.stream)
            self.buffers.callback(self.call, "cuMemFreeAsync", ptr, self.stream)
            self.base = ptr
        base = self.base.value
        self.staging[:n] = buffers.encode(base)
        self.call("cuMemcpyHtoDAsync_v2", self.base, self.host, SIZE(n), self.stream)
        try:
            for func, grid, row in calls:
                args = [U64(base + offset) for offset in row]
                self.call("cuLaunchKernel", func, grid, 1, 1, BLOCK, 1, 1, 0,
                          self.stream, argv(args), None)
            self.call("cuMemcpyDtoHAsync_v2", self.host, self.base, SIZE(n), self.stream)
        finally:
            self._readback()
        self.submissions += len(calls)
        self.count += len(calls)
        return buffers.verify(name, self.staging[:n], output)

    def enqueue(self, binding, *, stream=None):
        """Launch on resident device buffers. The caller uploads immutable
        metadata before the first call and checks status after completion.
        No allocation, host transfer or wait occurs here.
        """
        with self.context():
            stream = self.stream if stream is None else PTR(stream)
            functions = [self._function(symbol) for symbol, _, _ in binding.launches]
            self.call("cuMemsetD32Async", U64(binding.status_address), 0, SIZE(1), stream)
            for func, (_, grid, row) in zip(functions, binding.launches):
                args = [U64(addr) for addr in row]
                self.call("cuLaunchKernel", func, grid, 1, 1, BLOCK, 1, 1, 0, stream, argv(args), None)
                self.count += 1
                self.submissions += 1

    def sample(self, op, ring, *, random_bytes=secrets.token_bytes, **options):
        """Grow each lane's tape on exhaustion, keeping every sampled prefix.

        Use independent uniform bytes. Replacing a short tape with fresh bytes
        would condition the output on completing within the shorter budget.
        """
        name = op.removeprefix("lattice.")
        if name == "gaussian_sample":
            options.setdefault("words", 16)
            options.setdefault("trials", 16)
        elif name in ("uniform_residue_sample", "rns_uniform_sample", "uniform_interval_sample"):
            options.setdefault("trials", 8)
        tape = b""
        stride = 0
        while True:
            draw = plan(name, ring, **options)
            if not draw.coin_bytes or draw.input_bytes:
                raise ValueError("expected a sampling operation")
            extra = random_bytes(draw.coin_bytes - len(tape))
            if not isinstance(extra, bytes) or len(extra) != draw.coin_bytes - len(tape):
                raise ValueError("random source returned the wrong byte count")
            if tape:
                tape = b"".join(tape[i:i+stride] + extra[i:i+stride]
                                for i in range(0, len(tape), stride))
            else:
                tape = extra
            try:
                return self.execute(draw, coins=tape)
            except KernelStatus as err:
                if err.status != 1 or "trials" not in options:
                    raise
                stride = 8 * options.get("words", options["trials"])
                if "words" in options:
                    options["words"] *= 2
                options["trials"] *= 2

    def execute(self, plan, inputs=(), *, coins=b"", standalone=False):
        """One upload and readback. Intermediates stay on the same CUDA stream."""
        if tuple(map(len, inputs)) != plan.input_bytes or len(coins) != plan.coin_bytes:
            raise ValueError(f"{plan.op} needs input bytes {plan.input_bytes}, "
                             f"coin bytes {plan.coin_bytes}")
        if not all(isinstance(v, bytes) for v in (*inputs, coins)):
            raise TypeError("runtime inputs and coins must be byte strings")
        buffers = Buffers()
        external = [(buffers.put(v), len(v)) for v in inputs]
        calls, results = [], []
        with self.context():
            for i, launch in enumerate(plan.launches):
                src = [external[-j-1] if j < 0 else results[j] for j in launch.inputs]
                row, dst = buffers.append(launch, src, coins if i == 0 else b"")
                calls.append((self._function(launch.symbol, standalone=standalone), launch.grid, row))
                results.append(dst)
            return self._submit(plan.op, buffers, calls, results[-1])


def _read(stream, size):
    data = stream.read(size)
    if len(data) != size:
        raise EOFError("truncated GPU request")
    return data


def serve(gpu, source, sink):
    """Execute the exact isolated entries of a Lean runtime service.

    Register images once per process. Reconstruct and cross-check a plan
    before accepting the operand bytes. The stream never supplies code to
    the driver, a device pointer or an unchecked launch dimension.
    """
    ops = {KERNELS[op]: op for op in
           ("widen_add", "bit_count", "wide_lt", "window_dot", "select")}
    registered = set()
    for line in source:
        if line == b"end\n":
            return
        kind, symbol, *fields = line.decode("ascii").split()
        op = ops[symbol]
        if kind == "image":
            size, = map(int, fields)
            expected = extract_entry(gpu.symbols[symbol][1], symbol)
            if symbol in registered or size != len(expected) or _read(source, size) != expected:
                raise ValueError(f"unexpected PTX for {symbol}")
            registered.add(symbol)
            sink.write(b"ok\n")
        elif kind == "run" and symbol in registered:
            grid, block, out, arity, *args = map(int, fields)
            sizes, params = tuple(args[:arity]), tuple(args[arity:])
            rows, cols, terms = params[:3]
            opts = {"flags": rows*cols} if op == "select" else {}
            request = plan(op, Ring(terms, (U64_MODULUS,)), rows=rows, cols=cols, **opts)
            call, = request.launches
            if (sizes, params, grid, block, out) != (
                    request.input_bytes, call.params, call.grid, BLOCK, call.output_bytes):
                raise ValueError(f"inconsistent ABI for {symbol}")
            inputs = [_read(source, size) for size in sizes]
            reply = gpu.execute(request, inputs, standalone=True)
            if len(reply) != out:
                raise ValueError("incorrect GPU reply length")
            sink.write(reply)
        else:
            raise ValueError("unknown request or unregistered GPU image")
        sink.flush()
    raise EOFError("GPU session closed without an end marker")


if __name__ == "__main__":
    import sys
    from contextlib import redirect_stdout

    if len(sys.argv) != 3 or sys.argv[1] != "--serve":
        raise SystemExit("usage: gpu_driver.py --serve DEVICE")
    with redirect_stdout(sys.stderr):
        driver = Driver(device_id=int(sys.argv[2]))
    try:
        serve(driver, sys.stdin.buffer, sys.stdout.buffer)
    finally:
        driver.close()
