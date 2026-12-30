"""CUDA test driver for the same PTX images as the Lean certificates."""

import ctypes as ct
import struct
import subprocess
import tempfile
from contextlib import ExitStack
from itertools import islice
from pathlib import Path

from check_gpu import ROOT, extract_entry, lean_module, read_catalog

MASK = (1 << 64) - 1
CANARY = b"\xa7" * 64
U64 = ct.c_uint64
PTR = ct.c_void_p
SIZE = ct.c_size_t


def words(xs):
    return struct.pack(f"<{len(xs)}Q", *xs)


class KernelNode(ct.Structure):
    """CUDA_KERNEL_NODE_PARAMS_v1 for the unversioned cuGraphAddKernelNode."""

    _fields_ = [
        ("func", PTR),
        ("grid", ct.c_uint * 3),
        ("block", ct.c_uint * 3),
        ("shared", ct.c_uint),
        ("params", ct.POINTER(PTR)),
        ("extra", ct.POINTER(PTR)),
    ]


class Buffers:
    """Guard each view separately, including empty views and the descriptor arrays."""

    def __init__(self):
        self.data = bytearray()
        self.fixups = []
        self.mutable = []
        self.statuses = []
        self.results = []

    def put(self, data, writable=False):
        self.data.extend(bytes(-len(self.data) % 8))
        self.data.extend(CANARY)
        offset = len(self.data)
        self.data.extend(data)
        self.data.extend(CANARY)
        if writable:
            self.mutable.append((offset, len(data)))
        return offset

    def views(self, items, writable=False):
        offsets = []
        for item in items:
            data = item if isinstance(item, bytes) else words(item)
            offsets.append((self.put(data, writable), len(data)))
        return offsets

    def table(self, views):
        at = self.put(bytes(16 * len(views)))
        self.fixups.append((at, views))
        return at

    def append(self, inputs, sizes, coins, *, params=(), clear=False, scratch=0,
               initial_status=0, status=0, native=None, shared=()):
        src = self.views(inputs)
        src.extend(shared)
        dst = self.views(((b"\0" if clear else b"\x5b") * n for n in sizes), True)
        self.results.append(dst)
        if native:
            return tuple(i for i, _ in src), tuple(i for i, _ in dst)
        err = self.put(struct.pack("<I", initial_status))
        self.statuses.append((err, status))
        return (self.put(words(params)), self.table(src), self.table(dst),
                self.put(b"\x5b" * scratch, True), self.put(coins), err)

    def encode(self, base):
        for start, views in self.fixups:
            for i, (offset, size) in enumerate(views):
                struct.pack_into("<QQ", self.data, start + 16*i, base + offset, size)
        return self.data

    def verify(self, name, raw):
        for at, status in self.statuses:
            struct.pack_into("<I", self.data, at, status)
        for at, size in self.mutable:
            self.data[at:at+size] = raw[at:at+size]
        if self.data != raw:
            i = next(i for i, (x, y) in enumerate(zip(raw, self.data, strict=True)) if x != y)
            raise AssertionError(f"{name}, byte {i} of guarded batch, got {raw[i]}, expected {self.data[i]}")
        # Results outlive this submission and must not alias the pinned slab.
        return [tuple(bytes(raw[at:at+size]) for at, size in outputs) for outputs in self.results]


def argv(args):
    return (PTR * len(args))(*(ct.addressof(a) for a in args))


class Driver:
    def __init__(self, root=ROOT):
        self.lib = ct.CDLL("libcuda.so.1")
        self.call("cuInit", 0)
        device = ct.c_int()
        self.call("cuDeviceGet", ct.byref(device), 0)
        name = ct.create_string_buffer(256)
        version = ct.c_int()
        self.call("cuDeviceGetName", name, len(name), device)
        self.call("cuDriverGetVersion", ct.byref(version))
        major, minor = ct.c_int(), ct.c_int()
        self.call("cuDeviceGetAttribute", ct.byref(major), 75, device)
        self.call("cuDeviceGetAttribute", ct.byref(minor), 76, device)
        self.sms = ct.c_int()
        self.call("cuDeviceGetAttribute", ct.byref(self.sms), 16, device)
        self.arch = f"sm_{major.value}{minor.value}"
        print(f"{name.value.decode()}, {self.arch}, CUDA driver API {version.value}")
        self.modules = {}
        self.functions = {}
        self.symbols = {}
        self.count = self.submissions = self.readbacks = 0
        for mod in read_catalog(root)["modules"]:
            ptx = lean_module(mod, root)
            for item in mod["entries"]:
                self.symbols[item["symbol"]] = (mod["artifact"], ptx)

        self.graph_key = None
        self.graph = PTR()
        self.capacity = 0
        self.host, self.base = PTR(), None
        self.stream, self.ready = PTR(), PTR()
        with ExitStack() as resources:
            ctx = PTR()
            self.call("cuDevicePrimaryCtxRetain", ct.byref(ctx), device)
            resources.callback(self.call, "cuDevicePrimaryCtxRelease_v2", device)
            self.call("cuCtxPushCurrent_v2", ctx)
            resources.callback(self.call, "cuCtxPopCurrent_v2", ct.byref(PTR()))
            self.call("cuStreamCreate", ct.byref(self.stream), 1)  # CU_STREAM_NON_BLOCKING
            resources.callback(self.call, "cuStreamDestroy_v2", self.stream)
            self.call("cuEventCreate", ct.byref(self.ready), 2)  # CU_EVENT_DISABLE_TIMING
            resources.callback(self.call, "cuEventDestroy_v2", self.ready)
            self.buffers = resources.enter_context(ExitStack())
            self.resources = resources.pop_all()

    def call(self, name, *args):
        err = getattr(self.lib, name)(*args)
        if err:
            desc = ct.c_char_p()
            self.lib.cuGetErrorString(err, ct.byref(desc))
            raise RuntimeError(f"{name} failed with {err} {desc.value!r}")

    def close(self):
        try:
            self._discard_graph()
        finally:
            self.resources.close()

    def reserve(self, size):
        if size <= self.capacity:
            return
        self._discard_graph()
        self.buffers.close()
        self.capacity = 0
        capacity = 1 << (size - 1).bit_length()
        self.call("cuMemAllocHost_v2", ct.byref(self.host), SIZE(capacity))
        self.buffers.callback(self.call, "cuMemFreeHost", self.host)
        self.staging = memoryview((ct.c_uint8 * capacity).from_address(self.host.value)).cast("B")
        self.buffers.callback(self.staging.release)
        self.base = None
        self.capacity = capacity

    def function(self, name, standalone=False):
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

    def _discard_graph(self):
        if self.graph_key is not None:
            self.call("cuGraphExecDestroy", self.graph)
            self.graph_key = None

    def _batch_graph(self, calls, shape, block, shared, n):
        # Stream capture owns the whole device lifetime. All nodes depend
        # on the upload. The download in turn depends on every writer.
        key = (tuple((func.value, row) for func, row in calls), shape, block, shared, n)
        if self.graph_key == key:
            return self.graph_base
        self._discard_graph()
        graph, base = PTR(), U64()
        self.call("cuStreamBeginCapture_v2", self.stream, 1)  # Thread-local capture
        try:
            self.call("cuMemAllocAsync", ct.byref(base), SIZE(n), self.stream)
            self.call("cuMemcpyHtoDAsync_v2", base, self.host, SIZE(n), self.stream)
            deps, count, status = PTR(), SIZE(), ct.c_int()
            self.call("cuStreamGetCaptureInfo_v2", self.stream, ct.byref(status), None,
                      ct.byref(graph), ct.byref(deps), ct.byref(count))
            if status.value != 1 or count.value == 0:
                raise RuntimeError("no captured upload")
            leaves = (PTR * len(calls))()
            for i, (func, row) in enumerate(calls):
                args = [U64(base.value + at) for at in row]
                node = KernelNode(func, shape, (block, 1, 1), shared, argv(args), None)
                self.call("cuGraphAddKernelNode", ct.byref(leaves, i*ct.sizeof(PTR)),
                          graph, deps, count, ct.byref(node))
            self.call("cuStreamUpdateCaptureDependencies", self.stream, leaves, SIZE(len(leaves)), 1)
            self.call("cuMemcpyDtoHAsync_v2", self.host, base, SIZE(n), self.stream)
            self.call("cuMemFreeAsync", base, self.stream)
        except BaseException:
            partial = PTR()
            if self.lib.cuStreamEndCapture(self.stream, ct.byref(partial)) == 0 and partial:
                self.call("cuGraphDestroy", partial)
            raise
        self.call("cuStreamEndCapture", self.stream, ct.byref(graph))
        try:
            self.call("cuGraphInstantiateWithFlags", ct.byref(self.graph), graph, U64(0))
            self.graph_base = base.value
            self.graph_key = key
        finally:
            self.call("cuGraphDestroy", graph)
        return self.graph_base

    def _readback(self):
        self.call("cuEventRecord", self.ready, self.stream)
        self.call("cuEventSynchronize", self.ready)
        self.readbacks += 1

    def submit(self, name, buffers, calls, *, block, grid=1, shared=0,
               cooperative=False, native=None, ordered=False):
        """Submit one guarded transfer round trip. Keep dependencies on the stream."""
        if cooperative:
            for func, _ in calls:
                blocks = ct.c_int()
                self.call("cuOccupancyMaxActiveBlocksPerMultiprocessor", ct.byref(blocks), func,
                          block, SIZE(shared))
                if grid > self.sms.value * blocks.value:
                    raise RuntimeError(f"{name} requires {grid} concurrently resident CTAs")
        n = len(buffers.data)
        self.reserve(n)
        shape = (grid, 1, 1) if isinstance(grid, int) else grid
        # Graph nodes are independent ABI calls. Cooperative grids need
        # concurrent residency, and dependent phases need stream ordering.
        if len(calls) > 1 and not (ordered or cooperative or native):
            base = self._batch_graph(calls, shape, block, shared, n)
            self.staging[:n] = buffers.encode(base)
            self.call("cuGraphLaunch", self.graph, self.stream)
            self.submissions += 1
        else:
            if self.base is None:
                ptr = U64()
                self.call("cuMemAllocAsync", ct.byref(ptr), SIZE(self.capacity), self.stream)
                self.buffers.callback(self.call, "cuMemFreeAsync", ptr, self.stream)
                self.base = ptr
            base = self.base.value
            self.staging[:n] = buffers.encode(base)
            self.call("cuMemcpyHtoDAsync_v2", self.base, self.host, SIZE(n), self.stream)
            try:
                for func, row in calls:
                    if native:
                        args = native(*([base + at for at in group] for group in row))
                    else:
                        args = [U64(base + at) for at in row]
                    launch = (func, *shape, block, 1, 1, shared, self.stream, argv(args))
                    if cooperative:
                        self.call("cuLaunchCooperativeKernel", *launch)
                    else:
                        self.call("cuLaunchKernel", *launch, None)
                self.call("cuMemcpyDtoHAsync_v2", self.host, self.base, SIZE(n), self.stream)
            except BaseException:
                self._readback()
                raise
            self.submissions += len(calls)
        self._readback()
        self.count += len(calls)
        return buffers.verify(name, self.staging[:n])

    def launch(self, name, params, inputs, sizes, *, coins=b"", status=0, block=1, grid=1,
               initial_status=0, shared=0, scratch=0, cooperative=False, native=None, clear=False):
        buffers = Buffers()
        args = buffers.append(inputs, sizes, coins, params=params, status=status, clear=clear,
                              initial_status=initial_status, scratch=scratch, native=native)
        return self.submit(name, buffers, [(self.function(name), args)], block=block, grid=grid,
                           shared=shared, cooperative=cooperative, native=native)[0]

    def batch(self, name, requests, sizes, *, block=1, grid=1, shared_inputs=()):
        """Share read-only trailing views across independent calls."""
        requests = iter(requests)
        func = self.function(name)
        while chunk := tuple(islice(requests, 128)):
            buffers = Buffers()
            shared = buffers.views(shared_inputs)
            calls = [(func, buffers.append(inputs, sizes, coins, params=params, shared=shared))
                     for params, inputs, coins in chunk]
            yield from self.submit(name, buffers, calls, block=block, grid=grid)
