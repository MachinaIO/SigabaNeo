"""Plan lattice IR calls for the runtime CUDA module. No CUDA dependency here.

Ring and matrix dimensions are public. Array dimensions run from slowest
to fastest: row, column, CRT limb, coefficient (or evaluation slot). All
words and tapes are little endian. See docs/GPU.md for launch examples.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import isfinite, prod
import re
from struct import pack

U64 = 1 << 64
MASK = U64 - 1
BLOCK = 256


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def extract_entry(ptx, symbol):
    """Keep the kernel, its reachable device functions and their shared symbols."""
    header = re.search(rb"^\.version [^\n]+\n\.target [^\n]+\n\.address_size 64\n", ptx, re.M)[0]
    entry = re.search(rb"^\.visible \.entry " + re.escape(symbol.encode()) + rb"\(.*?^}\n", ptx, re.M | re.S)[0]
    # nvcc emits a prototype before the entry and the body after it.
    # Preserve both, including the original names of call frames and labels.
    call = re.compile(rb"\bcall(?:\.uni)?\s+(?:\([^)]*\),\s*)?(\w+)\s*,")
    pending = set(call.findall(entry))
    declarations = definitions = b""
    if pending:
        functions = {}
        for m in re.finditer(rb"^\.func[ \t]+(?:\([^)]*\)\s+)?(\w+)\s*\([^)]*\)\s*(?:;\n|{.*?^}\n)",
                             ptx, re.M | re.S):
            functions.setdefault(m[1], []).append(m[0])
        used = set()
        while pending:
            name = pending.pop()
            _require(name in functions, f"missing device function {name!r} for {symbol}")
            used.add(name)
            for part in functions[name]:
                pending.update(set(call.findall(part)) - used)
        for name, parts in functions.items():
            if name in used:
                for part in parts:
                    if part.endswith(b";\n"):
                        declarations += part
                    else:
                        definitions += part
    shared = b"".join(
        line for line in re.findall(rb"^(?:\.extern |\.shared )[^\n]+\n", ptx, re.M)
        if re.search(rb"\b" + re.escape(line.split()[-1].split(b"[")[0]) + rb"\b", entry + definitions)
    )
    return header + declarations + shared + entry + definitions


def _size(n):
    _require(type(n) is int and 0 < n <= MASK, "invalid or overflowing byte count")
    return n


def _positive(*values):
    _require(all(type(x) is int and 0 < x <= MASK for x in values),
             "expected positive word-sized dimensions")


def _boolean(*values):
    _require(all(type(x) is bool for x in values), "expected a boolean option")


def _words(n):
    return tuple((n >> i) & MASK for i in range(0, max(n.bit_length(), 1), 64))


def _range(offset, length, total):
    _require(type(offset) is int and 0 <= offset < total, "invalid start")
    if length is None:
        length = total - offset
    _positive(length)
    _require(offset + length <= total, "window exceeds input")
    return length


def _basis(moduli):
    result = tuple(moduli)
    _require(result and all(type(q) is int and 2 <= q <= U64 for q in result),
             "moduli must lie in [2, 2^64]")
    return result


def _power_of_two(n):
    _require(n & (n - 1) == 0, "expected a power-of-two degree")


def _prime(p):
    if p < 3 or not p & 1:
        return p == 2
    s = ((p - 1) & -(p - 1)).bit_length() - 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % p == 0:
            continue
        x = pow(a, (p - 1) >> s, p)
        if x in (1, p - 1):
            continue
        for _ in range(s - 1):
            x = x * x % p
            if x == p - 1:
                break
        else:
            return False
    return True


@lru_cache(maxsize=512)
def _root(n, q, requested):
    _power_of_two(n)
    _require((q - 1) % (2*n) == 0 and _prime(q), "expected an NTT prime congruent to 1 mod 2N")
    if requested is not None:
        _require(type(requested) is int and 0 < requested < q and pow(requested, n, q) == q-1,
                 "expected a primitive 2N-th root")
        return requested
    for a in range(2, q):
        psi = pow(a, (q-1) // (2*n), q)
        if pow(psi, n, q) == q-1:
            return psi
    raise ValueError("missing primitive root")


@dataclass(frozen=True)
class Ring:
    degree: int
    moduli: tuple
    width: int = 8
    roots: tuple = ()

    def __post_init__(self):
        _positive(self.degree)
        object.__setattr__(self, "moduli", _basis(self.moduli))
        object.__setattr__(self, "roots", tuple(self.roots))
        _require(type(self.width) is int and self.width in (4, 8)
                 and max(self.moduli) <= 1 << (8*self.width),
                 "a modulus does not fit the selected storage")
        _require(not self.roots or len(self.roots) == self.limbs, "root count mismatch")
        _size(self.bytes)

    @property
    def limbs(self):
        return len(self.moduli)

    @property
    def words(self):
        return self.degree * self.limbs

    @property
    def bytes(self):
        return self.words * self.width

    def ntt_roots(self):
        return tuple(_root(self.degree, q, self.roots[i] if self.roots else None)
                     for i, q in enumerate(self.moduli))

    def scalar(self, value):
        """Reduce an arbitrary signed public scalar for the matrix_scale input."""
        _require(type(value) is int, "expected an integer scalar")
        return tuple(value % q for q in self.moduli)


@dataclass(frozen=True)
class Launch:
    symbol: str
    params: tuple
    inputs: tuple
    output_bytes: int
    grid: int
    scratch_bytes: int = 0


@dataclass(frozen=True)
class DevicePlan:
    """An immutable binding to device views. Upload metadata once before use."""
    metadata: bytes
    metadata_address: int
    status_address: int
    launches: tuple


def _aligned(n):
    return (n + 7) & -8


@dataclass(frozen=True)
class Plan:
    op: str
    input_bytes: tuple
    coin_bytes: int
    launches: tuple

    @property
    def output_bytes(self):
        return self.launches[-1].output_bytes

    @property
    def metadata_bytes(self):
        return sum(8*len(x.params) + 16*(len(x.inputs)+1) for x in self.launches)

    @property
    def workspace_bytes(self):
        temporaries = sum(_aligned(x.output_bytes) for x in self.launches[:-1])
        return _size(8 + self.metadata_bytes + temporaries +
                     max(x.scratch_bytes for x in self.launches))

    def bind(self, inputs, output, workspace, *, coins=(0, 0)):
        """Bind (device address, byte length) pairs without transferring data.

        Inputs may be shared. The output and workspace are exclusive until
        stream completion. Scratch space is shared by all sequential launches.
        """
        inputs = tuple(inputs)
        views = (workspace, output, coins, *inputs)
        sizes = (self.workspace_bytes, self.output_bytes, self.coin_bytes, *self.input_bytes)
        _require(len(views) == len(sizes), "wrong input count")
        for (ptr, n), size in zip(views, sizes):
            _require(type(ptr) is int and type(n) is int and n == size and
                     (ptr > 0 if n else ptr == 0) and ptr % 8 == 0 and ptr+n <= U64,
                     "expected aligned device views of the planned sizes")
        for i, (p, n) in enumerate(views[:2]):
            for q, m in views[i+1:]:
                _require(p+n <= q or q+m <= p, "overlapping writable device views")
        status = workspace[0]
        table = status + 8
        temp = table + self.metadata_bytes
        scratch = status + self.workspace_bytes - max(x.scratch_bytes for x in self.launches)
        metadata = bytearray()

        def append(values):
            ptr = table + len(metadata)
            metadata.extend(pack(f"<{len(values)}Q", *values))
            return ptr

        calls, results = [], []
        for i, launch in enumerate(self.launches):
            src = [inputs[-j-1] if j < 0 else results[j] for j in launch.inputs]
            dst = output if i+1 == len(self.launches) else (temp, launch.output_bytes)
            params = append(launch.params)
            descriptors = append([word for view in src for word in view])
            args = (params, descriptors, append(dst), scratch if launch.scratch_bytes else 0,
                    coins[0], status)
            calls.append((launch.symbol, launch.grid, args))
            temp += _aligned(launch.output_bytes)
            results.append(dst)
        return DevicePlan(bytes(metadata), table, status, tuple(calls))


# Keys are the public opcodes. Aliases share both validation and lowering.
_HANDLERS = {}
KERNELS = {}


def runtime_bindings():
    return {"lattice." + key: value for key, value in sorted(KERNELS.items())}


def export_manifest(sha256):
    entries = [dict(opId=op, backend="ptx", path="ptx/runtime.ptx", symbol=symbol, sha256=sha256)
               for op, symbol in runtime_bindings().items()]
    return dict(planner="gpu_runtime.plan", opcodes=entries)


def _op(kernel, *names):
    def register(fn):
        for name in names or (kernel,):
            _require(name not in KERNELS, "duplicate runtime opcode")
            KERNELS[name] = "lattice_rt_" + kernel
            _HANDLERS[name] = fn
        return fn
    return register


def _reciprocal(m):
    """Two words for exact reduction of an unsigned 128-bit product."""
    mu = ((1 << 128) - 1) // m
    return (mu & MASK, mu >> 64)


_PLAIN = frozenset("lattice_rt_" + name for name in (
    "select", "window_dot", "widen_add", "wide_lt", "bit_count"))


def _divider(m):
    return MASK // m if m else 0


class _Builder:
    def __init__(self, name, ring, rows, cols):
        _positive(rows, cols)
        self.name, self.ring, self.rows, self.cols = name, ring, rows, cols
        self.polys = rows * cols
        self.size = _size(self.polys * ring.bytes)
        self.inputs, self.calls = [], []
        self.coins = 0

    def input(self, size=None):
        self.inputs.append(_size(self.size if size is None else size))
        return -len(self.inputs)

    def launch(self, args, inputs, *, ring=None, rows=None, cols=None, kernel=None,
               size=None, work=None, blocks=None, scratch=0):
        r = ring or self.ring
        h = self.rows if rows is None else rows
        w = self.cols if cols is None else cols
        q = tuple(x & MASK for x in r.moduli)
        symbol = KERNELS[kernel or self.name]
        header = (h, w, r.degree, r.limbs, r.width)
        if symbol in _PLAIN:
            params = (*header, *q, *args)
        else:
            dividers = tuple(map(_divider, (w, r.degree, r.limbs, r.words)))
            reciprocals = tuple(x for m in r.moduli for x in _reciprocal(m))
            params = (*header, *dividers, *q, *reciprocals, *args)
        _require(all(isinstance(x, int) and 0 <= x <= MASK for x in params),
                 "invalid kernel parameter")
        size = _size(size if size is not None else h*w*r.bytes)
        if blocks is None:
            work = h*w*r.words if work is None else work
            blocks = (work+BLOCK-1)//BLOCK
        _positive(blocks)
        self.calls.append(Launch(symbol, params, tuple(inputs), size,
                                 min(blocks, (1 << 31)-1), _size(scratch) if scratch else 0))
        return len(self.calls)-1

    def ntt(self, source, inverse, ring=None, rows=None, cols=None):
        _boolean(inverse)
        r = ring or self.ring
        psi = r.ntt_roots()
        if inverse:
            psi = tuple(pow(x, -1, q) for x, q in zip(psi, r.moduli))
        scales = tuple(pow(r.degree, -1, q) for q in r.moduli)
        h, w = rows or self.rows, cols or self.cols
        return self.launch((int(inverse), *psi, *scales), (source,), kernel="ntt",
                           rows=h, cols=w, ring=r, blocks=h*w*r.limbs)


def plan(op, ring, *, rows=1, cols=1, **options):
    """Return a checked launch sequence. Negative inputs index external
    buffers (-1 is the first), nonnegative ones refer to prior outputs.
    All byte counts include the requested width and all polynomials.
    """
    name = op.removeprefix("lattice.")
    _require(name in _HANDLERS, f"unknown runtime operation {op}")
    _require(isinstance(ring, Ring), "expected a source ring")
    b = _Builder(name, ring, rows, cols)
    _HANDLERS[name](b, **options)
    return Plan("lattice." + name, tuple(b.inputs), b.coins, tuple(b.calls))


# These four operations work on raw limbs. The ring supplies dimensions,
# including the number of words per polynomial, without any reduction.
@_op("window_dot")
def _window_dot(b):
    terms = b.ring.words
    right = b.cols * (b.rows + terms - 1)
    b.launch((), (b.input(2*b.cols*terms), b.input(2*right)),
             size=8*b.polys, work=b.polys)


@_op("widen_add")
def _widen_add(b):
    n = b.polys*b.ring.words
    b.launch((), (b.input(4*n), b.input(4*n)), size=8*n)


@_op("wide_lt")
def _wide_lt(b):
    n = b.polys*b.ring.words
    b.launch((), (b.input(8*n), b.input(8*n)), size=8*b.polys, work=b.polys)


@_op("bit_count")
def _bit_count(b):
    n = b.polys*b.ring.words
    b.launch((), (b.input(8*n),), size=8*n)


@_op("ntt")
def _ntt(b, *, inverse=False):
    b.ntt(b.input(), inverse)


@_op("matrix_add")
@_op("matrix_sub")
def _binary(b):
    b.launch((), (b.input(), b.input()))


@_op("matrix_neg")
def _negate(b):
    b.launch((), (b.input(),))


@_op("matrix_scale", "matrix_scale", "rns_scale")
def _scale(b, *, integer_words=None):
    if integer_words is not None:
        _positive(integer_words)
    count = integer_words + 1 if integer_words else b.ring.limbs
    b.launch((integer_words or 0,), (b.input(8*count), b.input()))


@_op("select", "select", "rns_select")
def _select(b, *, flags=1):
    _positive(flags)
    words = b.polys*b.ring.words
    _require(words % flags == 0, "flags must evenly partition the data")
    b.launch((words//flags,), (b.input(flags), b.input(), b.input()))


@_op("matrix_mul", "matrix_mul", "rns_negacyclic_mul")
def _multiply(b, *, inner=1, form=None, compact=False, small=False, **options):
    """Rows and cols describe the output. form='ntt' transforms both
    coefficient operands on-device. form='evaluation' accepts slots directly.
    """
    _boolean(compact, small)
    if form in ("strided", "gadget"):
        _require(inner == 1 and not compact and not small, "unexpected dense product options")
        return (_strided if form == "strided" else _gadget_column)(b, **options)
    _require(not options, "unexpected product options")
    if form is None:
        form = "coefficient" if b.name == "rns_negacyclic_mul" else "evaluation"
    _require(form in ("evaluation", "coefficient", "ntt"), "invalid product representation")
    _require(not small or compact, "per-limb signed RHS requires compact=True")
    _positive(inner)
    x = b.input(b.rows*inner*b.ring.bytes)
    rhs = b.ring.degree * (b.ring.limbs if small else 1)
    y = b.input(inner*b.cols*(8*rhs if compact else b.ring.bytes))
    if compact and form != "coefficient":
        y = b.launch((small,), (y,), kernel="expand_signed", rows=inner)
        compact = small = False
    if form == "ntt":
        x = b.ntt(x, False, cols=inner)
    if form == "ntt" or (form == "evaluation" and y >= 0):
        y = b.ntt(y, False, rows=inner)
    out = b.launch((inner, form == "coefficient", compact, small), (x, y))
    if form == "ntt":
        b.ntt(out, True)


def _strided(b, *, terms, matrix_stride=None, row_stride=None, coefficient_stride=0):
    """Negacyclic windows with word strides. Zero strides share an operand."""
    _positive(terms)
    r = b.ring
    if matrix_stride is None:
        matrix_stride = r.words
    if row_stride is None:
        row_stride = (r.degree-1)*coefficient_stride + terms
    _require(all(type(x) is int and 0 <= x <= MASK
                 for x in (matrix_stride, row_stride, coefficient_stride)), "invalid word stride")
    left = (b.polys-1)*matrix_stride + r.words
    right = (b.polys-1)*row_stride + (r.degree-1)*coefficient_stride + terms
    b.launch((terms, 2, matrix_stride, row_stride, coefficient_stride),
             (b.input(left*r.width), b.input(8*right)))


def _gadget_column(b, *, base, digits):
    _positive(digits)
    _require(type(base) is int and base >= 2, "invalid gadget radix")
    b.launch((digits, 3, _divider(digits), *b.ring.scalar(base)), (b.input(8), b.input(8*b.polys)),
             rows=b.rows*2*b.ring.limbs*digits)


@_op("expand_signed")
def _expand(b, *, small=False):
    _boolean(small)
    count = b.ring.words if small else b.ring.degree
    b.launch((small,), (b.input(8*b.polys*count),))


@_op("dot", "inner_product", "batch_inner_product", "row_select_sum", "row_dot_product")
def _dot(b, *, scalar_rhs=False):
    _boolean(scalar_rhs)
    vector = b.cols * (8 if scalar_rhs else b.ring.bytes)
    # The paired CRT opcode takes the digit vector first.
    if b.name == "row_dot_product":
        y, x = b.input(vector), b.input()
    else:
        x, y = b.input(), b.input(vector)
    b.launch((scalar_rhs,), (x, y), size=b.rows*b.ring.bytes, work=b.rows*b.ring.words)


@_op("multiply_monomial")
def _monomial(b, *, evaluation=False, integer_words=None):
    _boolean(evaluation)
    if integer_words is not None:
        _positive(integer_words)
    roots = b.ring.ntt_roots() if evaluation else ()
    b.launch((evaluation, integer_words or 0, *_reciprocal(2*b.ring.degree), *roots),
             (b.input(8*((integer_words or 0)+1)), b.input()))


@_op("ring_automorphism")
def _automorphism(b, *, evaluation=True):
    _boolean(evaluation)
    if evaluation:
        _power_of_two(b.ring.degree)
    b.launch((evaluation, *_reciprocal(2*b.ring.degree)), (b.input(8), b.input()))


@_op("transpose")
def _transpose(b, *, adjoint=False, evaluation=False):
    _boolean(adjoint, evaluation)
    if adjoint and evaluation:
        _power_of_two(b.ring.degree)
    b.launch((adjoint, evaluation), (b.input(),))


@_op("slice")
def _slice(b, *, row=0, column=0, height=None, width=None, start=0, length=None):
    h = _range(row, height, b.rows)
    w = _range(column, width, b.cols)
    n = _range(start, length, b.ring.degree)
    count = h*w*b.ring.limbs*n
    b.launch((row, column, h, w, start, n, _divider(w), _divider(n)), (b.input(),), size=count*b.ring.width, work=count)


@_op("concat")
def _concat(b, *, other_rows, other_cols, axis):
    _positive(other_rows, other_cols)
    _require(axis in ("rows", "columns", "diagonal"), "unknown concatenation axis")
    _require(axis != "rows" or other_cols == b.cols, "row concatenation requires equal columns")
    _require(axis != "columns" or other_rows == b.rows, "column concatenation requires equal rows")
    h = b.rows + (0 if axis == "columns" else other_rows)
    w = b.cols + (0 if axis == "rows" else other_cols)
    b.launch((other_rows, other_cols, ("rows", "columns", "diagonal").index(axis), _divider(w)),
             (b.input(), b.input(other_rows*other_cols*b.ring.bytes)),
             size=h*w*b.ring.bytes, work=h*w*b.ring.words)


@_op("extract_coefficient")
def _extract(b, *, count=1, reconstruct=False, evaluation=False):
    _positive(count)
    _boolean(reconstruct, evaluation)
    positions, source = b.input(8*count), b.input()
    if evaluation:
        source = b.ntt(source, True)
    if reconstruct:
        _integers(b, source, 0, count, positions=positions)
        return
    size = b.polys*b.ring.limbs*count
    b.launch((count, _divider(count)), (positions, source), size=size*b.ring.width, work=size)


@_op("lift_to_const_poly")
def _lift(b, *, per_polynomial=False, signed=True, evaluation=False, integer_words=None):
    _boolean(per_polynomial, signed, evaluation)
    if integer_words is not None:
        _positive(integer_words)
        _require(signed, "multiword inputs use sign and magnitude")
    count = (b.polys if per_polynomial else 1) * ((integer_words or 0) + 1)
    b.launch((per_polynomial, signed, evaluation, integer_words or 0), (b.input(8*count),))


@_op("pack_poly_coeffs")
def _pack(b, *, bits=1, packed=False, encoding=None):
    _boolean(packed)
    _positive(bits)
    n = bits*b.polys*b.ring.degree
    _size(n)
    values = ()
    if encoding is not None:
        _require(bits == 1 and len(encoding) == 2 and all(type(x) is int for x in encoding),
                 "two integer codewords require one-bit messages")
        values = tuple(x % q for q in b.ring.moduli for x in encoding)
    b.launch((bits, packed, encoding is not None, *values),
             (b.input((n+7)//8 if packed else n),))


def _indices(source, target):
    _require(len(set(source)) == len(source), "duplicate CRT modulus")
    try:
        return tuple(source.index(q) for q in target)
    except ValueError as error:
        raise ValueError("destination must be a subset of the source basis") from error


@_op("project", "modulus_reduce")
def _project(b, *, destination, evaluation=False):
    _boolean(evaluation)
    _require(isinstance(destination, Ring) and destination.degree == b.ring.degree,
             "projection must preserve degree")
    if not set(destination.moduli) <= set(b.ring.moduli):
        _require(prod(b.ring.moduli) % prod(destination.moduli) == 0,
                 "expected a divisor of the source modulus")
        _change(b, destination, 0, evaluation=evaluation)
        return
    indices = _indices(b.ring.moduli, destination.moduli)
    # A slot is tied to an odd power of the chosen root. Reordering
    # towers alone is sufficient only when each retained root agrees.
    realign = False
    if evaluation:
        roots = b.ring.ntt_roots()
        realign = tuple(roots[i] for i in indices) != destination.ntt_roots()
    src = b.input()
    if realign:
        src = b.ntt(src, True)
    y = b.launch((destination.limbs, destination.width, _divider(destination.limbs), *indices),
                 (src,), kernel="modulus_reduce", size=b.polys*destination.bytes,
                 work=b.polys*destination.words)
    if realign:
        b.ntt(y, False, destination)


def _integers(b, source, start, count, *, positions=None, plaintext=None, output_bool=False):
    """Return a sign word and arbitrary-length magnitude per coefficient."""
    _boolean(output_bool)
    prefix, table = 1, []
    for i, q in enumerate(b.ring.moduli):
        table.extend((i, 1, pow(prefix, -1, q)))
        prefix *= q
    if plaintext is not None:
        _require(type(plaintext) is int and plaintext > 0, "expected positive plaintext modulus")
        t = _words(plaintext)
    else:
        t = ()
    nwords = len(t) if t else len(_words(prefix-1))
    size = b.polys*count
    inputs = (source,) if positions is None else (source, positions)
    args = (start, count, positions is not None, bool(t), output_bool, nwords, _divider(count), *table, *t)
    b.launch(args, inputs, kernel="polynomial_values", work=size,
             scratch=8*size*b.ring.limbs, size=8*size*(1+nwords))


@_op("integers", "polynomial_values")
def _values(b, *, start=0, length=None):
    _integers(b, b.input(), start, _range(start, length, b.ring.degree))


def _change(b, target, mode, *, group=None, normalize=False, plaintext=1,
            scale=1, start=0, length=None, evaluation=False, add=False, weighted=False,
            output_bool=False):
    r = b.ring
    _boolean(normalize, evaluation, add, weighted, output_bool)
    _require(isinstance(target, Ring) and r.degree == target.degree, "inconsistent ring degrees")
    length = _range(start, length, r.degree)
    _require(not evaluation or length == r.degree, "a partial result is in coefficient form")
    _require(type(plaintext) is int and plaintext >= 1, "expected a positive plaintext modulus")
    _require(type(scale) is int, "expected an integer scale")
    _require(not add or mode == 2, "an addend requires basis reduction")
    # mode 0 is unsigned rebase, 1 centered rebase, 2 corrected drop, 3 rounding.
    retained = ()
    if mode == 2:
        retained = _indices(r.moduli, target.moduli)
        _require(len(set(retained)) == len(retained), "duplicate retained limb")
    source = [i for i in range(r.limbs) if i not in retained]
    _require(source, "empty conversion basis")
    if group is None:
        group = len(source)
    _positive(group)
    group = min(group, len(source))
    groups = (len(source) + group - 1)//group
    product = prod(r.moduli[i] for i in source)
    args = [mode, target.limbs, target.width, group, len(source), start, length,
            weighted, output_bool, groups, _divider(length), _divider(b.polys)]
    weights = []
    for j in range(0, len(source), group):
        indices = source[j:j+group]
        group_product = prod(r.moduli[i] for i in indices)
        cofactor = product // group_product if normalize else 1
        prefix = 1
        for i in indices:
            q = r.moduli[i]
            complement = group_product // q if weighted else 1
            multiplier = pow((plaintext if mode == 2 else cofactor) * complement, -1, q)
            args.extend((i, multiplier, pow(prefix, -1, q)))
            if weighted:
                weights.extend(complement % t for t in target.moduli)
            prefix *= q
    for k, q in enumerate(target.moduli):
        if mode == 2:
            args.extend((q & MASK, plaintext % q, retained[k], pow(product, -1, q)))
        else:
            args.extend((q & MASK, scale % q, 0, 0))
        args.extend(_reciprocal(q))
    args.extend(weights)
    src = b.input()
    if evaluation:
        src = b.ntt(src, True)
    work = b.polys*groups*length
    size = work*target.limbs*target.width
    y = b.launch(args, (src,), kernel="coefficient_basis", work=work, size=size,
                 scratch=0 if weighted else 8*b.polys*len(source)*length)
    if evaluation:
        y = b.ntt(y, False, target, rows=b.rows*groups)
    if add:
        b.launch((), (y, b.input(size)), ring=target, kernel="matrix_add")


@_op("basis", "rns_mod_up", "rns_mod_up_unary")
def _up(b, *, destination, digit_size=1, normalize=True, evaluation=True, exact=False):
    _boolean(exact)
    _change(b, destination, 1, group=digit_size, normalize=normalize, evaluation=evaluation,
            weighted=not exact)


@_op("basis", "rns_mod_down", "rns_mod_down_unary", "block_mod_switch", "rns_mod_down_limb")
def _down(b, *, destination, plaintext=1, evaluation=None, add=False, exact=None):
    if evaluation is None:
        evaluation = b.name != "rns_mod_down_limb"
    if exact is None:
        exact = b.name in ("block_mod_switch", "rns_mod_down_limb")
    _boolean(exact)
    _change(b, destination, 2, plaintext=plaintext, evaluation=evaluation, add=add,
            weighted=not exact)


@_op("basis", "coefficient_basis", "rns_base_lift", "rns_centered_lift_mod", "rns_decode_2limb")
def _basis_change(b, *, destination, centered=None, drop=False, plaintext=1, scale=1):
    if centered is None:
        centered = b.name in ("rns_centered_lift_mod", "rns_decode_2limb")
    _boolean(centered, drop)
    _require(not drop or scale == 1, "drop uses plaintext, not output scaling")
    _require(drop or plaintext == 1, "a correction factor requires drop=True")
    _change(b, destination, 2 if drop else int(centered), plaintext=plaintext, scale=scale)


@_op("basis", "threshold_decode", "modulus_switch", "word_slice", "word_extract")
def _round(b, *, destination=None, start=0, length=None, evaluation=False,
           plaintext=None, output_bool=False):
    _boolean(evaluation, output_bool)
    if b.name == "word_extract" and length is None:
        length = 1
    if plaintext is not None:
        _require(destination is None, "choose either integer or ring output")
        length = _range(start, length, b.ring.degree)
        source = b.input()
        if evaluation:
            source = b.ntt(source, True)
        _integers(b, source, start, length, plaintext=plaintext, output_bool=output_bool)
        return
    _require(isinstance(destination, Ring), "expected a destination ring or plaintext modulus")
    if destination.limbs > 1:
        _require(not start and length is None and not output_bool,
                 "divisor-ring switching preserves all coefficients")
        if set(destination.moduli) == set(b.ring.moduli):
            _project(b, destination=destination, evaluation=evaluation)
            return
        _change(b, destination, 2, evaluation=evaluation)
    else:
        _change(b, destination, 3, start=start, length=length, evaluation=evaluation,
                output_bool=output_bool)


@_op("gadget_decompose")
def _gadget(b, *, base, digits=None, balanced=True, shift=0, keep=None, destination=None,
            compact=False, evaluation=False, small=False):
    _boolean(balanced, compact, evaluation, small)
    _require(type(base) is int and base >= 2 and type(shift) is int and shift >= 0,
             "invalid radix or rounding")
    r = b.ring
    if digits is None:
        digits, power, largest = 1, base, max(r.moduli)
        while power <= largest:
            power *= base
            digits += 1
    _positive(digits)
    keep = tuple(range(r.limbs)) if keep is None else tuple(keep)
    _require(keep and all(type(i) is int and 0 <= i < r.limbs for i in keep),
             "invalid retained tower")
    _require(not compact or destination is None, "compact digits have no target ring")
    if compact:
        target = Ring(r.degree, (U64,) * (len(keep) if small else 1))
    else:
        target = destination or (Ring(r.degree, tuple(r.moduli[i] for i in keep), r.width,
                                      tuple(r.roots[i] for i in keep) if r.roots else ())
                                 if small else r)
    _require(not small or target.limbs == len(keep), "expected one result limb per retained limb")
    _require(target.degree == r.degree, "a digit row must preserve the degree")
    source = b.input()
    if evaluation:
        source = b.ntt(source, True)
    rows = b.rows*(1 if small else len(keep))*digits
    # Each input is one residue. At radix >= 2^64 its quotient is zero
    # even for balanced ties. Rounding by 65 or more bits also yields zero.
    radix = min(base, U64) & MASK
    args = (radix, digits, balanced, min(shift, 65), len(keep), target.limbs, target.width, compact, small,
            _divider(radix), _divider(len(keep)), *keep,
            *(v for q in target.moduli for v in (q & MASK, _divider(q))))
    out = b.launch(args, (source,), size=rows*b.cols*target.bytes,
                   work=b.polys*len(keep)*r.degree)
    if evaluation and not compact:
        b.ntt(out, False, target, rows=rows)


def _sample(b, args, words, *, compact=False, independent=False, evaluation=False):
    _boolean(compact, independent, evaluation)
    _positive(words)
    _require(not (compact and evaluation), "signed coefficients cannot be in NTT form")
    n = b.polys*b.ring.degree
    work = n*b.ring.limbs if independent else n
    b.coins = _size(8*work*words)
    value = b.launch(args, (), size=8*n if compact else b.size, work=work)
    if evaluation:
        b.ntt(value, False)


@_op("uniform_residue_sample", "uniform_residue_sample", "rns_uniform_sample")
def _uniform(b, *, trials=8, evaluation=False):
    _sample(b, (trials,), trials, independent=True, evaluation=evaluation)


@_op("uniform_interval_sample")
def _interval(b, *, minimum, maximum, trials=8, compact=False, evaluation=False):
    _require(type(minimum) is int and type(maximum) is int and
             -(1 << 63) <= minimum <= maximum < 1 << 63, "invalid inclusive signed interval")
    _sample(b, (trials, minimum & MASK, (maximum - minimum + 1) & MASK, compact,
                _divider(maximum - minimum + 1)),
            trials, compact=compact, evaluation=evaluation)


@_op("cbd_sample", "cbd_sample", "rns_cbd_sample")
def _cbd(b, *, eta, compact=False, evaluation=False):
    _positive(eta)
    _require(eta < 1 << 63, "signed CBD output would overflow")
    words = (2*eta+63)//64
    _sample(b, (eta, words, compact), words, compact=compact, evaluation=evaluation)


@_op("gaussian_sample")
def _gaussian(b, *, sigma, bound=1 << 63, centered_bound=False, coefficient_modulus=None, words=256,
              trials=256, compact=False, evaluation=False):
    """Sample integer mass proportional to exp(-x²/(2 sigma²)), conditioned
    on the requested bound. Never substitute a different law on exhaustion.
    """
    _boolean(centered_bound)
    # The exact Bernoulli denominator is twice the squared numerator. It
    # and every doubled remainder must fit in the device's unsigned 128 bits.
    _require(type(sigma) in (float, int) and 0 < sigma <= 1 << 63 and isfinite(sigma),
             "expected 0 < sigma <= 2^63")
    _require(type(bound) is int and 0 <= bound, "invalid magnitude bound")
    bound = min(bound, 1 << 63)
    _positive(trials)
    numerator, denominator = sigma.as_integer_ratio()
    precision = denominator.bit_length()-1
    bits = max(0, (numerator-1).bit_length()-precision)
    modulus = prod(b.ring.moduli) if centered_bound else 0
    if coefficient_modulus is not None:
        _require(not centered_bound and type(coefficient_modulus) is int and coefficient_modulus >= 0,
                 "use a nonnegative coefficient modulus or centered_bound=True")
        modulus = coefficient_modulus
    if modulus >= U64:
        modulus = 0
    args = (numerator, precision, bits, bound, modulus, words, trials, compact,
            *_reciprocal(2*numerator*numerator), _divider(modulus))
    _sample(b, args, words, compact=compact, evaluation=evaluation)
