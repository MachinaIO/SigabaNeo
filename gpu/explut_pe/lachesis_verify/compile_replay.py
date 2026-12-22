"""Build native differential tests for the pinned dense PTX subset.

This translator is external test code, outside the Lean proof boundary.
Only accept the exact audited artifact, never arbitrary PTX as C++ input.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

from audit_modules import entries, PRODUCTION, STAGES

SPECIAL = {"%tid.x": "(lane%32)", "%ctaid.x": "(lane/32)", "%ntid.x": "32u",
           "%SP": "SP", "%SPL": "SPL"}
BINARY = {"add": "+", "sub": "-", "and": "&", "or": "|", "xor": "^", "rem": "%"}
COMPARE = {"lt": "<", "gt": ">", "le": "<=", "ge": ">=", "eq": "==", "ne": "!="}


def value(x):
    if x in SPECIAL:
        return SPECIAL[x]
    if m := re.fullmatch(r"%([a-z]+)(\d+)", x):
        return f"{m[1]}[{m[2]}]"
    if x.startswith("__local_depot"):
        return "0ull"
    return f"{int(x) % 2**64}ull"


def alu(op, args):
    kind, *mods = op.split(".")
    suffix = mods[-1]
    bits = 1 if suffix == "pred" else int(suffix[1:])
    typ = ("int" if suffix.startswith("s") else "uint") + str(bits) + "_t"
    a, b, c, d = (list(map(value, args)) + [None]*4)[:4]
    if kind in BINARY:
        return f"uint64_t({a}) {BINARY[kind]} uint64_t({b})"
    if kind == "setp":
        return f"{typ}({a}) {COMPARE[mods[0]]} {typ}({b})"
    if kind == "selp":
        return f"{c} ? {a} : {b}"
    if kind in ("mov", "cvta", "cvt"):
        return f"int32_t({a})" if op == "cvt.s64.s32" else a
    if kind == "mul":
        if op == "mul.hi.u64":
            return f"(Wide({a}) * {b}) >> 64"
        if op in ("mul.hi.s32", "mul.wide.s32"):
            product = f"(int64_t(int32_t({a})) * int32_t({b}))"
            return product + (" >> 32" if "hi" in op else "")
        if "wide" in op:
            return f"uint64_t({typ}({a})) * {typ}({b})"
        if "lo" in op:
            return f"uint64_t({a}) * uint64_t({b})"
    if op == "mad.lo.s32":
        return f"uint64_t({a}) * {b} + {c}"
    if kind == "neg":
        return f"0ull - {a}"
    if op == "abs.s64":
        return f"int64_t({a}) < 0 ? 0ull - {a} : {a}"
    if op == "not.pred":
        return f"!{a}"
    if kind in ("shl", "shr"):
        if kind == "shl":
            return f"std::min<uint64_t>({b},64) == 64 ? 0 : uint64_t({a}) << ({b} & 63)"
        if suffix[0] == "s":
            return f"{typ}({a}) >> std::min<uint64_t>({b},{bits-1})"
        return f"{b} >= {bits} ? 0 : {typ}({a}) >> ({b} & 63)"
    if op == "bfi.b64" and args[2:] == ["1", "63"]:
        return f"({a} << 1) | ({b} & 1)"
    if op == "brev.b64":
        return f"reverseBits({a})"
    if op == "bfind.shiftamt.u32":
        return f"{a} ? __builtin_clz({a}) : UINT32_MAX"
    raise ValueError((op, args))


def memory(op, args, name, size):
    load = op.startswith("ld.")
    raw = args.pop(-1 if load else 0)
    base, delta = re.fullmatch(r"\[([^+]+)(?:\+(-?\d+))?\]", raw).groups()
    delta = int(delta or 0)
    width = int(op.split(".")[-1][1:])
    typ = f"uint{width}_t"
    n = width//8 * len(args)
    if ".param." in op:
        if base == name+"_param_1" and op == "ld.param.u32" and not delta:
            return f"heap.access.parameter(1,0,4); {value(args[0])} = count;"
        if base != name+"_param_0" or not 0 <= delta <= size-n:
            raise ValueError(raw)
        addr = f"param+{delta}"
    else:
        a = f"({value(base)}+({delta}))"
        space = "local" if ".local." in op else "heap"
        action = "read" if load else "write"
        addr = f"{space}.{action}({a},{n})"
        if op == "ld.u64":
            addr = f"({a} < (1ull<<32) ? local.read({a},{n}) : {addr})"
    record = f"heap.access.parameter(0,{delta},{n}); " if ".param." in op else ""
    lines = ["{ "+record+"auto ptr = "+addr+";"]
    for i, reg in enumerate(args):
        p = f"ptr+{i*width//8}"
        lines.append(f"{value(reg)} = load<{typ}>({p});" if load
                     else f"store<{typ}>({p},{value(reg)});")
    return " ".join(lines)+" }"


def translate(name, data, fn):
    body = data.decode().split("{\n", 1)[1].rsplit("}", 1)[0]
    size = int(re.search(rb"_param_0\[(\d+)\]", data)[1])
    local = re.search(r"__local_depot\d+\[(\d+)\]", body)
    yield '#include "ReplayMemory.h"'
    yield 'namespace native {'
    yield f'void {fn}(Heap &heap,const Byte *param,uint32_t count,uint32_t lane) {{'
    yield f'Local local({local[1] if local else 0},heap.access);'
    for line in body.splitlines():
        s = line.split("//")[0].strip()
        if not s or s.startswith(".local "):
            continue
        if s.startswith(".reg"):
            _, typ, reg = s[:-1].split()
            yield ("bool" if typ == ".pred" else f"uint{typ[2:]}_t") + " " + \
                  reg[1:].replace("<", "[").replace(">", "]") + "{};"
            continue
        if s.startswith("$L"):
            yield s[1:]
            continue
        if s == "ret;":
            yield "return;"
            continue
        if not s.endswith(";"):
            raise ValueError(s)
        if m := re.fullmatch(r"(?:@(%p\d+) )?bra(?:\.uni)?\s+\$(\w+);", s):
            yield (f"if ({value(m[1])}) " if m[1] else "") + f"goto {m[2]};"
            continue
        op, fields = s[:-1].split(None, 1)
        args = fields.replace("{", "").replace("}", "").split(", ")
        if op.startswith(("ld.", "st.")):
            yield memory(op,args,name,size)
        else:
            yield f"{value(args[0])} = {alu(op,args[1:])};"
    yield "}"
    yield "}"


def main(dest):
    if sha256(PRODUCTION.read_bytes()).hexdigest() != Path("production.sha256").read_text().split()[0]:
        raise ValueError("unrecognized production module")
    records = entries(PRODUCTION)
    names = [f"_ZN6explut2pe7executeINS0_2PEILi{l}ELi{m}EE{len(k)+2}pe{k}EEEvT_i"
             for l,m in [(4,24),(7,126)] for k in STAGES]
    if [name for name,_ in records] != names:
        raise ValueError("entry inventory")
    header = ["namespace native {"]
    for name, data in records:
        profile, stage = re.search(r"PEILi(\d+)ELi\d+EE\d+(pe\w+)EEEvT_i",name).groups()
        fn = stage+profile
        (dest/f"{fn}.cpp").write_text("\n".join(translate(name,data,fn))+"\n")
        header.append(f"extern Kernel {fn};")
        size = int(re.search(rb"_param_0\[([0-9]+)\]",data)[1])
        header.append(f'constexpr int {fn}Size = {size};')
    (dest/"Kernels.h").write_text("\n".join(header)+"\n}\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
