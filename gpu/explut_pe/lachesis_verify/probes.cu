#include "cdt.cuh"
using namespace explut::pre;

// Expose the inlined magnitude primitives with the same scalar ABI as the core.
extern "C" __global__ void limb_add(U *out, U a, U b, U c, U d) {
    Pair z = Pair{a,b}.add({c,d});
    out[0] = z.hi;
    out[1] = z.lo;
}
extern "C" __global__ void limb_sub(U *out, U a, U b, U c, U d) {
    Pair z = Pair{a,b}.sub({c,d});
    out[0] = z.hi;
    out[1] = z.lo;
}
extern "C" __global__ void limb_mul(U *out, U a, U b, U c, U d) {
    bool overflow = false;
    Pair z = middle({a,b}, {c,d}, overflow);
    out[0] = z.hi;
    out[1] = z.lo;
}
extern "C" __global__ void scaled_root(Pair *out, U a, U b) {
    *out = isqrtScaled({a,b});
}
// Integer search step for a 32-bit candidate t = r + 2^i.
extern "C" __global__ void root_step(U *out, U x, U r, U t) {
    *out = t*t <= x ? t : r;
}
extern "C" __global__ void lookup(int *out, const CDT *table, U u) {
    *out = table->lookup(u);
}
