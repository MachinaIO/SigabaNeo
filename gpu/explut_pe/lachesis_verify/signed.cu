#include "fixed_point.cuh"
using namespace explut::pre;

#define SIGNED_PROBE(name, op) \
extern "C" __global__ void name(U *out, U a, U b, U c, U d, U n, U m, U e, U f) { \
    Q x{{a, b}, n != 0, e != 0}; \
    Q y{{c, d}, m != 0, f != 0}; \
    Q z = x op y; \
    out[0] = z.mag.hi; \
    out[1] = z.mag.lo; \
    out[2] = z.neg; \
    out[3] = z.bad; \
}
SIGNED_PROBE(signed_mul, *)
SIGNED_PROBE(signed_add, +)
SIGNED_PROBE(signed_sub, -)

SIGNED_PROBE(signed_div, /)
