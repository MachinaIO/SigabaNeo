#include "preimage.cuh"
using namespace explut::pre;

// sampleG: update the integer lift after choosing a digit at the given power.
extern "C" __global__ void sampleg_update(U *out, I h, I a, U power) {
    Q next = Q::integer(h) - Q::integer(a) * Q::raw(power);
    out[0] = next.mag.hi;
    out[1] = next.neg;
    out[2] = next.bad;
}

// factor: scale a subdiagonal entry by the nonnegative root of its pivot.
// Scaling by a real leaves signs unchanged except when the result rounds to zero.
extern "C" __global__ void ldl_scale(U *out, U x, U y, U u, U v, U a, U b) {
    C entry{Q::raw(x,y), Q::raw(u,v)};
    C scaled = entry * Q::raw(a,b);
    out[0] = scaled.re.mag.hi;
    out[1] = scaled.re.mag.lo;
    out[2] = scaled.im.mag.hi;
    out[3] = scaled.im.mag.lo;
    out[4] = scaled.valid();
}
