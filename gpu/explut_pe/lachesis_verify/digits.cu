#include <cuda_runtime.h>
using U = unsigned long long;
using I = long long;

// One tower, radix 1024, three digits. Input x is a canonical residue.
// As in Ring::digit, choose the even quotient at an exact half.
// Emit signed digit words before reduction into the destination towers.
extern "C" __global__ void rns_digits(U *out, U x, U q) {
    I a = I(x) - I(x > q/2 ? q : 0);
    #pragma unroll
    for (int i = 0; i < 3; ++i) {
        U r = U(a) & 1023;
        I h = a >> 10;
        bool up = r > 512 - (U(h) & 1);
        out[i] = r - (up ? 1024 : 0);
        a = h + I(up);
    }
}
