#include "../preimage.cuh"

#include <iostream>
#include <stdexcept>

namespace {
using namespace explut::pre;
constexpr unsigned count = 12, cases = 21, rows = 4, size = 16;
struct Output {
    Q arithmetic[count*count*5];
    struct Slot {
        bool ready, ok;
        Q scale[4];
        C roots[2*size], trap[rows*21], lower[rows*rows];
    } slots[cases];
};

template<U K>
PRE_HD void compute(unsigned id, Output::Slot &out) {
    using Sample = Sampler<size,rows,1,K,1,1024>;
    const auto sigma = id == 16 ? Q::raw(5) : id == 17 ? Q{} : id == 18 ?
        Q::raw(U(1)<<26) : id == 19 ? Q::raw(200) : Q::raw(1048576,811287);
    const auto rounding = id == 16 ? Q::raw(3) : Q::raw(1,1109);
    const auto gadget = id == 16 ? Q::raw(4) : id == 18 ? Q::raw(U(1)<<24) : Q::raw(32,109173);
    typename Sample::Scale scale;
    out.ready = scale.init(sigma, rounding, gadget);
    if (!out.ready) return;
    out.scale[0] = scale.b;
    out.scale[1] = scale.alpha;
    out.scale[2] = scale.bottom;
    out.scale[3] = scale.cross;
    makeRoots<size>(out.roots);
    for (U a = 0; a < rows*K; ++a) {
        Q v[size];
        for (U i = 0; i < size; ++i) {
            U x = a*size+i;
            I c = id == 20 && x == 3 ? INT64_MIN :
                I((x*x*17+x*43+(x/7)*19+5*id+2)%9)-4;
            v[i] = Q::integer(c);
        }
        out.trap[a] = embed<size>(v, out.roots, id%size);
    }
    out.ok = Sample::factorSlot(scale, out.trap, out.lower);
}

PRE_HD void run(Output &out) {
    const Q words[count] = {
        {}, Q::raw(0,1), Q::raw(0,1,true), Q::raw(1), Q::raw(1,0,true),
        Q::raw(0,UINT64_MAX), Q::raw(122,39185,true), Q::raw(91,879867),
        Q::raw(0,0,false,true), Q::raw(UINT64_MAX,UINT64_MAX),
        Q::raw(UINT64_MAX,UINT64_MAX,true), Q::raw(123,9,true,true)
    };
    unsigned t = 0;
    for (auto x : words) for (auto y : words) {
        out.arithmetic[t++] = x+y;
        out.arithmetic[t++] = x-y;
        out.arithmetic[t++] = x*y;
        out.arithmetic[t++] = x/y;
        out.arithmetic[t++] = root(x);
    }
    for (unsigned i = 0; i < cases; ++i) {
        if (i%2) compute<21>(i,out.slots[i]);
        else compute<12>(i,out.slots[i]);
    }
}

#ifdef __CUDACC__
__global__ void kernel(Output *out) { run(*out); }

void check(cudaError_t error) {
    if (error != cudaSuccess) throw std::runtime_error(cudaGetErrorString(error));
}

void device(Output &out) {
    Output *d;
    check(cudaMalloc(&d,sizeof(out)));
    try {
        check(cudaMemset(d,0,sizeof(out)));
        kernel<<<1,1>>>(d);
        check(cudaGetLastError());
        check(cudaMemcpy(&out,d,sizeof(out),cudaMemcpyDeviceToHost));
    } catch (...) {
        cudaFree(d);
        throw;
    }
    check(cudaFree(d));
}
#endif

void print(Q x) {
    std::cout << x.mag.hi << ' ' << x.mag.lo << ' ' << x.neg << ' ' << x.bad;
}
void print(C z) {
    print(z.re);
    std::cout << ' ';
    print(z.im);
    std::cout << '\n';
}
} // namespace

int main() {
    Output out{};
#ifdef __CUDACC__
    device(out);
#else
    run(out);
#endif
    for (auto x : out.arithmetic) { print(x); std::cout << '\n'; }
    for (unsigned i = 0; i < cases; ++i) {
        const auto &s = out.slots[i];
        std::cout << "slot " << i << ' ';
        if (!s.ready) { std::cout << "reject\n"; continue; }
        std::cout << s.ok << '\n';
        for (auto x : s.scale) { print(x); std::cout << '\n'; }
        for (auto x : s.roots) print(x);
        for (unsigned k = 0; k < rows*(i%2 ? 21 : 12); ++k) print(s.trap[k]);
        for (auto x : s.lower) print(x);
    }
    return std::cout ? 0 : 1;
}
