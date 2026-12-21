#pragma once
// Native differential test only. The simulated heap is separate from the CPU
// oracle even though the argument images use the same virtual addresses.
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <vector>
#include <string>

namespace native {
using Byte = unsigned char;
using Addr = uint64_t;
using Wide = unsigned __int128;
// Streaming footprint. For each shared byte retain its sole lane, or mark
// multiple readers. After a store, only its owner may access that byte.
// Once multiple readers exist, no lane may write it. No interval rounding.
struct Conflict : std::runtime_error {
    Conflict(const char *kind, size_t region, size_t off, unsigned owner, unsigned lane)
        : std::runtime_error(std::string(kind)+" region="+std::to_string(region)+
            " byte="+std::to_string(off)+" previous="+
            (owner ? std::to_string(owner-1) : "multiple")+
            " lane="+std::to_string(lane)) {}
};
struct Count {
    uint64_t events=0, bytes=0;
    void add(size_t n) { ++events; bytes+=n; }
};
struct Access {
    Count read, write, param, localRead, localWrite;
    uint64_t distinctRead=0, distinctWrite=0, shared=0;
    // Optional ordered event sink for small diagnostics. Space identifies
    // heap allocation, parameter number or the lane's private local array.
    using Sink = void (*)(unsigned, const char *, size_t, size_t, size_t, bool);
    Sink sink=nullptr;
    unsigned lane=0;
    void parameter(size_t arg,size_t offset,size_t n) {
        param.add(n);
        if (sink) sink(lane,"param",arg,offset,n,false);
    }
    void local(size_t offset,size_t n,bool store) {
        (store ? localWrite : localRead).add(n);
        if (sink) sink(lane,"local",0,offset,n,store);
    }
    static constexpr unsigned R=1u<<14, W=1u<<15, mask=R-1;
    void touch(size_t index, std::vector<uint16_t> &cells,size_t offset,size_t n,bool store) {
        (store ? write : read).add(n);
        if (sink) sink(lane,"heap",index,offset,n,store);
        unsigned id=lane+1;
        for (size_t j=offset;j<offset+n;++j) {
            auto &cell=cells[j];
            unsigned prior=cell & mask;
            if (!cell) {
                cell=id | (store ? W : R);
                ++(store ? distinctWrite : distinctRead);
            } else if (prior==id) {
                if (store && !(cell&W)) { cell|=W; ++distinctWrite; }
                if (!store && !(cell&R)) { cell|=R; ++distinctRead; }
            } else if (cell&W) {
                throw Conflict(store ? "WAW" : "RAW",index,j,prior,lane);
            } else if (store) {
                throw Conflict("WAR",index,j,prior,lane);
            } else if (prior) {
                cell=R;
                ++shared;
            }
        }
    }
};
struct Region {
    Addr base;
    std::vector<Byte> bytes, written;
    std::vector<uint16_t> owners;
    bool contains(Addr p, size_t n) const {
        return n <= bytes.size() && p-base <= bytes.size()-n;
    }
};
struct Heap {
    std::vector<Region> regions;
    Access access;
    bool tracking=false;
    void beginGrid(Access::Sink sink=nullptr) {
        if (tracking) throw std::runtime_error("nested grid");
        access={};
        access.sink=sink;
        for (auto &r : regions) r.owners.assign(r.bytes.size(),0);
        tracking=true;
    }
    void selectLane(unsigned lane) {
        if (!tracking || lane>=Access::mask) throw std::runtime_error("invalid lane");
        access.lane=lane;
    }
    void wait() {
        if (!tracking) throw std::runtime_error("missing grid");
        tracking=false;
    }
    void add(const void *p, size_t n) {
        Addr base = uintptr_t(p);
        if (!n || base < (1ull<<44)+(1ull<<24) || base+n < base)
            throw std::runtime_error("bad allocation");
        for (auto &r : regions)
            if (r.base < base+n && base < r.base+r.bytes.size())
                throw std::runtime_error("overlapping allocation");
        auto first = static_cast<const Byte *>(p);
        regions.push_back({base,{first,first+n},std::vector<Byte>(n),{}});
    }
    Region &find(Addr a, size_t n) {
        for (auto &r : regions) if (r.contains(a,n)) return r;
        throw std::runtime_error("address outside heap");
    }
    const Byte *read(Addr a, size_t n) {
        auto &r=find(a,n);
        if (tracking) access.touch(&r-regions.data(),r.owners,a-r.base,n,false);
        return r.bytes.data()+(a-r.base);
    }
    Byte *write(Addr a, size_t n) {
        auto &r=find(a,n);
        if (tracking) access.touch(&r-regions.data(),r.owners,a-r.base,n,true);
        std::memset(r.written.data()+(a-r.base),1,n);
        return r.bytes.data()+(a-r.base);
    }
    // Host transfers publish only replayed data.
    void copy(void *dst, const void *src, size_t n) {
        std::memmove(write(uintptr_t(dst),n),read(uintptr_t(src),n),n);
    }
    void clearWrites() {
        for (auto &r : regions) {
            if (std::memchr(r.written.data(),1,r.written.size()))
                throw std::runtime_error("unexpected write outside checked outputs");
            std::fill(r.written.begin(),r.written.end(),0);
        }
    }
};

struct Local {
    std::vector<Byte> bytes, valid;
    Access &access;
    Local(size_t n, Access &stats) : bytes(n), valid(n), access(stats) {}
    void check(Addr a, size_t n) const {
        if (n > bytes.size() || a > bytes.size()-n) throw std::runtime_error("local bounds");
    }
    const Byte *read(Addr a, size_t n) const {
        check(a,n);
        access.local(a,n,false);
        if (std::memchr(valid.data()+a,0,n)) throw std::runtime_error("missing local store");
        return bytes.data()+a;
    }
    Byte *write(Addr a, size_t n) {
        check(a,n);
        access.local(a,n,true);
        std::memset(valid.data()+a,1,n);
        return bytes.data()+a;
    }
};

template<class T> inline T load(const Byte *p) {
    T value;
    std::memcpy(&value,p,sizeof(T));
    return value;
}
template<class T> inline void store(Byte *p,T v) { std::memcpy(p,&v,sizeof(T)); }
inline Addr reverseBits(Addr v) {
    Addr out=0;
    for (unsigned i=0;i<64;++i) { out=(out<<1)|(v&1); v>>=1; }
    return out;
}
using Kernel = void(Heap &,const Byte *,uint32_t,uint32_t);
} // namespace native
