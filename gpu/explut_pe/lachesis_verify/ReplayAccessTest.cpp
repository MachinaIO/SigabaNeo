#include "ReplayMemory.h"
#include <array>
#include <iostream>
using namespace native;

static unsigned events;
static void record(unsigned, const char *,size_t,size_t,size_t,bool) { ++events; }
int main() {
    std::array<Byte,64> data{};
    Heap h;
    h.add(data.data(),data.size());
    Addr a=uintptr_t(data.data());
    auto reject=[&](const char *kind,auto sequence) {
        h.beginGrid();
        h.selectLane(0);
        try {
            sequence();
            throw std::runtime_error("missed conflict");
        } catch (const Conflict &e) {
            if (std::string(e.what()).find(std::string(kind)+" region=0 byte=15 ")!=0) throw;
            std::cout<<"rejected "<<e.what()<<"\n";
        }
        h.wait();
    };
    // Exactly one overlapping byte, including identical-value and partial stores.
    reject("WAW",[&]{ h.write(a,16); h.selectLane(1); h.write(a+15,2); });
    reject("RAW",[&]{ h.write(a,16); h.selectLane(2); h.read(a+15,8); });
    reject("WAR",[&]{ h.read(a,16); h.selectLane(3); h.write(a+15,8); });
    reject("WAR",[&]{ h.read(a,16); h.selectLane(1); h.read(a+15,8); h.write(a+15,1); });
    reject("RAW",[&]{ h.read(a,16); h.write(a+15,1); h.selectLane(1); h.read(a+15,8); });
    h.beginGrid(record);
    h.selectLane(0);
    h.read(a,16);
    h.write(a,8)[7]=19;
    if (h.read(a+4,4)[3]!=19) throw std::runtime_error("ordered read");
    h.write(a+7,1)[0]=17;
    h.selectLane(1);
    h.read(a+8,8);
    h.write(a+16,16);
    h.wait();
    if (events!=6 || h.access.shared!=8 || h.access.distinctRead!=16 ||
        h.access.distinctWrite!=24 || h.access.write.bytes!=25 || h.access.read.bytes!=28)
        throw std::runtime_error("incorrect footprint");
    h.beginGrid();
    h.selectLane(4);
    if (*h.read(a+7,1)!=17) throw std::runtime_error("published byte");
    h.wait();
    std::cout<<"ordered local reuse, shared reads, adjacent stores and wait passed\n";
}
