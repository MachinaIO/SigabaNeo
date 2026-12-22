#include "Internal.h"
#ifdef SIGABA_GPU_BACKEND_HIP
int hip_add(SigabaGpuGraph*g,SigabaPtxFunction*f,dim3 grid,dim3 block,unsigned sm,int coop,void**args){
    if(coop)return failure(-1,"HIP cooperative launch");
    hipKernelNodeParams k{};
    k.func=(void*)f;k.gridDim=grid;k.blockDim=block;k.sharedMemBytes=sm;k.kernelParams=args;
    auto prev=g->tail;
    TRY(hipGraphAddKernelNode(&g->tail,g->raw,prev?&prev:nullptr,prev?1:0,&k));
    return 0;
}
#endif
