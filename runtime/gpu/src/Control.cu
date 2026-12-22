#include "Internal.h"
using Spec=SigabaLoopControlSpec;
__device__ bool advance(Spec q){
    unsigned status=*(unsigned*)q.call_status_ptr;
    auto n=++*(uint64_t*)q.iter_counter_ptr;
    bool stop=q.is_until && !status && (q.flag_bytes==1?*(uint8_t*)q.flag_device_ptr:*(uint64_t*)q.flag_device_ptr);
    unsigned publish=status>=2?2:q.is_until?(!stop && n>=q.max_iters):status;
    atomicMax((unsigned*)q.loop_status_ptr,publish);
    return status<2 && !stop && n<q.max_iters;
}
__global__ void step(Spec q,int *more){*more=advance(q);}
__global__ void reduce(unsigned*d,uint64_t s){atomicMax(d,min(2u,*(unsigned*)s));}
int sigaba_gpu_reduce_status_max(SigabaGpuContext*c,uint64_t d,const uint64_t*s,size_t n){
    for(size_t i=0;i<n;i++)reduce<<<1,1,0,c->stream>>>((unsigned*)d,s[i]);
    return sigabaGpuGetLastError();
}
int sigaba_gpu_eval_until_step(SigabaGpuContext*c,const Spec*q,int*more){
    int *tmp;
    TRY(sigabaGpuMalloc((void**)&tmp,4));
    step<<<1,1,0,c->stream>>>(*q,tmp);
    int e=sigaba_gpu_memcpy_d2h(c,more,(uint64_t)tmp,4);
    if(!e)e=sigaba_gpu_sync(c);
    sigabaGpuFree(tmp);return e;
}
__global__ void prepare(Spec q){
    *(unsigned*)q.call_status_ptr=0;
    if (*(uint64_t*)q.iter_counter_ptr != 0) {
        for (uint64_t j=0;j<q.count;j++)
            ((SigabaRawView*)q.views)[j].ptr += ((uint64_t*)q.increments)[j];
    }
    for(uint64_t j=0;j<q.coin_bytes;j++)
        ((uint8_t*)q.coins_slot_ptr)[j]=((uint8_t*)q.coins_stream_ptr)[*(uint64_t*)q.iter_counter_ptr*q.coin_bytes+j];
}
__global__ void finish_attempt(Spec q){advance(q);}
// Host replay owns one attempt. Its result is local until the host decides to stop.
static int add_attempt(SigabaGpuGraph*g,const Spec*q,LAUNCH,uint64_t p,uint64_t i,uint64_t o,uint64_t s){
#ifdef SIGABA_GPU_BACKEND_HIP
    hipKernelNodeParams k{};
    #define ADD_BUILTIN hipGraphAddKernelNode
#else
    cudaKernelNodeParams k{};
    #define ADD_BUILTIN cudaGraphAddKernelNode
#endif
    void* args[]={(void*)q};
    k.gridDim=k.blockDim=dim3(1);k.kernelParams=args;k.func=(void*)prepare;
    auto prev=g->tail;
    TRY(ADD_BUILTIN(&g->tail,g->raw,prev?&prev:nullptr,prev?1:0,&k));
    TRY(sigaba_gpu_graph_add_abi_v1_node(g,f,x,y,z,a,b,h,sm,coop,p,i,o,s,q->coins_slot_ptr,q->call_status_ptr));
    prev=g->tail;
    k.func=(void*)finish_attempt;
    TRY(ADD_BUILTIN(&g->tail,g->raw,&prev,1,&k));
    return 0;
}
#ifndef SIGABA_GPU_BACKEND_HIP
__global__ void finish(Spec q,cudaGraphConditionalHandle handle){
    cudaGraphSetConditional(handle,advance(q));
}
int sigaba_gpu_supports_native_conditional(){return 1;}
int sigaba_gpu_graph_add_control_loop(SigabaGpuGraph*g,const Spec*q,LAUNCH,uint64_t p,uint64_t i,uint64_t o,uint64_t s){
    if(!q->max_iters)return 0;
    if(q->is_until==2)return add_attempt(g,q,f,x,y,z,a,b,h,sm,coop,p,i,o,s);
    TRY(sigaba_gpu_graph_add_memset_zero(g,q->iter_counter_ptr,8));
    cudaGraphConditionalHandle handle;
    TRY(cudaGraphConditionalHandleCreate(&handle,g->raw,1,cudaGraphCondAssignDefault));
    cudaGraphNodeParams node{};
    node.type=cudaGraphNodeTypeConditional;
    node.conditional.handle=handle;node.conditional.type=cudaGraphCondTypeWhile;node.conditional.size=1;
    auto prev=g->tail;
    TRY(cudaGraphAddNode(&g->tail,g->raw,&prev,nullptr,1,&node));
    SigabaGpuGraph child{node.conditional.phGraph_out[0],nullptr};
    void*args[]={(void*)q,&handle};
    cudaKernelNodeParams k{};
    k.gridDim=k.blockDim=dim3(1);k.kernelParams=args;k.func=(void*)prepare;
    TRY(cudaGraphAddKernelNode(&child.tail,child.raw,nullptr,0,&k));
    TRY(sigaba_gpu_graph_add_abi_v1_node(&child,f,x,y,z,a,b,h,sm,coop,p,i,o,s,q->coins_slot_ptr,q->call_status_ptr));
    k.func=(void*)finish;
    cudaGraphNode_t end;
    TRY(cudaGraphAddKernelNode(&end,child.raw,&child.tail,1,&k));return 0;
}
#else
int sigaba_gpu_supports_native_conditional(){return 0;}
int sigaba_gpu_graph_add_control_loop(SigabaGpuGraph*g,const Spec*q,LAUNCH,uint64_t p,uint64_t i,uint64_t o,uint64_t s){
    return q->is_until==2 ? add_attempt(g,q,f,x,y,z,a,b,h,sm,coop,p,i,o,s) : -1;
}
#endif
