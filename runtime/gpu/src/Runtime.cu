#include "SigabaKernel.h"
#include <cstring>
#include <cstdio>
#include <string>
#include <algorithm>
#include <new>
#include "Internal.h"

static thread_local std::string last;
int failure(int code,const char *expr){
    last=std::string(expr)+" failed: "+std::to_string(code);
    return code;
}
int sigaba_gpu_last_error(char*b,size_t n){return snprintf(b,n,"%s",last.c_str());}
int sigaba_gpu_device_count(int32_t*n){TRY(sigabaGpuGetDeviceCount(n));return 0;}
int sigaba_gpu_device_info(int32_t d,SigabaGpuDeviceInfo*i){
    sigabaGpuDeviceProp p{};
    TRY(sigabaGpuSetDevice(d));
    TRY(sigabaGpuGetDeviceProperties(&p,d));
    TRY(sigabaGpuDriverGetVersion(&i->driver_version));
    TRY(sigabaGpuRuntimeGetVersion(&i->runtime_version));
    TRY(sigabaGpuMemGetInfo(&i->free_global_mem,&i->total_global_mem));
    i->device_id=d;i->compute_major=p.major;i->compute_minor=p.minor;
    snprintf(i->name,sizeof i->name,"%.127s",p.name);
    for(int k=0;k<16;k++) snprintf(i->uuid+2*k,3,"%02x",(unsigned char)p.uuid.bytes[k]);
    return 0;
}
int sigaba_gpu_context_create(int32_t d,SigabaGpuContext**out){
    TRY(sigabaGpuSetDevice(d));
    sigabaGpuStream_t s;
    TRY(sigabaGpuStreamCreateWithFlags(&s,sigabaGpuStreamNonBlocking));
    *out=new SigabaGpuContext{d,s};return 0;
}
void sigaba_gpu_context_destroy(SigabaGpuContext*c){sigabaGpuStreamDestroy(c->stream);delete c;}
int sigaba_gpu_malloc(SigabaGpuContext*c,uint64_t n,uint64_t*p){TRY(sigabaGpuSetDevice(c->id));TRY(sigabaGpuMalloc((void**)p,n));return 0;}
int sigaba_gpu_free(SigabaGpuContext*c,uint64_t p){TRY(sigabaGpuSetDevice(c->id));TRY(sigabaGpuFree((void*)p));return 0;}
int sigaba_gpu_host_alloc_mapped(SigabaGpuContext*c,uint64_t n,void**p,uint64_t*d){
    TRY(sigabaGpuSetDevice(c->id));TRY(sigabaGpuHostAlloc(p,n,sigabaGpuHostAllocMapped));
    auto e=sigabaGpuHostGetDevicePointer((void**)d,*p,0);
    if(e) sigabaGpuFreeHost(*p);
    return e;
}
int sigaba_gpu_host_free(void*p){return sigabaGpuFreeHost(p);}
int sigaba_gpu_event_create(void **event) {
    sigabaGpuEvent_t e;
    TRY(sigabaGpuEventCreateWithFlags(&e, sigabaGpuEventDisableTiming));
    *event = e;
    return 0;
}
int sigaba_gpu_event_record(SigabaGpuContext *ctx, void *event) {
    TRY(sigabaGpuEventRecord(static_cast<sigabaGpuEvent_t>(event), ctx->stream));
    return 0;
}
int sigaba_gpu_event_wait(void *event) {
    TRY(sigabaGpuEventSynchronize(static_cast<sigabaGpuEvent_t>(event)));
    return 0;
}
void sigaba_gpu_event_destroy(void *event) {
    sigabaGpuEventDestroy(static_cast<sigabaGpuEvent_t>(event));
}
int sigaba_gpu_sync(SigabaGpuContext*c){TRY(sigabaGpuStreamSynchronize(c->stream));return 0;}
int sigaba_gpu_memcpy_h2d(SigabaGpuContext*c,uint64_t d,const void*s,uint64_t n){TRY(sigabaGpuMemcpyAsync((void*)d,s,n,sigabaGpuMemcpyHostToDevice,c->stream));return 0;}
int sigaba_gpu_memcpy_d2h(SigabaGpuContext*c,void*d,uint64_t s,uint64_t n){TRY(sigabaGpuMemcpyAsync(d,(void*)s,n,sigabaGpuMemcpyDeviceToHost,c->stream));return 0;}
int sigaba_gpu_memcpy_d2d(SigabaGpuContext*c,uint64_t d,uint64_t s,uint64_t n){TRY(sigabaGpuMemcpyAsync((void*)d,(void*)s,n,sigabaGpuMemcpyDeviceToDevice,c->stream));return 0;}
int sigaba_gpu_memset(SigabaGpuContext*c,uint64_t d,uint8_t v,uint64_t n){TRY(sigabaGpuMemsetAsync((void*)d,v,n,c->stream));return 0;}

#ifdef SIGABA_GPU_BACKEND_HIP
#define cuModuleLoadData hipModuleLoadData
#define cuModuleUnload hipModuleUnload
#define cuModuleGetFunction hipModuleGetFunction
#define cuLaunchKernel hipModuleLaunchKernel
#define CUfunction hipFunction_t
#define CUmodule hipModule_t
#else
#include <cuda.h>
#endif
int sigaba_gpu_module_load_ptx(SigabaGpuContext*c,const void*b,size_t n,SigabaPtxModule**m){
    TRY(sigabaGpuSetDevice(c->id));
    std::string image((const char*)b,n);
#ifndef SIGABA_GPU_BACKEND_HIP
    if(image.find('\0')!=std::string::npos || image.find(".version")==std::string::npos) return failure(-1,"PTX text");
#endif
    TRY(cuModuleLoadData((CUmodule*)m,image.c_str()));return 0;
}
void sigaba_gpu_module_unload(SigabaPtxModule*m){cuModuleUnload((CUmodule)m);}
int sigaba_gpu_module_get_function(SigabaPtxModule*m,const char*s,SigabaPtxFunction**f){
    TRY(cuModuleGetFunction((CUfunction*)f,(CUmodule)m,s));return 0;
}
int sigaba_gpu_launch_abi_v1(SigabaGpuContext*c,LAUNCH,ARGS){
    void *args[]={&p,&i,&o,&s,&r,&t};
#ifndef SIGABA_GPU_BACKEND_HIP
    if(coop){TRY(cuLaunchCooperativeKernel((CUfunction)f,x,y,z,a,b,h,sm,c->stream,args));return 0;}
#else
    if(coop)return failure(-1,"HIP cooperative launch");
#endif
    TRY(cuLaunchKernel((CUfunction)f,x,y,z,a,b,h,sm,c->stream,args,nullptr));return 0;
}
int sigaba_gpu_graph_create(SigabaGpuContext*c,SigabaGpuGraph**g){
    TRY(sigabaGpuSetDevice(c->id));sigabaGpuGraph_t raw;
    TRY(sigabaGpuGraphCreate(&raw,0));*g=new SigabaGpuGraph{raw,nullptr};return 0;
}
void sigaba_gpu_graph_destroy(SigabaGpuGraph*g){sigabaGpuGraphDestroy(g->raw);delete g;}
int sigaba_gpu_graph_add_abi_v1_node(SigabaGpuGraph*g,LAUNCH,ARGS){
    void *args[]={&p,&i,&o,&s,&r,&t};
    auto prev=g->tail;
#ifdef SIGABA_GPU_BACKEND_HIP
    return hip_add(g,f,dim3(x,y,z),dim3(a,b,h),sm,coop,args);
#else
    CUDA_KERNEL_NODE_PARAMS k{};
    k.func=(CUfunction)f;k.gridDimX=x;k.gridDimY=y;k.gridDimZ=z;
    k.blockDimX=a;k.blockDimY=b;k.blockDimZ=h;k.sharedMemBytes=sm;k.kernelParams=args;
    TRY(cuGraphAddKernelNode(&g->tail,g->raw,prev?&prev:nullptr,prev?1:0,&k));
    if(coop){CUkernelNodeAttrValue v{};v.cooperative=1;TRY(cuGraphKernelNodeSetAttribute(g->tail,CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE,&v));}
    return 0;
#endif
}
int sigaba_gpu_graph_add_memset_zero(SigabaGpuGraph*g,uint64_t d,uint64_t n){
    sigabaGpuMemsetParams p{};p.dst=(void*)d;p.width=n;p.height=1;p.elementSize=1;
    auto prev=g->tail;
    TRY(sigabaGpuGraphAddMemsetNode(&g->tail,g->raw,prev?&prev:nullptr,prev?1:0,&p));return 0;
}
int sigaba_gpu_graph_add_memcpy_d2d(SigabaGpuGraph*g,uint64_t d,uint64_t s,uint64_t n){
    auto prev=g->tail;
    TRY(sigabaGpuGraphAddMemcpyNode1D(&g->tail,g->raw,prev?&prev:nullptr,prev?1:0,(void*)d,(void*)s,n,sigabaGpuMemcpyDeviceToDevice));return 0;
}
int sigaba_gpu_graph_instantiate(SigabaGpuContext*,SigabaGpuGraph*g,SigabaGpuGraphExec**e){
#ifdef SIGABA_GPU_BACKEND_HIP
    TRY(hipGraphInstantiate((hipGraphExec_t*)e,g->raw,nullptr,nullptr,0));
#else
    TRY(cudaGraphInstantiate((cudaGraphExec_t*)e,g->raw,0));
#endif
    return 0;
}
int sigaba_gpu_graph_launch(SigabaGpuContext*c,SigabaGpuGraphExec*e){TRY(sigabaGpuGraphLaunch((sigabaGpuGraphExec_t)e,c->stream));return 0;}
void sigaba_gpu_graph_exec_destroy(SigabaGpuGraphExec*e){sigabaGpuGraphExecDestroy((sigabaGpuGraphExec_t)e);}


extern "C" void sigaba_gpu_graph_new_lane(SigabaGpuGraph*g){g->tail=nullptr;}
int sigaba_gpu_activate(SigabaGpuContext*c){TRY(sigabaGpuSetDevice(c->id));return 0;}
