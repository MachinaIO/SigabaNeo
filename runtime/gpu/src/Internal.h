#pragma once
#include "SigabaKernel.h"
struct SigabaGpuContext { int id; sigabaGpuStream_t stream; };
struct SigabaGpuGraph { sigabaGpuGraph_t raw; sigabaGpuGraphNode_t tail; };
int failure(int,const char*);
#define TRY(expr) do { int rc=(expr); if(rc) return failure(rc,#expr); } while(0)
#define LAUNCH SigabaPtxFunction*f,uint32_t x,uint32_t y,uint32_t z,uint32_t a,uint32_t b,uint32_t h,uint32_t sm,int32_t coop
#define ARGS uint64_t p,uint64_t i,uint64_t o,uint64_t s,uint64_t r,uint64_t t
#ifdef SIGABA_GPU_BACKEND_HIP
int hip_add(SigabaGpuGraph*,SigabaPtxFunction*,dim3,dim3,unsigned,int,void**);
#endif
