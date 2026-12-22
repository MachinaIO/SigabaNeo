#pragma once

// Domain-agnostic kernel ABI (ABI v1) for SigabaNeo runtime.
// Contiguous byte views matching Lean `AbiLayout` and x86-64/PTX ABI v1.

#include <stddef.h>
#include <stdint.h>

#include "GpuPlatform.h"

#ifdef __cplusplus
extern "C" {
#endif

// Verified 16-byte device/host descriptor passed directly to ABI v1 x86-64 and PTX opcodes.
struct SigabaRawView {
    uint64_t ptr;
    uint64_t len;
};

// Host-side plan/binding descriptor (24 bytes), packed into `SigabaRawView` arrays
// in a plan-owned device descriptor table at bind time.
struct SigabaBufferView {
    uint64_t address;
    uint64_t byte_len;
    uint32_t binding;         // Binding slot resolved into device descriptor table at bind time
    uint32_t reserved;
};

enum SigabaGraphPatchTarget {
    SIGABA_GRAPH_PATCH_KERNEL_ARG_FIELD = 0,
    SIGABA_GRAPH_PATCH_MEMCPY_SRC = 1,
    SIGABA_GRAPH_PATCH_MEMCPY_DST = 2,
    SIGABA_GRAPH_PATCH_MEMSET_DST = 3,
};

struct SigabaGraphPatch {
    void    *node;
    uint32_t target;          // KERNEL_ARG_FIELD | MEMCPY_SRC | MEMCPY_DST | MEMSET_DST
    uint32_t argument_index;
    uint32_t byte_offset;
    uint32_t byte_count;
    uint32_t binding_index;
    uint64_t address_addend;
};

struct SigabaKernelLaunch {
    void     *context;
    void     *stream;
    int32_t   physical_device;
    uint32_t  input_count;
    uint32_t  output_count;
    uint32_t  reserved;
    uint64_t  tile_start;
    uint64_t  tile_len;
    const struct SigabaBufferView *operands;   // inputs[0..input_count], outputs[0..output_count]
    void     *scratch;
    uint64_t  scratch_bytes;
    uint32_t  scratch_binding;
    const uint8_t *coins;                      // Explicit fair-coin buffer (NULL if coin_bytes == 0)
    uint64_t  coin_bytes;
    uint32_t  coins_binding;
    uint32_t *status;
    uint32_t  status_binding;
    const uint64_t *parameters;
    uint64_t  parameter_count;
};

// ABI v1 CPU entry signature (SysV AMD64: rdi, rsi, rdx, rcx, r8, r9; returns rax = 0).
typedef uint64_t (*SigabaCpuOpcodeFn)(
    const uint64_t *params,
    const struct SigabaRawView *in_views,
    const struct SigabaRawView *out_views,
    uint8_t *scratch,
    const uint8_t *coins,
    uint32_t *status);

// Multi-entry GPU callback signature (Stage 1 host-trusted glue).
typedef int (*SigabaGpuCallbackEntry)(const struct SigabaKernelLaunch *launch);

// Runtime FFI entry points implemented in runtime/gpu/src/Runtime.cu.
typedef struct SigabaGpuContext SigabaGpuContext;
typedef struct SigabaPtxModule SigabaPtxModule;
typedef struct SigabaPtxFunction SigabaPtxFunction;
typedef struct SigabaGpuGraph SigabaGpuGraph;
typedef struct SigabaGpuGraphExec SigabaGpuGraphExec;

struct SigabaGpuDeviceInfo {
    int32_t device_id;
    int32_t driver_version;
    int32_t runtime_version;
    int32_t compute_major;
    int32_t compute_minor;
    uint64_t total_global_mem;
    uint64_t free_global_mem;
    char uuid[64];
    char name[128];
};

// Control-loop descriptor for NativeConditional WHILE prologue/epilogue.
struct SigabaLoopControlSpec {
    uint64_t max_iters;
    int32_t  is_until;          // 0 = counted Loop, 1 = bounded retry Until, 2 = one host-scheduled attempt
    uint32_t flag_bytes;        // 1 or 8 when is_until == 1
    uint64_t flag_device_ptr;   // Device address of Until stop flag
    uint64_t coin_bytes;        // Per-iteration coin slice length (0 if deterministic)
    uint64_t coins_stream_ptr;  // Device buffer of max_iters * coin_bytes
    uint64_t coins_slot_ptr;    // Fixed-address device coins buffer passed to body kernel
    uint64_t call_status_ptr;   // Fixed-address 4-byte status slot zeroed each iteration
    uint64_t loop_status_ptr;   // Enclosing aggregate 4-byte status slot
    uint64_t iter_counter_ptr;  // Device u64 iteration counter
    uint64_t views;
    uint64_t increments;
    uint64_t count;
};

int sigaba_gpu_activate(SigabaGpuContext *ctx);
void sigaba_gpu_graph_new_lane(SigabaGpuGraph *graph);
int sigaba_gpu_last_error(char *buf, size_t buf_len);
int sigaba_gpu_device_count(int32_t *count);
int sigaba_gpu_device_info(int32_t device_id, struct SigabaGpuDeviceInfo *info);
int sigaba_gpu_context_create(int32_t device_id, SigabaGpuContext **out_ctx);
void sigaba_gpu_context_destroy(SigabaGpuContext *ctx);

int sigaba_gpu_malloc(SigabaGpuContext *ctx, uint64_t bytes, uint64_t *out_ptr);
int sigaba_gpu_free(SigabaGpuContext *ctx, uint64_t ptr);
int sigaba_gpu_host_alloc_mapped(SigabaGpuContext *ctx, uint64_t bytes, void **out_host_ptr, uint64_t *out_dev_ptr);
int sigaba_gpu_host_free(void *host_ptr);
int sigaba_gpu_memcpy_h2d(SigabaGpuContext *ctx, uint64_t dst_dev, const void *src_host, uint64_t bytes);
int sigaba_gpu_memcpy_d2h(SigabaGpuContext *ctx, void *dst_host, uint64_t src_dev, uint64_t bytes);
int sigaba_gpu_memcpy_d2d(SigabaGpuContext *ctx, uint64_t dst_dev, uint64_t src_dev, uint64_t bytes);
int sigaba_gpu_memset(SigabaGpuContext *ctx, uint64_t dst_dev, uint8_t value, uint64_t bytes);
int sigaba_gpu_event_create(void **event);
int sigaba_gpu_event_record(SigabaGpuContext *ctx, void *event);
int sigaba_gpu_event_wait(void *event);
void sigaba_gpu_event_destroy(void *event);
int sigaba_gpu_sync(SigabaGpuContext *ctx);

// CUDA Driver API PTX module loading (exact verified .ptx text, zero nvcc recompilation).
// On HIP, loads HSACO code objects (uncertified path).
int sigaba_gpu_module_load_ptx(
    SigabaGpuContext *ctx,
    const void *ptx_bytes,
    size_t ptx_len,
    SigabaPtxModule **out_mod);
void sigaba_gpu_module_unload(SigabaPtxModule *mod);
int sigaba_gpu_module_get_function(
    SigabaPtxModule *mod,
    const char *symbol,
    SigabaPtxFunction **out_fn);

// Direct ABI v1 PTX launch (6 `.param .u64` pointers).
int sigaba_gpu_launch_abi_v1(
    SigabaGpuContext *ctx,
    SigabaPtxFunction *fn,
    uint32_t grid_x, uint32_t grid_y, uint32_t grid_z,
    uint32_t block_x, uint32_t block_y, uint32_t block_z,
    uint32_t shared_bytes,
    int32_t cooperative,
    uint64_t params_ptr,
    uint64_t in_views_ptr,
    uint64_t out_views_ptr,
    uint64_t scratch_ptr,
    uint64_t coins_ptr,
    uint64_t status_ptr);

// CUDA Graph / HIP Graph construction and replay with ABI v1 PTX kernel nodes.
int sigaba_gpu_graph_create(SigabaGpuContext *ctx, SigabaGpuGraph **out_graph);
void sigaba_gpu_graph_destroy(SigabaGpuGraph *graph);
int sigaba_gpu_graph_add_abi_v1_node(
    SigabaGpuGraph *graph,
    SigabaPtxFunction *fn,
    uint32_t grid_x, uint32_t grid_y, uint32_t grid_z,
    uint32_t block_x, uint32_t block_y, uint32_t block_z,
    uint32_t shared_bytes,
    int32_t cooperative,
    uint64_t params_ptr,
    uint64_t in_views_ptr,
    uint64_t out_views_ptr,
    uint64_t scratch_ptr,
    uint64_t coins_ptr,
    uint64_t status_ptr);
int sigaba_gpu_graph_add_memset_zero(
    SigabaGpuGraph *graph,
    uint64_t dst_dev,
    uint64_t bytes);
int sigaba_gpu_graph_add_memcpy_d2d(
    SigabaGpuGraph *graph,
    uint64_t dst_dev,
    uint64_t src_dev,
    uint64_t bytes);
int sigaba_gpu_graph_add_control_loop(
    SigabaGpuGraph *graph,
    const struct SigabaLoopControlSpec *spec,
    SigabaPtxFunction *body_fn,
    uint32_t grid_x, uint32_t grid_y, uint32_t grid_z,
    uint32_t block_x, uint32_t block_y, uint32_t block_z,
    uint32_t shared_bytes,
    int32_t cooperative,
    uint64_t params_ptr,
    uint64_t in_views_ptr,
    uint64_t out_views_ptr,
    uint64_t scratch_ptr);
int sigaba_gpu_graph_instantiate(
    SigabaGpuContext *ctx,
    SigabaGpuGraph *graph,
    SigabaGpuGraphExec **out_exec);
int sigaba_gpu_graph_launch(SigabaGpuContext *ctx, SigabaGpuGraphExec *exec);
void sigaba_gpu_graph_exec_destroy(SigabaGpuGraphExec *exec);

// Built-in device-side status reduction (fault 2 > abort 1 > ok 0) and Loop/Until control kernels.
int sigaba_gpu_reduce_status_max(
    SigabaGpuContext *ctx,
    uint64_t dst_status_ptr,
    const uint64_t *src_status_ptrs,
    size_t count);
int sigaba_gpu_eval_until_step(
    SigabaGpuContext *ctx,
    const struct SigabaLoopControlSpec *spec,
    int32_t *out_should_continue);
int sigaba_gpu_supports_native_conditional(void);

#ifdef __cplusplus
}
#endif
