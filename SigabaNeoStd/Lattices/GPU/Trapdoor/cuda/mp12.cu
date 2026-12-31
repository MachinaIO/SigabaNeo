#include "perturb.cuh"

namespace sigaba::mp12 {

static_assert(N % threads == 0 && (M+M*W)*N % (64*4) == 0);
static_assert(D*N % (white_per_warp*2) == 0);
static_assert(M*W < 65536 && W*W < 65536 && stride < 65536);

__global__ void combine_kernel(const uint32_t *src, uint32_t *dst) {
    unsigned i = blockIdx.x*blockDim.x + threadIdx.x;
    dst[i] = (uint64_t(src[i]) + (uint64_t(src[N+i]) << scale)) % q;
}

cudaError_t prepare(Key *key, const uint64_t *coins, cudaStream_t stream) {
    if (!key || !coins) return cudaErrorInvalidValue;
    // Initialize the complete status record, including tail padding exposed
    // by a whole-struct download. No large operand buffer needs clearing.
    auto status = cudaMemsetAsync(&key->row_bound, 0, sizeof(Key)-offsetof(Key,row_bound), stream);
    if (status != cudaSuccess) return status;
    roots_kernel<<<dim3(blocks(N), 2, 2), threads, 0, stream>>>(key);
    uniform_kernel<<<(M+M*W)*N/(64*4), 64, 0, stream>>>(key, coins);
    Pair t{key->t[0], key->t[1]};
    ntt<true>(key, W*M, t, t, stream);
    ntt<true>(key, M, {key->a}, {key->a}, stream);
    multiply({key->t[0]}, {key->a}, {key->a + M*N}, W, M, 1, stream);
    subtract_kernel<<<blocks(W*N), threads, 0, stream>>>(key->a+M*N);
    multiply({key->t[0]}, {key->t[0]}, {key->gram[0]}, W, M, W, stream, Op::conjugate, true);
    identity_kernel<<<dim3(blocks(N), W), threads, 0, stream>>>(key->gram[0]);
    ntt<false>(key, W*W, {key->gram[0]}, {key->gram[1]}, stream);
    norm_kernel<<<W, threads, 0, stream>>>(key);
    // Only the auxiliary limb still needs a forward transform. Use the second
    // twiddle table without retransferring or retransforming the first limb.
    RawNttBatch b{};
    b.source[0] = b.destination[0] = view(key->gram[1], W*W, 1, false, 1);
    b.twiddles[0] = key->roots[1][0].powers;
    b.shoup[0] = key->roots[1][0].shoup;
    raw_ntt_blocked_kernel<true, 4, uint32_t, RawNttMatrixSource>
        <<<dim3(1, W*W, 1), N/4, 2*N*sizeof(uint32_t), stream>>>
        (b, 1, N, N, 0, RawNttMatrixSource{0});
    return cudaGetLastError();
}

cudaError_t propose(const Key *key, Proposal *draw, Work *work,
                    const uint64_t *coins, cudaStream_t stream) {
    if (!key || !draw || !work || !coins) return cudaErrorInvalidValue;
    auto s = cudaMemsetAsync(&draw->status, 0, sizeof(Proposal)-offsetof(Proposal,status), stream);
    if (s != cudaSuccess) return s;
    white_kernel<<<D*N/(white_per_warp*2), 64, 0, stream>>>(coins, draw);
    lift_kernel<<<blocks(D*N), threads, 0, stream>>>(draw, work);
    Pair a{work->a[0], work->a[1]}, b{work->b[0], work->b[1]};
    ntt<true>(key, D*components, a, a, stream);
    // Precompute Ap before the target arrives, reusing both transforms of p.
    multiply({key->a}, {a.lo}, {b.lo}, 1, D, components, stream);
    if constexpr (components == 2) {
        combine_kernel<<<blocks(N), threads, 0, stream>>>(b.lo, draw->ap);
        ntt<false>(key, 1, {draw->ap}, {draw->ap}, stream);
    } else {
        ntt<false>(key, 1, {b.lo}, {draw->ap}, stream);
    }
    // X* p = T* p_top + p_bottom. Read the conjugate in place and let
    // the same mxx product add the bottom block in the transform domain.
    Pair bottom{a.lo + components*M*N, a.hi + components*M*N};
    multiply({key->t[0], key->t[1]}, a, b, W, M, components, stream,
             Op::conjugate, false, bottom);
    ntt<false>(key, W*components, b, b, stream);
    norm_v_kernel<<<tiles, threads, 0, stream>>>(draw, work);
    decision_kernel<true><<<1, threads, 0, stream>>>(key, draw, work, coins+white_words, 0);
    return cudaGetLastError();
}

// Only when the preceding status is refine. Reuse that same draw, workspace
// and comparison coin. No fresh randomness is taken on this branch.
cudaError_t refine_once(const Key *key, Proposal *draw, Work *work, unsigned round,
                        cudaStream_t stream) {
    if (!key || !draw || !work || !round || round > max_refinements)
        return cudaErrorInvalidValue;
    Pair a{work->a[0], work->a[1]}, b{work->b[0], work->b[1]};
    if (round == 1) init_digits_kernel<<<tiles, threads, 0, stream>>>(draw, work);
    ntt<true>(key, W*planes, a, a, stream);
    multiply({key->gram[0], key->gram[1]}, a, b, W, W, planes, stream);
    ntt<false>(key, W*planes, b, b, stream);
    advance_kernel<<<tiles, threads, 0, stream>>>(work);
    dot_kernel<<<dim3(tiles, planes), threads, 0, stream>>>(draw, work);
    decision_kernel<false><<<1, threads, 0, stream>>>(key, draw, work, work->comparison, round);
    return cudaGetLastError();
}

cudaError_t finish(const Key *key, const Proposal *draw, Work *work,
                   const uint32_t *target, const uint64_t *coins, Output *out,
                   cudaStream_t stream) {
    if (!key || !draw || !work || !target || !coins || !out) return cudaErrorInvalidValue;
    auto status = cudaMemsetAsync(&out->status, 0, sizeof(Output)-offsetof(Output,status), stream);
    if (status != cudaSuccess) return status;
    gadget_kernel<<<N*lanes/64, 64, 0, stream>>>(draw, target, coins, work, out);
    Pair z{work->b[0], corrections == 2 ? work->b[1] : nullptr};
    Pair az{work->a[0], corrections == 2 ? work->a[1] : nullptr};
    Pair t{key->t[0], corrections == 2 ? key->t[1] : nullptr};
    ntt<true>(key, W, z, z, stream);
    multiply(t, z, az, M, W, 1, stream, Op::transpose);
    ntt<false>(key, M, az, az, stream);
    finish_kernel<<<blocks(D*N), threads, 0, stream>>>(draw, work, out);
    return cudaGetLastError();
}

} // namespace sigaba::mp12
