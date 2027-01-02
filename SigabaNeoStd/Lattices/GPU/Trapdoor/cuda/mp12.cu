#include "perturb.cuh"

namespace sigaba::mp12 {

cudaError_t prepare(const Parameters &cfg, Key *key, const uint64_t *coins, cudaStream_t stream) {
    if (!key || !coins) return cudaErrorInvalidValue;
    // Initialize the complete status record, including tail padding exposed
    // by a whole-struct download. No large operand buffer needs clearing.
    auto status = cudaMemsetAsync(cfg.row_bound(key), 0, 16, stream);
    if (status != cudaSuccess) return status;
    unsigned N = cfg.N;
    size_t M = cfg.sampling.columns;
    for (unsigned i = 0; i < 2; ++i)
        roots_kernel<<<dim3(blocks(N),2),threads,0,stream>>>(cfg,key,cfg.scratch[i],i);
    // The transformed secret for one public prime is temporary. Its storage
    // is reused across the basis and wiped before stream-ordered release.
    uint64_t *temp;
    size_t bytes = 8*M*cfg.cells();
    status = cudaMallocAsync(&temp,bytes,stream);
    if (status != cudaSuccess) return status;
    for (const auto &tower : cfg.towers) {
        roots_kernel<<<dim3(blocks(N),2),threads,0,stream>>>(cfg,key,tower.mod,2+tower.index);
        uniform_kernel<<<linear_grid(M*cfg.cells()),threads,0,stream>>>(cfg,tower,key,coins,temp);
        auto row = cfg.a(key)+size_t(tower.index)*N;
        auto right = row+size_t(M)*cfg.P*N;
        public_ntt<true>(cfg,key,tower,row,M,cfg.P,stream);
        public_ntt<true>(cfg,key,tower,temp,cfg.W*M,1,stream);
        public_dot(cfg,tower,row,temp,right,cfg.W,M,cfg.P,stream);
        subtract_kernel<<<blocks(cfg.cells()),threads,0,stream>>>(cfg,tower,right);
    }
    status = cudaMemsetAsync(temp,0,bytes,stream);
    auto released = cudaFreeAsync(temp,stream);
    if (status != cudaSuccess) return status;
    if (released != cudaSuccess) return released;
    Pair t{cfg.t(key, 0), cfg.t(key, 1)};
    ntt<true>(cfg, key, cfg.W*M, t, t, stream);
    // If a Gram coefficient might wrap at q/2, form and invert both
    // limbs. Otherwise keep the main transform in place across the norm.
    const bool wide = cfg.wide_gram();
    Pair src{cfg.t(key,0),wide ? cfg.t(key,1) : nullptr};
    Pair g{cfg.gram(key,0),wide ? cfg.gram(key,1) : nullptr};
    Pair h = wide ? g : Pair{cfg.gram(key,1)};
    multiply(cfg, src, src, g, cfg.W, M, cfg.W, stream, Op::conjugate, true);
    identity_kernel<<<dim3(blocks(N), cfg.W, 1+wide), threads, 0, stream>>>(cfg, cfg.gram(key,0));
    ntt<false>(cfg, key, cfg.W*cfg.W, g, h, stream);
    norm_kernel<<<cfg.W, threads, 0, stream>>>(cfg, key);
    ntt<true>(cfg, key, cfg.W*cfg.W, h, h, stream, !wide);
    return cudaGetLastError();
}

cudaError_t propose(const Parameters &cfg, const Key *key, Proposal *draw, Work *work,
                    const uint64_t *coins, cudaStream_t stream) {
    if (!key || !draw || !work || !coins) return cudaErrorInvalidValue;
    unsigned N = cfg.N;
    size_t M = cfg.sampling.columns;
    auto s = cudaMemsetAsync(cfg.draw_status(draw), 0, 16, stream);
    if (s != cudaSuccess) return s;
    white_kernel<<<linear_grid(cfg.coords(),2*white_per_warp), 64, 0, stream>>>(cfg, coins, draw);
    auto public_p = reinterpret_cast<uint64_t *>(cfg.left(work,0));
    for (const auto &tower : cfg.towers) {
        public_lift_kernel<<<linear_grid(cfg.coords()),threads,0,stream>>>(cfg,draw,public_p,tower.mod.p);
        public_ntt<true>(cfg,key,tower,public_p,cfg.D,1,stream);
        auto dst = cfg.ap(draw)+size_t(tower.index)*N;
        public_dot(cfg,tower,cfg.a(key)+size_t(tower.index)*N,public_p,dst,1,cfg.D,1,stream);
        public_ntt<false>(cfg,key,tower,dst,1,1,stream);
    }
    lift_kernel<<<linear_grid(cfg.coords()), threads, 0, stream>>>(cfg, draw, work);
    Pair a{cfg.left(work, 0), cfg.left(work, 1)}, b{cfg.right(work, 0), cfg.right(work, 1)};
    ntt<true>(cfg, key, size_t(cfg.D)*cfg.components, a, a, stream);
    // X* p = T* p_top + p_bottom. Read the conjugate in place and let
    // the same upstream product add the bottom block in the transform domain.
    Pair bottom{a.lo + cfg.components*M*N, a.hi + cfg.components*M*N};
    multiply(cfg, {cfg.t(key, 0), cfg.t(key, 1)}, a, b, cfg.W, M, cfg.components, stream,
             Op::conjugate, false, bottom);
    ntt<false>(cfg, key, cfg.W*cfg.components, b, b, stream);
    norm_v_kernel<<<cfg.tiles, threads, 0, stream>>>(cfg, draw, work);
    decision_kernel<true><<<1, threads, 0, stream>>>(cfg, key, draw, work, coins+cfg.white_words, 0);
    return cudaGetLastError();
}

// Only when the preceding status is refine. Reuse that same draw, workspace
// and comparison coin. No fresh randomness is taken on this branch.
cudaError_t refine_once(const Parameters &cfg, const Key *key, Proposal *draw, Work *work, unsigned round,
                        cudaStream_t stream) {
    if (!key || !draw || !work || !round || round > cfg.sampling.refinements)
        return cudaErrorInvalidValue;
    Pair a{cfg.left(work, 0), cfg.left(work, 1)}, b{cfg.right(work, 0), cfg.right(work, 1)};
    if (round == 1) init_digits_kernel<<<cfg.tiles, threads, 0, stream>>>(cfg, draw, work);
    ntt<true>(cfg, key, cfg.W*planes, a, a, stream);
    multiply(cfg, {cfg.gram(key, 0), cfg.gram(key, 1)}, a, b, cfg.W, cfg.W, planes, stream);
    ntt<false>(cfg, key, cfg.W*planes, b, b, stream);
    advance_kernel<<<cfg.tiles, threads, 0, stream>>>(cfg, work);
    dot_kernel<<<dim3(cfg.tiles, planes), threads, 0, stream>>>(cfg, draw, work);
    decision_kernel<false><<<1, threads, 0, stream>>>(cfg, key, draw, work, cfg.comparison(work), round);
    return cudaGetLastError();
}

cudaError_t finish(const Parameters &cfg, const Key *key, const Proposal *draw, Work *work,
                   const uint64_t *target, const uint64_t *coins, Output *out,
                   cudaStream_t stream) {
    if (!key || !draw || !work || !target || !coins || !out) return cudaErrorInvalidValue;
    auto status = cudaMemsetAsync(cfg.out_status(out), 0, 8, stream);
    if (status != cudaSuccess) return status;
    unsigned N = cfg.N;
    size_t M = cfg.sampling.columns;
    for (const auto &tower : cfg.towers)
        gadget_kernel<<<(N+7)/8,64,0,stream>>>(cfg,tower,draw,target,coins,work,out);
    Pair z{cfg.right(work, 0), cfg.corrections == 2 ? cfg.right(work, 1) : nullptr};
    Pair az{cfg.left(work, 0), cfg.corrections == 2 ? cfg.left(work, 1) : nullptr};
    Pair t{cfg.t(key, 0), cfg.corrections == 2 ? cfg.t(key, 1) : nullptr};
    ntt<true>(cfg, key, cfg.W, z, z, stream);
    multiply(cfg, t, z, az, M, cfg.W, 1, stream, Op::transpose);
    ntt<false>(cfg, key, M, az, az, stream);
    finish_kernel<<<linear_grid(cfg.coords()), threads, 0, stream>>>(cfg, draw, work, out);
    return cudaGetLastError();
}

} // namespace sigaba::mp12
