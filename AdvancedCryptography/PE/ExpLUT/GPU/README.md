# ExpLUT GPU samplers

Import [`PE.ExpLUT.GPU`](../GPU.lean) in the AdvancedCryptography package.
The [catalog](cuda/mxx.json) binds two shared mxx IR identifiers to the
concrete ExpLUT encodings. Their key layouts, sampler circuits, CUDA tiles
and distribution proofs live together here. The standard library supplies
the [execution models and certificate definitions](../../../../docs/GPU.md#what-the-theorem-checks).

| Shared IR ID | Subcircuit in `AdvancedCryptography.ExpLUT.GPU` | Profile |
| --- | --- | --- |
| `mxx.trapdoor_sample` | [`Trapdoor.trapdoorSample`](Circuit/Trapdoor.lean) | Independent binary constant polynomials |
| `mxx.preimage_sample` | [`Preimage.preimageSample`](Circuit/Preimage.lean) | One uniform-box attempt with the master key and evaluated public matrix |

For each subcircuit `f`, `f_correct` proves agreement of `fGPU` and `f` for
every input and tape. The theorem `f_distribution` equates their joint
output laws. [Trapdoor readback](Circuit/Binary.lean) gives the uniform
binary matrix law. The [preimage controller](Circuit/Controller.lean)
uses the original coin and digit tiles with host packing, CRT reconstruction
and negacyclic arithmetic modulo `2^k - 1`. Rejection returns the zero key
and counts toward its probability. The [bridge](../GPU.lean) specializes
these laws to the project's dimensions and identifies the encoded
`keyGenLaw` and the independent `χT` matrix law.

## CUDA execution

The [coin](cuda/explut_coin.cu) and [digit](cuda/explut_digit.cu) entries
come from mxx `d71b6cdfa`. The coin certificate reuses the standard
[`WordOps.uniformIntervalSample`](../../../../SigabaNeoStd/Lattices/GPU/Circuit/ByteViews.lean)
subcircuit. Both tiles use only block-local indices. Extra grid blocks
would overwrite the same outputs.

The controller batches the residual dot products together and the
corrections together. For `P` polynomial products of degree `N` with
`w = ⌈k/16⌉` digits per coefficient, the [layout](Circuit/Ring.lean)
packs consecutive digit pairs into `⌈P N² w² / 256⌉` invocations per stage.
Only the last block needs padding. Zero factors occupy the same lanes as
other inputs. `Preimage.preimageSample_count` proves the count including
one coin invocation per tape byte.

The [host implementation](cuda/gpu_tiles.py) streams up to 128 independent
calls per CUDA graph through the [shared driver](../../../../SigabaNeoStd/Lattices/GPU/cuda/gpu_driver.py).
Every kernel depends on the upload and has its own output and status views.
The download waits for every writer and the free follows the download.
The driver retains one graph and releases it before resizing pinned memory.

## Reproduction

Run these commands from the repository root after the
[standard library checks](../../../../docs/GPU.md#reproduction). The
[application check](cuda/check_explut_gpu.py) checks that the two catalogs
are disjoint and together cover all 32 shared IR IDs. With `--mxx` it
compares the combined set to the pinned `LatticeIR.Op` and the tiles to
the pinned ExpLUT sources.

```sh
python3 -B python/check_layout.py --project AdvancedCryptography
(cd AdvancedCryptography && lake build PE.ExpLUT.GPU)
pe=AdvancedCryptography/PE/ExpLUT/GPU/cuda
python3 -B "$pe/check_explut_gpu.py" --lean
```

The optional [CUDA checks](../../../../docs/GPU.md#cuda-and-source-audit)
use the same tools as the standard library and a separate export directory.

```sh
python3 -B "$pe/check_explut_gpu.py" --mxx /path/to/mxx --rebuild --lean
python3 -B "$pe/check_explut_gpu.py" --export /tmp/sigaba-explut-ptx
python3 -B "$pe/test_explut_gpu.py" --repeat 3
# For synchronization fixes affecting sampler batches
python3 -B "$pe/test_explut_gpu.py" --only samplers --repeat 300
```
