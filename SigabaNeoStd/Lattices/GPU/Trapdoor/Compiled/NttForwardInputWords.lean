import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardControl
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttViews

/-!
# Words of the four input cells of `ntt_forward_kernel`

Instructions 92..293 load the four coefficients `g`, `g + 256`, `g + 512` and
`g + 768` of a row, multiply each by its power of the negacyclic root and store
the products in the shared tile. The theorems below identify the expressions of
the symbolic evaluator `PtxSym.Block.eval` with the source values.

| instructions | expression |
| --- | --- |
| 92..98 | the four shared addresses |
| 127..129, 182..184, 236..238 | the next coefficient index and its 64-bit copy |
| 130..139 and its copies | the generic address of a matrix cell |
| 118..125 and its copies | `raw_ntt_mul` with the low product `power * value` |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward.Fill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

noncomputable section

variable {p g i : ℕ}

/-! ## Registers -/

/-- The registers that every cell reads and that the passes need afterwards. -/
def core (b : Ports) (p z y g : ℕ) : SymRegs :=
  [(8,1024),(14,u b.powers.addr),(16,u b.shoup.addr),(19,viewBase z),(20,u p),(25,0),
   (29,10),(31,1536),(34,u g),(64,256),(68,u y),(73,0),(75,u g),(88,1024),
   (89,u (1024+4*g)),(91,u (1024+4*(g+256))),(92,u (1024+4*(g+512))),
   (93,u (1024+4*(g+768)))]

/-- 182 and 236: one more step of `blockDim.x`. -/
theorem indexNext {a : UInt64} {n m : ℕ} (h : a = u n) (hn : n < 768) (hm : m = n+256) :
    low32 (a + 256) = u m := by
  subst h hm
  rw [show (256 : UInt64) = u 256 from rfl,add_u (by omega)]

/-- 128..139: the address of coefficient `i` in row `y` from its 32-bit index. -/
theorem cellNext (v : Buffer) (y : ℕ) {a : UInt64} (h : a = u i) (hi : i < 1024) :
    4096 * u y + u v.addr + 4096 * 0 + 4 * low32 (low32 (a + 0)) = cellAddr v y i := by
  subst h
  rw [UInt64.add_zero,low32_ofNat (by omega),low32_ofNat (by omega)]
  rfl

/-! ## The product -/

variable [Fact p.Prime]

/-- 118..125 and its copies. The low product is `power * value` as in the listing. -/
theorem product (tab : Table p) (x : ℕ → ZMod p) (hi : i < 1024) :
    timesRev (low32 (value x i)) (u (tab.entry true i))
        (u (shoupWord (shoup64 (tab.entry true i) p))) (u p) =
      value (firstValues tab true x) i := by
  have hp : p < 2^32 := tab.small.trans (by decide)
  rw [value,low32_ofNat ((x i).val_lt.trans hp),timesRev_table tab _ (tab.entry_lt true hi)]
  rfl

/-! ## Memory -/

theorem Store.cast {e : Env Reg Loc} {N : Mem} {sp : Win} {w a : ℕ} {v v' : UInt64}
    {W : WriteSet} (h : Store e N sp w a v'.toNat W) (eq : v = v') :
    Store e N sp w a v.toNat W := eq ▸ h


end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward.Fill
