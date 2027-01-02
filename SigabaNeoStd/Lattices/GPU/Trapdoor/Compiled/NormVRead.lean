import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVStore

/-! # Unpacking the low and high words of one warp total -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Pass (Saved liveAt)


set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

variable {n : ℕ} {P : Machine (CTA n)} {c : Fin n} {t : CTA n} {M N : Mem}
  {x : ℕ → ℤ}

theorem readTotal (dev : Device P norm_v_kernel.body) (ht : blockOf c t)
    (snap : Snapshot c x M) (h : t.2.val < 8) :
    let r := Reduction.totals x t.2.val
    VectorAt (P.env t) (area c) M (.sp .shared) 8 (ofInt 32 ((loadAt t.2:ℤ)+0))
      [lo r,hi r] := by
  rw [disp_word (by unfold loadAt; omega)]
  refine ⟨_,?_,snap.read (dev.localTable ht) h⟩
  simp only [List.map_cons,List.map_nil,word_lo,word_hi]

theorem readBranch {i : ℕ} (h : i < 256) :
    taken (bit (Cmp.gt.on 32 false i 7)) = decide (7 < i) := by
  rw [taken_bit,greater h (by decide)]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
