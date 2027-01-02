import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormPost
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormMaximum

/-! # The leader publishes its row value and every other lane exits -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

open Maximum (halt)
variable {s : Shape} {key : ℕ} {heap : List Alloc} {M : Mem}

theorem finish (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel) (t : Lanes s)
    (arg : Args s key ((prog s key heap).env t) M)
    (v : ℕ → ℕ → ℤ) (u : Thread) (z : ℤ) (live : Live u (reduced key t.2 z))
    (lead : t.2.val = 0 → z = Reduction.block (v t.1)) :
    let P := prog s key heap
    Maximum.Local P t (targets s) Word.Param blank M (halt P t) M u (contribution s v t) := by
  dsimp only [contribution]
  split
  · rename_i e
    have post := (locateLimit h placed buf arg e z).before
      (report placed buf adm t M (saturate_lt z))
    have done := post.chain (checkStatus h placed buf adm arg (saturate_lt z))
    have same : ((saturate z,0) : ℕ × ℕ) ⊔ (0,flag s (saturate z)) =
        (rowValue v t.1,flag s (rowValue v t.1)) := by
      rw [lead e]
      exact Prod.ext (Nat.max_zero _) (Nat.zero_max _)
    rw [same] at done
    refine done.exit (C:=norm_kernel.body) (path:=.exit) live rfl ?_
    exact path%[rfl,rfl,rfl]
  · rename_i ne
    obtain ⟨_,seg,endAt⟩ := retire (P:=prog s key heap) (t:=t) (R:=Word.Param) (W:=blank)
      (M:=M) (N:=M) (C:=norm_kernel.body) (path:=.block 1 [] (.branch true .exit)) live rfl
      (path%[1,congrArg some ((follower t.2.isLt).trans (decide_eq_true ne)),rfl,rfl,rfl])
    exact .step seg (.done endAt)

theorem update (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel) (c : Fin (size s))
    (same : ∀ l, Word.Param l → M l = (prog s key heap).init l)
    (v : ℕ → ℕ → ℤ) :
    Update (prog s key heap) ports c (keep key) (v c) M (targets s)
      (contribution s v) Word.Param := by
  intro t ht u z hu lead
  rw [← show t.1 = c from ht] at lead
  have hk := buf.lt placed
  have live := wire.mpr hu
  rw [(wires hk t z).2] at live
  exact finish h placed buf adm t (arguments h hk t same) v u z live lead

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
