import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormAccumulate

/-! # Iteration of the Gram scan to the block reduction entry -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {key j i : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ}

theorem iterate (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel)
    (arg : Args s key ((prog s key heap).env t) (prog s key heap).init)
    (v : Data s (prog s key heap).init f g)
    (hj : j ≤ visits s t.2) :
    let P := prog s key heap
    let M := Word.patch P.init (edits s f g t j)
    Through P t (localRead s t) (writes s t) P.init (P.env t).start M
      (next s key t.1 t.2 j (acc s f g t.1 t.2 j)) := by
  induction j with
  | zero =>
    have eq : edits s f g t 0 = [] := by simp [edits]
    dsimp only [acc]
    rw [eq]
    exact enter h arg
  | succ j ih =>
    have lt : j < visits s t.2 := hj
    have beginAt := ih lt.le
    dsimp only at beginAt
    rw [next,ite_eq_left lt] at beginAt
    let x := acc s f g t.1 t.2 j
    let es := edits s f g t j
    have a := offset h placed buf arg lt es x
    have b := dispatch h arg j es x
    obtain ⟨c,hc⟩ := fetch h placed buf adm v lt x
    have d := accumulate (t:=t) (key:=key) (heap:=heap)
      (M:=Word.patch (prog s key heap).init es) x j hc
    have e := publish (f:=f) (g:=g) h placed buf adm arg lt x
    have z := bump h lt arg (acc s f g t.1 t.2 (j+1)) (edits s f g t (j+1))
    exact ((((((beginAt.chain a).chain b).chain c).chain d).chain e).chain z)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
