import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVScale
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVTrees

/-! # From the launch through the optional vector update to the first warp tree -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

open Pass (liveAt)

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}

theorem prefixRun (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)
    (data : Data s (prog s src dst heap).init f g)
    (img : image s N (sample s f g)) (t : Lanes s) :
    let P := prog s src dst heap
    let a := low s f g t.1
    let b := high s f g t.1
    ∃ z, Lane P t (input s) P.init N (P.env t).start z (save s t) ∧
      Abs z sqStart.pc (liveAt sqStart (sq a t.2) (firstIn t.1 a b) t.2) := by
  let P := prog s src dst heap
  let a := low s f g t.1
  let b := high s f g t.1
  obtain ⟨hs,hd⟩ := ptrs h placed buf
  have arg := arguments h hs hd (heap:=heap) t (fun _ _ => rfl)
  have u := ((beginAt h arg).chain (division h src dst heap t)).chain (addresses h placed buf arg)
  have go := (u.chain (both h placed buf adm data t)).chain (select h data src dst heap t)
  have mul := squareFirst (M:=P.init) h src dst heap t a b
  by_cases small : index t.1 t.2 < s.cells
  · rw [ite_eq_left small] at go
    have out : signedPair N 3 (s.v+16*index t.1 t.2) (a t.2+b t.2*2^s.scale) := by
      simp only [a,b,low,high,ite_eq_left small]
      exact img _ small
    have write := issue (M:=P.init) placed buf adm small (a t.2) (b t.2) out
    obtain ⟨z,run,hz⟩ := (go.chain (prepare h placed buf arg small (a t.2) (b t.2))).send
      (write.thenPure mul) (.refl rfl)
    exact ⟨z,run,wire.mp hz⟩
  · rw [ite_eq_right small] at go
    obtain ⟨z,run,hz⟩ := go.send (mul.sends (N:=N)) (.refl rfl)
    rw [save,ite_eq_right small]
    exact ⟨z,run,wire.mp hz⟩

theorem firstTree (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)
    (dev : Device (prog s src dst heap) norm_v_kernel.body)
    (free : Private (input s) (save s))
    (data : Data s (prog s src dst heap).init f g)
    (img : image s N (sample s f g)) (c : Fin (count s)) :
    let P := prog s src dst heap
    let a := low s f g c
    let b := high s f g c
    Pass.Pending P c (initial P) (input s) (save s) N sqEnd.pc
      (Pass.totals sqEnd (sq a) (firstIn c a b)) := by
  let P := prog s src dst heap
  have start : Pass.Ready P c (initial P) (input s) (fun t z => z = (P.env t).start) :=
    fun w => ⟨_,(PtxSym.Block.Warp.Segment.refl P (warpOf c w) (initial P)).inputs
      (fun _ k => k.elim),fun _ _ => ⟨_,Lane.nil _,rfl⟩⟩
  refine start.reduce dev ⟨free.free,free.unique⟩ rfl rfl
    (sqTree c (low s f g c) (high s f g c)) ?_
  rintro t ht _ rfl
  rw [← show t.1 = c from ht]
  exact prefixRun h placed buf adm data img t

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
