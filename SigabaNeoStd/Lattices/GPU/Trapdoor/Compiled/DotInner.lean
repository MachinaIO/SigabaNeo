import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Dot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Refine
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Columns
import SigabaNeoStd.Lattices.GPU.Trapdoor.Accumulation

/-!
# The partial-sum array of dot_kernel and the 352-bit circuit inner product
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 495000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

noncomputable section

open Recovery
variable {w : ℕ} {v : Gates.DigitVector w} {a : ℕ → Gates.DigitVector w}
    {draw work : Buffer} {heap : List Alloc} {f : Data} {C : Context} {r : C.Input}

private theorem sameWord {i x y : ℕ} {m : Mem}
    (h : work.initialized m 4 i x) (g : work.initialized m 4 i y) : x = y := by
  have eq (j : ℕ) (hj : j < 4) : bits x (8*j) 8 = bits y (8*j) 8 :=
    Val.num.inj ((h.2 j hj).symm.trans (g.2 j hj))
  have a := eq 0 (by decide)
  have b := eq 1 (by decide)
  have c := eq 2 (by decide)
  have d := eq 3 (by decide)
  have l := h.1
  have u := g.1
  unfold bits at *
  omega

theorem product_bound (hv : ∀ i, |v i| ≤ 2^74) (ha : Planes.Fits a) (j : ℕ)
    (i) : |v i * a j i| ≤ 2^100 := by
  rw [abs_mul]
  exact (mul_le_mul (hv i) (ha.plane j i) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem column (hw : w = 31) (h : Input draw work heap f)
    (hv : ∀ i, |v i| ≤ 2^74) (hf : ∀ i : Fin (w*1024), f.image i.val = v (Gates.cellOrder w i))
    {bits} (ha : Digits.Represents work (machine draw work heap).init a bits)
    {z : State Id} (go : Output (machine draw work heap) (writes work) (memory work f) z)
    {j : ℕ} (hj : j < 11) : Column work z.mem j (fun i => v i * a j i) := by
  intro k hk
  let c : Group := ⟨124*j+k,by change _ < 1364;omega⟩
  have out := reports (P := machine draw work heap) (n := 124*11*1)
    (W := fun _ => blank) (N := memory work f) (v := f.terms) (p := work) (fun _ => rfl) go c
  have hg : chunks f.terms c.val = tile (fun i => v i * a j i) k := by
    apply tile_matches hw (product_bound hv ha.fits j) _ hk
    intro t i eq ht
    have hi : i.val < 31744 := by omega
    have val := sameWord (h.digit i.val hi j hj) (ha.arrays i j hj).1
    have hr := congrArg Int.toNat (Planes.residues_eq ha.fits j (by decide : 2^24 < q)
      (by decide) (Gates.cellOrder w i))
    simp only [Planes.residues,Int.toNat_natCast] at hr
    have e₁ : c.val%124*256+t = i.val := by unfold c;dsimp;omega
    have e₂ : c.val/124 = j := by unfold c;dsimp;omega
    simp only [Data.terms,e₁,e₂,val,hf i]
    rw [show 2013265921 = q from rfl,hr,centered_eq ((ha.fits.plane j _).trans (by decide)),mul_comm]
  rw [hg] at out
  exact out

theorem inner (hw : w = 31) (h : Input draw work heap f)
    (hv : ∀ i, |v i| ≤ 2^74) (hf : ∀ i : Fin (w*1024), f.image i.val = v (Gates.cellOrder w i))
    {b : Gates.VectorReg C 80 w} {y : Gates.VectorReg C 264 w}
    (hb : b.bits r = Gates.vectorBits 80 v)
    (ha : Digits.Represents work (machine draw work heap).init a (y.bits r)) :
    ∃ d, decodeEntry dotArt = some d ∧ ∃ z, Result ((launch draw work heap).prog d) z ∧
      ∃ parts : ℕ → ℕ → ℤ, (∀ j < 11, ∀ k < 124,
        available work z.mem (349184+(124*j+k)) (parts j k)) ∧
      (∀ j k, 124 ≤ k → parts j k = 0) ∧ (∀ j k, |parts j k| ≤ 2^108) ∧
      (Gates.inner b y).bits r =
        BitVec.ofInt 352 (∑ j ∈ Finset.range 11, Reduction.block (parts j)*2^(24*j)) := by
  obtain ⟨z,go⟩ := execute h
  let parts (j : ℕ) := tile (fun i => v i * a j i)
  refine ⟨_,dot_ptx_decoded,z,go.finished,parts,fun _ hj => column hw h hv hf ha go hj,
    fun _ _ => tile_zero hw _,?_,?_⟩
  · exact fun j k => Reduction.partial_bound (fun i => product_bound hv ha.fits j (Gates.cellOrder w i)) k
  rw [Gates.inner_eq hb ha.reg hv ha.fits.value,← Accumulator.dot_sum ha.fits
    (by simp [flatRows,hw]) hv]
  apply congrArg (BitVec.ofInt 352)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Accumulator.dot_eq ha.fits (by simp [flatRows,hw]) hv]
  unfold parts
  rw [tile_sum hw (product_bound hv ha.fits j)]
  rfl
end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
