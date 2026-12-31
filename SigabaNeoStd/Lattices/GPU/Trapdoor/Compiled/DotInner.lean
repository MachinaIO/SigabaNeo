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

open Recovery WorkLayout
variable {base w : ℕ} {v : Gates.DigitVector w} {a : ℕ → Gates.DigitVector w}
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

theorem column (h : Input base w draw work heap f)
    (hv : ∀ i, |v i| ≤ 2^74) (hf : ∀ i : Fin (w*1024), f.image i.val = v (Gates.cellOrder w i))
    {bits} (ha : Digits.Represents base work (machine base w draw work heap).init a bits)
    {z : State (Id w)} (go : Output (machine base w draw work heap) (writes base w work) (memory base w work f) z)
    {j : ℕ} (hj : j < 11) : Column base work z.mem j (fun i => v i * a j i) := by
  intro k hk
  let c : Group w := ⟨(4*w)*j+k,by
    have := Nat.mul_le_mul_left (4*w) (show j ≤ 10 by omega)
    omega⟩
  have out := reports (start := pitch base w) (P := machine base w draw work heap) (n := (4*w)*11*1)
    (W := fun _ => blank) (N := memory base w work f) (v := (f.terms w)) (p := work) (fun _ => rfl) go c
  have hg : chunks (f.terms w) c.val = tile (fun i => v i * a j i) k := by
    apply tile_matches (product_bound hv ha.fits j) _ hk
    intro t i eq ht
    have hi := i.isLt
    have val := sameWord (h.digit i.val hi j hj) (ha.arrays i j hj).1
    have hr := congrArg Int.toNat (Planes.residues_eq ha.fits j (by decide : 2^24 < q)
      (by decide) (Gates.cellOrder w i))
    simp only [Planes.residues,Int.toNat_natCast] at hr
    have e₁ : c.val%(4*w)*256+t = i.val := by
      change ((4*w*j+k)%(4*w))*256+t = _
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hk,eq]
    have e₂ : c.val/(4*w) = j := by
      change (4*w*j+k)/(4*w) = j
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
    simp only [Data.terms,e₁,e₂,val,hf i]
    rw [show 2013265921 = q from rfl,hr,centered_eq ((ha.fits.plane j _).trans (by decide)),mul_comm]
  rw [hg] at out
  exact out

theorem inner (h : Input base w draw work heap f)
    (hv : ∀ i, |v i| ≤ 2^74) (hf : ∀ i : Fin (w*1024), f.image i.val = v (Gates.cellOrder w i))
    {b : Gates.VectorReg C 80 w} {y : Gates.VectorReg C 264 w}
    (hb : b.bits r = Gates.vectorBits 80 v)
    (ha : Digits.Represents base work (machine base w draw work heap).init a (y.bits r)) :
    ∃ z, Result (machine base w draw work heap) z ∧
      ∃ parts : ℕ → ℕ → ℤ, (∀ j < 11, ∀ k < (4*w),
        available work z.mem (pitch base w+((4*w)*j+k)) (parts j k)) ∧
      (∀ j k, (4*w) ≤ k → parts j k = 0) ∧ (∀ j k, |parts j k| ≤ 2^108) ∧
      (Gates.inner b y).bits r =
        BitVec.ofInt 352 (∑ j ∈ Finset.range 11, Reduction.block (parts j)*2^(24*j)) := by
  obtain ⟨z,go⟩ := execute h
  let parts (j : ℕ) := tile (fun i => v i * a j i)
  refine ⟨z,go.finished,parts,fun _ hj => column h hv hf ha go hj,
    fun _ _ => tile_zero _,?_,?_⟩
  · exact fun j k => Reduction.partial_bound (fun i => product_bound hv ha.fits j (Gates.cellOrder w i)) k
  rw [Gates.inner_eq hb ha.reg hv ha.fits.value,← Accumulator.dot_sum ha.fits
    (by simp only [flatRows, Fintype.card_prod, Fintype.card_fin]; have := h.width; omega) hv]
  apply congrArg (BitVec.ofInt 352)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Accumulator.dot_eq ha.fits (by simp only [flatRows, Fintype.card_prod, Fintype.card_fin]; have := h.width; omega) hv]
  unfold parts
  rw [tile_sum h.width (product_bound hv ha.fits j)]
  rfl
end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
