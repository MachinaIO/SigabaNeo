import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Registers
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Combined

/-!
# Computing the signed image of a white proposal

Small proposals use the two primes directly. A larger proposal is
split at the profile's shift. The signed upper part and the unsigned
lower part pass through the same dot products.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

variable {v : Generated.Coordinates w}

def lowBlock (b : ℕ) (y : Rows C (136+w)) : Rows C (136+w) :=
  buildRows finSumFinEquiv fun i j ↦
    ((atRow finSumFinEquiv y i j).slice 0 (Decision.shift b)).slice 0 64

def highBlock (b : ℕ) (y : Rows C (136+w)) : Rows C (136+w) :=
  buildRows finSumFinEquiv fun i j ↦
    (signExtend (atRow finSumFinEquiv y i j) 128).slice (Decision.shift b) 64

theorem lowBlock_eq (b : ℕ) {y : Rows C (136+w)} (hy : y.bits r = rowBits finSumFinEquiv v) :
    (lowBlock b y).bits r = rowBits finSumFinEquiv (Lifting.lowV b v) := by
  apply buildRows_eq
  intro i j
  have hs := Decision.shift_le b
  rw [widen_eq, Word.bits_slice, atRow_eq _ hy, slice_signed _ (by omega),
    BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),
    Lifting.lowV, Lifting.low_cast]
  simp

theorem highBlock_eq (b : ℕ) {y : Rows C (136+w)} (hy : y.bits r = rowBits finSumFinEquiv v)
    (hv : ∀ i, |v i| < 2^63) :
    (highBlock b y).bits r = rowBits finSumFinEquiv (Lifting.highV b v) := by
  apply buildRows_eq
  intro i j
  have hs := Decision.shift_le b
  rw [Word.bits_slice, signExtend64 (atRow_eq _ hy i j) (hv _), slice_signed _ (by omega)]
  rfl

def widenImage (y : Rows C w) : VectorReg C 80 w :=
  y.share (.constant 0 0) fun z _ ↦
    cells 80 w fun i j ↦ signExtend (atRow (.refl _) z i j) 80

def mergeImage (b : ℕ) (lo hi : Rows C w) : VectorReg C 80 w :=
  lo.share hi fun x y ↦ cells 80 w fun i j ↦
    (signExtend (atRow (.refl _) x i j) 80).add
      ((signExtend (atRow (.refl _) y i j) 80).shiftLeft (Decision.shift b))

def proposalImage (b : ℕ) (key aux : Tiles C (w*136)) (y : Rows C (136+w)) :
    VectorReg C 80 w :=
  if Lifting.components b = 1 then widenImage (imageCore key aux y)
  else mergeImage b (imageCore key aux (lowBlock b y)) (imageCore key aux (highBlock b y))

theorem proposalImage_eq (h : Generated b pub t)
    {key aux : Tiles C (w*136)} {y : Rows C (136+w)} (hk : key.bits r = secretBits t)
    (hd : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hy : y.bits r = rowBits finSumFinEquiv v) (hp : ∀ i, |(v i : ℝ)| ≤ 8*S b) :
    (proposalImage b key aux y).bits r = vectorBits 80 ((flatFin (rowX t))ᵀ *ᵥ v) := by
  have hc := Lifting.column_generated h
  have hv := Lifting.proposal_bound hp
  have hf : ∀ i, |v i| < 2^63 := fun i ↦ ((hv i).trans (Lifting.proposal_fits b)).trans_lt
    (by decide)
  unfold proposalImage
  split
  · rename_i small
    have hm := Lifting.kept_image hc hv small
    have he := imageCore_eq hk hd hy hf (fun i ↦ (hm i).trans (by decide))
    unfold widenImage
    apply Word.share_eq
    intro D s z _ hz _
    apply cells_eq
    exact fun i j ↦ signExtend64 (atRow_eq _ (hz.trans he) i j) ((hm _).trans_lt (by decide)) _
  · have ha := Lifting.low_image (p := v) (b := b) hc
    have hd' := Lifting.high_image hc hv
    have hl := imageCore_eq hk hd (lowBlock_eq b hy) (by
      intro i
      have := Lifting.low_lt b (v i)
      rw [Lifting.lowV, abs_of_nonneg (Int.natCast_nonneg _)]
      omega) (fun i ↦ (ha i).trans (by decide))
    have hh := imageCore_eq hk hd (highBlock_eq b hy hf)
      (fun i ↦ (Lifting.high_range (hv i)).trans_lt (by decide))
      (fun i ↦ (hd' i).trans (by decide))
    unfold mergeImage
    apply Word.share_eq
    intro D s x z hx hz
    apply cells_eq
    intro i j
    rw [Word.bits_add, signExtend64 (atRow_eq _ (hx.trans hl) i j) ((ha _).trans_lt (by decide)),
      shift_signed (signExtend64 (atRow_eq _ (hz.trans hh) i j)
        ((hd' _).trans_lt (by decide)) _), ← BitVec.ofInt_add, Lifting.split_image]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
