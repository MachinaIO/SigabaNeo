import PE.ExpLUT.GPU.Circuit.Mersenne
import SigabaNeoStd.Encode.Positions
import SigabaNeoStd.Lattices.Automorphism.Coeffs

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open Fixed Cslib Encode
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! Coefficient-wise interpretation of the polynomial ports. Matrix
products in the subcircuit use ordinary negacyclic convolution. They do not
replay the GPU's CRT or tiling algorithm. -/

namespace RingSpec
variable (d : RingSpec) {C : Context} {ι : Type}

abbrev PolyNet (C : Context) := Fin d.degree → d.Wire C
def Encodes (r : C.Input) (u : d.PolyNet C) (x : d.Poly) :=
  ∀ j, ((u j).bits r).toNat = (x.coeffs j).val

def zero : d.Wire C := .constant d.k 0

theorem zero_eval (r : C.Input) : ((d.zero).bits r).toNat = (0 : d.Scalar).val := by
  simp [zero]

def zeroPoly : d.PolyNet C := fun _ => d.zero

theorem zeroPoly_eval (r : C.Input) : d.Encodes r d.zeroPoly 0 := fun _ => d.zero_eval r

def constPoly (m : ℕ) : d.PolyNet C :=
  fun j => if j.val = 0 then d.lit (m%d.q) else d.zero

theorem constPoly_eval (m : ℕ) (r : C.Input) : d.Encodes r (d.constPoly m) (m : d.Poly) := by
  intro i
  rw [constPoly,Negacyclic.coeffs_natCast]
  split
  · rw [d.lit_eval _ (Nat.mod_lt _ (NeZero.pos _)),scalar,ZMod.val_natCast,
      ZMod.val_natCast,Nat.mod_mod]
  · exact d.zero_eval r

def plusPoly (u v : d.PolyNet C) : d.PolyNet C := fun i => d.plus (u i) (v i)
def subPoly (u v : d.PolyNet C) : d.PolyNet C := fun i => d.difference (u i) (v i)

variable {d} {r : C.Input} {u v : d.PolyNet C} {x y : d.Poly}

theorem Encodes.plus (ha : d.Encodes r u x) (hb : d.Encodes r v y) :
    d.Encodes r (d.plusPoly u v) (x+y) := fun i => d.plus_eval _ _ _ (ha i) (hb i)

theorem Encodes.sub (ha : d.Encodes r u x) (hb : d.Encodes r v y) :
    d.Encodes r (d.subPoly u v) (x-y) := fun i => d.difference_eval _ _ _ (ha i) (hb i)

variable (d)

def sumList (f : ι → d.Wire C) : List ι → d.Wire C
  | [] => d.zero
  | i :: is => d.plus (f i) (sumList f is)

theorem sumList_eval (u : ι → d.Wire C) (x : ι → d.Scalar)
    (h : ∀ i, ((u i).bits r).toNat = (x i).val) (l : List ι) :
    ((d.sumList u l).bits r).toNat = (l.map x).sum.val := by
  induction l with
  | nil => exact d.zero_eval r
  | cons i is ih =>
    rw [sumList,List.map_cons,List.sum_cons]
    exact d.plus_eval _ _ _ (h i) ih

def sumNet [Enum ι] (f : ι → d.Wire C) := d.sumList f Enum.list

theorem sumNet_eval [Fintype ι] [DecidableEq ι] [Enum ι] (u : ι → d.Wire C) (x : ι → d.Scalar)
    (h : ∀ i, ((u i).bits r).toNat = (x i).val) :
    ((d.sumNet u).bits r).toNat = (∑ i, x i).val := by
  rw [sumNet,d.sumList_eval u x h,← List.sum_toFinset _ Enum.nodup,Enum.all_elements]

def rotation (u : d.PolyNet C) (i j : Fin d.degree) : d.Wire C :=
  if h : j.val ≤ i.val then u ⟨i.val-j.val,by omega⟩
  else d.minus (u ⟨d.degree+i.val-j.val,by omega⟩)

theorem rotation_eval (h : d.Encodes r u x) (i j : Fin d.degree) :
    ((d.rotation u i j).bits r).toNat = (rotMatrix x.coeffs i j).val := by
  simp only [rotation, rotMatrix, Matrix.of_apply]
  split
  · exact h _
  · exact d.minus_eval _ _ (h _)

def productNet (u v : d.PolyNet C) : d.PolyNet C :=
  fun i => d.sumNet fun j => d.times (d.rotation u i j) (v j)

theorem productNet_eval (ha : d.Encodes r u x) (hb : d.Encodes r v y) :
    d.Encodes r (d.productNet u v) (x*y) := by
  intro i
  rw [productNet,Negacyclic.coeffs_mul]
  exact d.sumNet_eval _ (fun j => rotMatrix x.coeffs i j * y.coeffs j)
    (fun j => d.times_eval _ _ _ (d.rotation_eval ha i j) (hb j))

def dot [Enum ι] (u v : ι → d.PolyNet C) : d.PolyNet C :=
  fun i => d.sumNet fun j => d.productNet (u j) (v j) i

theorem dot_eval [Enum ι] [Fintype ι] [DecidableEq ι]
    {u v : ι → d.PolyNet C} {x y : ι → d.Poly}
    (hu : ∀ i, d.Encodes r (u i) (x i)) (hv : ∀ i, d.Encodes r (v i) (y i)) :
    d.Encodes r (d.dot u v) (∑ i, x i * y i) := by
  intro i
  rw [dot,Negacyclic.coeffs_sum,Finset.sum_apply]
  exact d.sumNet_eval _ _ (fun j => d.productNet_eval (hu j) (hv j) i)

def signed (k : ℕ) (u : d.PolyNet C) : d.PolyNet C :=
  fun i => d.sumNet fun j : Fin d.degree =>
    d.difference (if (k*j.val)%(2*d.degree) = i.val then u j else d.zero)
      (if (k*j.val)%(2*d.degree) = i.val+d.degree then u j else d.zero)

theorem signed_eval (k : ℕ) (h : d.Encodes r u x) :
    d.Encodes r (d.signed k u) (aut d.degree k x) := by
  intro i
  simp only [signed,aut,autCoeffs,Negacyclic.coeffs_ofCoeffs]
  apply d.sumNet_eval
  intro j
  apply d.difference_eval
  · split <;> first | exact h j | exact d.zero_eval r
  · split <;> first | exact h j | exact d.zero_eval r

def bitPoly (u : d.PolyNet C) (i : ℕ) : d.PolyNet C :=
  fun j => ((u j).slice i 1).slice 0 d.k

theorem bitPoly_eval (h : d.Encodes r u x) (i : ℕ) :
    d.Encodes r (d.bitPoly u i) (binaryDigit x i) := by
  intro j
  have ht := d.lower
  have hp := d.power
  rw [bitPoly,Word.bits_slice,Word.bits_slice,BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,h,
    coeffs_binaryDigit,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one ((x.coeffs j).val / 2^i) with hv | hv
  · simp [hv]
  · simp [hv,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1 < d.q by omega),
      Nat.mod_eq_of_lt (show 1 < 2^d.k by omega)]

end RingSpec

end AdvancedCryptography.ExpLUT.GPU
