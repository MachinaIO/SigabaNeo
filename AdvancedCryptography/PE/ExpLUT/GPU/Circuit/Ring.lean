import PE.ExpLUT.GPU.Circuit.RingSpec
import PE.ExpLUT.GPU.Circuit.Multiply
import SigabaNeoStd.Encode.Positions

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open Fixed Hardware Cslib Encode
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! Independent products occupy consecutive lanes in the 256-thread
mxx digit kernel. Only the last tile in a batch can have unused lanes.
The layout and number of invocations depend only on the public shape. -/

section Batch
variable {ι : Type} {n : ℕ} (slot : ι ≃ Fin n)

private def tilePlane (f : ι → UInt16) (b : ℕ) : Plane := fun l =>
  if h : 256*b + l < n then
    f (slot.symm ⟨_,h⟩)
  else 0

private theorem tilePlane_at (f : ι → UInt16) (i : ι) :
    tilePlane slot f ((slot i).val / 256)
      ((slot i).val % 256) = f i := by
  have h := (slot i).isLt
  simp [tilePlane,Nat.div_add_mod,h]

def packedProducts (f : ι → UInt16 × UInt16) : LaunchPlan (ι → ℕ) :=
  (LaunchPlan.batch fun b : Fin ((n+255)/256) =>
    multiply (tilePlane slot (fun i => (f i).1) b) (tilePlane slot (fun i => (f i).2) b)).map fun z i =>
      let t := slot i
      z ⟨t.val/256,by omega⟩ ⟨t.val%256,by omega⟩

theorem packedProducts_exact (f : ι → UInt16 × UInt16) (i : ι) :
    (packedProducts slot f).eval i = (f i).1.toNat * (f i).2.toNat := by
  rw [packedProducts,LaunchPlan.eval_map,LaunchPlan.eval]
  dsimp only
  rw [multiply_exact,tilePlane_at,tilePlane_at]

theorem packedProducts_count (f : ι → UInt16 × UInt16) (w : Artifact → ℕ) :
    (packedProducts slot f).count w = ((n+255)/256) * w explutDigitArt := by
  rw [packedProducts,LaunchPlan.count_map,LaunchPlan.count]
  simp [multiply_count]

end Batch

def digit (x i : ℕ) := UInt16.ofNat (x / 65536^i)

theorem expand (n x : ℕ) (hx : x < 65536^n) :
    (∑ i : Fin n, (digit x i).toNat * 65536^i.val) = x := by
  induction n generalizing x with
  | zero => simp at hx; simp [hx]
  | succ n ih =>
    have lt : x/65536 < 65536^n := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have hs (i : ℕ) : digit x (i+1) = digit (x/65536) i := by
      rw [digit,digit,pow_succ',Nat.div_div_eq_div_mul]
    rw [Fin.sum_univ_succ]
    simp only [hs, Fin.val_succ,pow_succ,← Nat.mul_assoc,← Finset.sum_mul,ih _ lt,
      Fin.val_zero,pow_zero,Nat.mul_one]
    rw [digit,pow_zero,Nat.div_one,UInt16.toNat_ofNat',Nat.mul_comm]
    exact Nat.mod_add_div _ _

namespace RingSpec
variable (d : RingSpec)

theorem expand_scalar (x : d.Scalar) :
    (∑ i : Fin d.width, ((digit x.val i).toNat : d.Scalar) * 65536^i.val) = x := by
  have h := congrArg (fun a : ℕ => (a : d.Scalar)) (expand _ _ (d.width_bound x))
  push_cast at h
  rwa [ZMod.natCast_zmod_val] at h

def collectScalar (z : Fin d.width → Fin d.width → ℕ) : d.Scalar :=
  ∑ i, ∑ j, (z i j : d.Scalar) * 65536^(i.val+j.val)

theorem collectScalar_exact (x y : d.Scalar) :
    d.collectScalar (fun i j => (digit x.val i).toNat * (digit y.val j).toNat) = x*y := by
  calc
    _ = (∑ i : Fin d.width, ((digit x.val i).toNat : d.Scalar) * 65536^i.val) *
        (∑ i : Fin d.width, ((digit y.val i).toNat : d.Scalar) * 65536^i.val) := by
      rw [collectScalar,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Nat.cast_mul,pow_add]
      ring
    _ = _ := by rw [d.expand_scalar,d.expand_scalar]

abbrev Lane := Fin d.degree × Fin d.degree × Fin d.width × Fin d.width

def factors (x y : d.Poly) : d.Lane → UInt16 × UInt16
  | (i,j,a,b) => (digit (rotMatrix x.coeffs i j).val a, digit (y.coeffs j).val b)

def collectPoly (z : d.Lane → ℕ) : d.Poly :=
  Negacyclic.ofCoeffs fun i => ∑ j, d.collectScalar fun a b => z (i,j,a,b)

theorem collectPoly_exact (x y : d.Poly) :
    d.collectPoly (fun t => (d.factors x y t).1.toNat * (d.factors x y t).2.toNat) = x*y := by
  apply Negacyclic.coeffs_injective
  funext i
  simp only [collectPoly,factors,collectScalar_exact,Negacyclic.coeffs_mul,
    negacyclicMul,Matrix.mulVec,dotProduct]

variable {ι κ : Type} [Enum ι] [Enum κ] [DecidableEq ι] [DecidableEq κ] [Fintype κ]

private def pairIndex {α β : Type} {m n : ℕ} (a : α ≃ Fin m) (b : β ≃ Fin n) :
    α × β ≃ Fin (m*n) :=
  (Equiv.prodCongr a b).trans finProdFinEquiv

/-- A batch of independent dot products. Combine the row and column indices
arithmetically so the layout never enumerates the Cartesian product of lanes. -/
def dots (A B : ι → κ → d.Poly) : LaunchPlan (ι → d.Poly) :=
  let coeff := Equiv.refl (Fin d.degree)
  let digits : Fin d.width × Fin d.width ≃ Fin (d.width*d.width) := finProdFinEquiv
  let slot := pairIndex (Enum.positions ι) (pairIndex (Enum.positions κ)
    (pairIndex coeff (pairIndex coeff digits)))
  (packedProducts slot fun t => d.factors (A t.1 t.2.1) (B t.1 t.2.1) t.2.2).map
    fun z i => ∑ j, d.collectPoly fun t => z (i,j,t)

theorem dots_exact (A B : ι → κ → d.Poly) :
    (d.dots A B).eval = fun i => ∑ j, A i j * B i j := by
  rw [dots,LaunchPlan.eval_map]
  simp only [packedProducts_exact,collectPoly_exact]

def calls (products : ℕ) := (products*d.degree*d.degree*d.width*d.width + 255)/256

theorem dots_count [Fintype ι] (A B : ι → κ → d.Poly) (w : Artifact → ℕ) :
    (d.dots A B).count w =
      d.calls (Fintype.card ι * Fintype.card κ) * w explutDigitArt := by
  rw [dots,LaunchPlan.count_map,packedProducts_count]
  simp [calls,Enum.length_eq_card,Nat.mul_assoc]

end RingSpec
end AdvancedCryptography.ExpLUT.GPU
