import SigabaNeoStd.Lattices.GPU.Circuit.Tiles.RingSpec
import SigabaNeoStd.Lattices.GPU.Circuit.Tiles.Multiply

namespace SigabaNeo.Lattices.GPU.Tiles
open Fixed Hardware Cslib
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! The fixed-width digit schedule from mxx. Each row broadcasts a
single digit. The right operand is split into groups of 256 digits and
zero padded. The controller combines both output planes before shifting. -/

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

def leftPlane (x : d.Scalar) (i : Fin d.width) : Plane := fun _ => digit x.val i
def rightPlane (y : d.Scalar) (t : Fin d.tiles) : Plane := fun j => digit y.val (256*t.val+j)

theorem padding (y : d.Scalar) (t : Fin d.tiles) (j : Fin 256) (h : d.width ≤ 256*t.val+j.val) :
    d.rightPlane y t j = 0 := by
  have hl := (d.width_bound y).trans_le (Nat.pow_le_pow_right (by decide) h)
  rw [rightPlane,digit,Nat.div_eq_of_lt hl]
  rfl

abbrev Row := Fin d.width × Fin d.tiles
abbrev Results := d.Row → Fin 256 → ℕ

def collect (out : d.Results) : d.Scalar :=
  ∑ i : Fin d.width, ∑ j : Fin d.width,
    (out (i,⟨j.val/256,d.locate j⟩) ⟨j.val%256,by omega⟩ : d.Scalar) * 65536^(i.val+j.val)

def scalarProduct (x y : d.Scalar) : LaunchPlan d.Scalar :=
  (LaunchPlan.batch (fun it : d.Row => multiply (d.leftPlane x it.1) (d.rightPlane y it.2))).map
    d.collect

theorem expand_scalar (x : d.Scalar) :
    (∑ i : Fin d.width, ((digit x.val i).toNat : d.Scalar) * 65536^i.val) = x := by
  have h := congrArg (fun a : ℕ => (a : d.Scalar)) (expand _ _ (d.width_bound x))
  push_cast at h
  rwa [ZMod.natCast_zmod_val] at h

theorem scalarProduct_exact (x y : d.Scalar) : (d.scalarProduct x y).eval = x*y := by
  calc
    _ = (∑ i : Fin d.width, ((digit x.val i).toNat : d.Scalar) * 65536^i.val) *
        (∑ i : Fin d.width, ((digit y.val i).toNat : d.Scalar) * 65536^i.val) := by
      rw [scalarProduct,LaunchPlan.eval_map,LaunchPlan.eval,collect,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only
      rw [multiply_exact,leftPlane,rightPlane,Nat.div_add_mod,Nat.cast_mul,pow_add]
      ring
    _ = _ := by rw [d.expand_scalar,d.expand_scalar]

theorem scalarProduct_count (x y : d.Scalar) (w : Artifact → ℕ) :
    (d.scalarProduct x y).count w = d.width*d.tiles*w explutDigitArt := by
  rw [scalarProduct,LaunchPlan.count_map,LaunchPlan.count]
  simp [multiply_count,Row]

def ringProduct (x y : d.Poly) : LaunchPlan d.Poly :=
  (LaunchPlan.batch fun ij : Fin d.degree × Fin d.degree =>
    d.scalarProduct (rotMatrix x.coeffs ij.1 ij.2) (y.coeffs ij.2)).map fun terms =>
      Negacyclic.ofCoeffs fun i => ∑ j, terms (i,j)

theorem ringProduct_exact (x y : d.Poly) : (d.ringProduct x y).eval = x*y := by
  apply Negacyclic.coeffs_injective
  funext i
  rw [ringProduct,LaunchPlan.eval_map,LaunchPlan.eval]
  simp only [scalarProduct_exact,Negacyclic.coeffs_mul,
    negacyclicMul,Matrix.mulVec,dotProduct]

theorem ringProduct_count (x y : d.Poly) (w : Artifact → ℕ) :
    (d.ringProduct x y).count w = d.calls*w explutDigitArt := by
  rw [ringProduct,LaunchPlan.count_map,LaunchPlan.count]
  simp [scalarProduct_count,calls,mul_assoc]

def matVec {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → d.Poly) (v : κ → d.Poly) :
    LaunchPlan (ι → d.Poly) :=
  (LaunchPlan.batch fun ik : ι × κ => d.ringProduct (A ik.1 ik.2) (v ik.2)).map
    fun terms i => ∑ j, terms (i,j)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matVec_exact (A : ι → κ → d.Poly) (v : κ → d.Poly) :
    (d.matVec A v).eval = fun i => ∑ j, A i j * v j := by
  rw [matVec,LaunchPlan.eval_map,LaunchPlan.eval]
  simp only [ringProduct_exact]

theorem matVec_count (A : ι → κ → d.Poly) (v : κ → d.Poly) (w : Artifact → ℕ) :
    (d.matVec A v).count w =
      Fintype.card ι * Fintype.card κ * d.calls * w explutDigitArt := by
  rw [matVec,LaunchPlan.count_map,LaunchPlan.count]
  simp [ringProduct_count,mul_assoc]

end RingSpec

end SigabaNeo.Lattices.GPU.Tiles
