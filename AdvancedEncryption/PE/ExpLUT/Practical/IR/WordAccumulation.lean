import PE.ExpLUT.Practical.IR.WordOutput

/-! Physical coefficient decoding and the prefix invariant for dot products of arbitrary length. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open FastTransform

theorem sum_aligned {n : ℕ} (f : ℕ → _root_.ExpLUT.LDL.Program C) (g : Fin n → WordC)
    (h : ∀ i : Fin n, Aligned (value (f i)) (g i)) :
    Aligned (value (accumulate f n)) (sumC Finset.univ g) := by
  induction n with
  | zero =>
    rw [accumulate,value]
    simpa [sumC] using aligned_zero
  | succ n ih =>
    have start := ih (fun i => g i.castSucc) (fun i => h i.castSucc)
    have last := h (Fin.last n)
    rw [accumulate,value_seq,value_seq]
    simpa only [sumC,Fin.sum_univ_castSucc,Fin.val_last] using start.plus last

/-- Viewing the sticky word as an integer only when it did not overflow
allows an arbitrary table size and arbitrary integer coefficients. -/
def fromInt (a : ℤ) : Q := checked a false
def fromPair (a : WordC) : C := ⟨fromInt a.re,fromInt a.im⟩

theorem fromInt_scalar (a : ℤ) : Scalar (fromInt a) a :=
  fun h => (checked_value (a:=a) (s:=false) h).2.2

theorem fromPair_aligned (a : WordC) : Aligned (fromPair a) a :=
  ⟨fromInt_scalar _,fromInt_scalar _⟩

/-- Row-major address for the dense signed coefficient array. -/
def coeff (I : Input p) (x : ℕ) : ℤ :=
  let a := (x/p.n)/p.tau
  let k := (x/p.n)%p.tau
  let i := x%p.n
  if h : a < p.mBar ∧ k < p.tau ∧ i < p.n then
    (I.T ⟨a,h.1⟩ ⟨k,h.2.1⟩ ⟨i,h.2.2⟩).valMinAbs
  else 0

theorem flat_index {m : ℕ} (k : Fin m) (i : ℕ) :
    (i*m+k.val)/m = i ∧ (i*m+k.val)%m = k.val := by
  have e := k.isLt
  rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt e,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt e]
  exact ⟨rfl,rfl⟩

theorem coeff_exact (I : Input p) (a : Fin p.mBar) (k : Fin p.tau) (i : Fin p.n) :
    coeff I ((a.val*p.tau+k.val)*p.n+i.val) = (I.T a k i).valMinAbs := by
  simp only [coeff,(flat_index i _).1,(flat_index i _).2,(flat_index k _).1,(flat_index k _).2,
    dite_eq_left (And.intro a.isLt (And.intro k.isLt i.isLt))]

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
