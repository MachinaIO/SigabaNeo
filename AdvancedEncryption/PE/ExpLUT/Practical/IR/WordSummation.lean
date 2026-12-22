import PE.ExpLUT.Practical.IR.WordReading

/-! Exact left-to-right complex summation with one range check per mathematical prefix. -/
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

open FixedPoint FastTransform


variable {n : ℕ}

def before (n j : ℕ) := Finset.univ.filter (fun i : Fin n => i.val < j)

theorem before_succ (j : Fin n) :
    before n (j.val+1) = insert j (before n j.val) := by
  ext i
  simp only [before,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
  omega

theorem read_scan {z : C} {b : ℂ} (init : Reads z b)
    (f : ℕ → _root_.ExpLUT.LDL.Program C) (g : Fin n → ℂ)
    (terms : ∀ i : Fin n, Reads (value (f i)) (g i))
    (safe : ∀ S : Finset (Fin n), ‖b + ∑ i ∈ S, g i‖ < 2^64)
    (k : ℕ) (hk : k ≤ n) :
    Reads (value (accumulateFrom z f k)) (b + ∑ i ∈ before n k, g i) := by
  induction k with
  | zero =>
    have e : before n 0 = ∅ := by simp [before]
    rwa [e,Finset.sum_empty,add_zero,accumulateFrom,value]
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    have e : b + ∑ i ∈ before n (k+1), g i = (b + ∑ i ∈ before n k, g i) + g j := by
      rw [before_succ j,Finset.sum_insert (by simp [before])]
      change b + (g j + _) = _
      ac_rfl
    rw [e,accumulateFrom,value_seq,value_seq]
    exact (ih (by omega)).sum (terms j) (e ▸ safe (before n (k+1)))

theorem read_all (f : ℕ → _root_.ExpLUT.LDL.Program C) (g : Fin n → ℂ)
    (terms : ∀ i : Fin n, Reads (value (f i)) (g i))
    (safe : ∀ S : Finset (Fin n), ‖∑ i ∈ S, g i‖ < 2^64) :
    Reads (value (_root_.ExpLUT.LDL.accumulate f n)) (∑ i, g i) := by
  have e : before n n = Finset.univ := by ext; simp [before]
  simpa only [from_eq,e,zero_add] using read_scan read_zero f g terms
    (fun S => by rw [zero_add];exact safe S) n le_rfl

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
