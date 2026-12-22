import PE.ExpLUT.Practical.Reliability.CalendarReads
import PE.ExpLUT.Practical.Reliability.CalendarLaneOrder

/-! Connect one-word, three-word and paired three-word read indices directly to the uniform, Gaussian and adaptive GPV probes. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call
set_option maxRecDepth 2600
namespace Region

/-- The only three job shapes submitted through spectral::indexed. -/
def unit (base jobs : ℕ) : Region := ⟨base,1,1,jobs⟩
def triple (base jobs : ℕ) : Region := ⟨base,3,1,jobs⟩
def pair (base jobs : ℕ) : Region := ⟨base,3,2,jobs⟩

variable {r : ℕ} (base jobs i t : ℕ) (l : List Packet)
theorem one_value :
    (unit base jobs).value l i 0 t 0 = Uniform.atWord l (base+i*128) t := by
  simp only [value,unit,address,stride,Nat.mul_one,Nat.add_zero,Lookup.fetch,Uniform.atWord]

open IntegerTable

def run (a : Region) (l : List Packet) (A : Parameters) (i w t : ℕ) :=
  Lookup.attempt A (a.value l i w t 0) (a.value l i w t 1) (a.value l i w t 2)

theorem three_value (A : Parameters) :
    (triple base jobs).run l A i 0 t = Lookup.probe A l (base+i*384+3*t) := by
  have h : (triple base jobs).address i 0 t = base+i*384+3*t := by
    dsimp [triple,address,stride];ring
  simp only [run,value,h,Nat.add_zero,Lookup.probe]

theorem six_value (A : Parameters) (j : Twin.Lane) (w : Fin 2) (t : ℕ) :
    (pair base Twin.lanes).run l A (Twin.rank j) w t =
      Lookup.probe A l (Twin.base base j + w.val*384 + 3*t) := by
  have h : (pair base Twin.lanes).address (Twin.rank j) w t =
      Twin.base base j + w.val*384 + 3*t := by
    dsimp only [pair,address,stride,Twin.base];ring
  simp only [run,value,h,Nat.add_zero,Lookup.probe]

theorem unit_fits (n : ℕ) :
    (unit base jobs).Fits n ↔ base+jobs*128 ≤ n := by
  simp [Fits,unit,stride]

theorem triple_fits (n : ℕ) :
    (triple base jobs).Fits n ↔ base+jobs*384 ≤ n := by
  simp [Fits,triple,stride]

theorem pair_fits (n : ℕ) :
    (pair base jobs).Fits n ↔ base+jobs*768 ≤ n := by
  simp [Fits,pair,stride,Nat.mul_assoc]

end Region
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
