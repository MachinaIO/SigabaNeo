import PE.ExpLUT.Practical.CircuitFast.Complete
import PE.ExpLUT.Practical.Correctness.Family

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
open CoinLoader.Gates CDT.Moving
namespace Growth
open Bounds
local notation "cn" => PolyCost.const
variable {K N D U : ℕ → ℕ} {e : ℕ}

/-- A bounded public parameter selects from finitely many polynomial bounds. -/
theorem boundedCases (h : PolyCost N 0) (g : ℕ → ℕ → ℕ)
    (all : ∀ j, PolyCost (g j) e) : PolyCost (fun i => g (N i) i) e := by
  obtain ⟨b,hb⟩ := h
  choose C hc using all
  use (Finset.range (b+1)).sup C
  intro i
  refine (hc (N i) i).trans (Nat.mul_le_mul_right _ ?_)
  apply Finset.le_sup (f:=C)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using hb i))

theorem twiddle (n : PolyCost N 0) (t : PolyCost D 0) :
    PolyCost (fun i => twBits (N i) (D i)) 0 :=
  boundedCases n (fun j i => twBits j (D i)) fun j =>
    boundedCases t (fun l _ => twBits j l) fun _ => cn _

theorem levels (k : PolyCost K e) (r : PolyCost N e) (u : PolyCost U (3*e)) (m : ℕ) :
    PolyCost (fun i => depthGates (U i) (K i) (N i) m) (3*e) ∧
    PolyCost (fun i => depthBits (K i) (N i) m) e := by
  induction m with
  | zero => exact ⟨u,k⟩
  | succ m ih =>
    obtain ⟨c,b⟩ := ih
    have v := ((b.add r).add (cn 1)).weaken (b:=e) (by simp)
    exact ⟨((c.add ((c.add (cn 0)).add (times b r))).add (plus b v)).weaken (by simp;omega),
      ((b.max v).add (cn 1)).weaken (by simp)⟩

theorem fft (n : PolyCost N 0) (t : PolyCost D 0) (k : PolyCost K e) (u : PolyCost U (3*e)) :
    PolyCost (fun i => runCost (U i) (K i) (N i) (D i)) (3*e) ∧
    PolyCost (fun i => runBits (K i) (N i) (D i)) e := by
  have w := (twiddle n t).weaken (Nat.zero_le e)
  exact ⟨boundedCases (t.add (cn 1)) (fun j i => depthGates (U i) (K i) (twBits (N i) (D i)) j)
      (fun j => (levels k w u j).1),
    boundedCases (t.add (cn 1)) (fun j i => depthBits (K i) (twBits (N i) (D i)) j)
      (fun j => (levels k w u j).2)⟩

variable {A : ℕ → Params} (H : ∀ i, FinitePE.Fits (A i)) (w : PolyCost D 0) (k : PolyCost K d)
include H
theorem schedule (len : ∀ i, (A i).n = 2^(D i+1)) : PolyCost D 0 := by
  apply (dimensions H).n.mono
  intro i
  rw [len i]
  exact (Nat.le_succ _).trans Nat.lt_two_pow_self.le

include w k
theorem forward :
    PolyCost (fun i => fwCost (A i) (K i) (D i)) (3*d) ∧
    PolyCost (fun i => fwBits (A i) (K i) (D i)) d := by
  have n := (dimensions H).n
  have r := (twiddle n w).weaken (Nat.zero_le d)
  have a := ((cn 64).add (k.add (cn 1))).weaken (b := d) (by simp)
  exact fft n w (((a.add r).add (cn 1)).weaken (by simp))
    ((((centered k).add (cn 0)).add (times a r)).weaken (by simp;omega))

end Growth

end
end ExpLUTSaved.KeyNet.Fast
