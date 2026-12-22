import PE.ExpLUT.Practical.CircuitUniformScanSize
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}

namespace Size
variable {a b c d e : ℕ} {m n r u v : ℕ → ℕ}
local notation "cn" => PolyCost.const

open FinitePE
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.KeyNet.Bounds
open Moving
variable {P : ℕ → Params} (H : ∀ i, FinitePE.Fits (P i))
  {K D : ℕ → ℕ} (k : PolyCost K d) (w : PolyCost D d)

theorem batch_fee (k : PolyCost K d) :
    PolyCost (fun i => batchK (K i) 128) (2*d) := by
  have h : PolyCost (fun i => sampleK 0 (K i)) (2*d) :=
    (sample k ((cn 0).weaken (Nat.zero_le d))).1
  exact h.mono fun i => by unfold sampleK; omega

theorem sum_fee (k : PolyCost K d) :
    PolyCost (fun i => totalK (K i)) (2*d) :=
  (batch_fee k).mono fun i => by unfold batchK tryK tableK; omega

theorem gaussian {B : ℕ → Noise.Config} (x : PolyCost (fun i => CDT.shift (Noise.params (B i))) d)
    (k : PolyCost K d) : PolyCost (fun i => Variable.polyFee (B i) (K i)) (2*d) := by
  have l := (x.add (cn 10)).add (cn 3)
  have c := ((l.mul (cn 4)).add (l.mul (cn 3)))
  have f := ((((sum_fee x).add (cn (72*4))).add (batch_fee x)).add c).add (l.mul (cn 3))
  exact ((((f.add (l.mul (cn 4))).add (l.mul (polyStep k))).add
    ((polyMul k).add (polyAdd k))).add (k.mul (cn 3))).weaken (by simp; omega)

def added (b k : ℕ) := (b+9)*Calibrated.branchFee k
theorem extra (w : PolyCost D d) (k : PolyCost K d) :
    PolyCost (fun i => added (D i) (K i)) (3*d) := by
  have l := (k.add (cn 10)).add (cn 3)
  have f := ((cn (129*3)).add (batch_fee k)).add (l.mul (cn 3))
  exact ((w.add (cn 9)).mul f).weaken (by simp; omega)

open Calibrated (columnFee perturbFee condCost condUnit transcriptCost digitCostAll sampleCost)
open PreimageSampling (Coordinate)
theorem column_le (p : Params) (b k : ℕ) :
    columnFee p b k ≤ columnCost p k +
      (Fintype.card (Coordinate p)+p.n*p.tau)*added b k := by
  have a (n : ℕ) : sampleCost b n k ≤ sampleK n k + added b k := by
    unfold sampleCost sampleK added
    omega
  have c : condUnit p b k ≤ roundUnit p k + added b k := by
    unfold condUnit roundUnit
    have := a (centerWidth p k)
    omega
  have f : condCost p b k ≤ KeyNet.roundCost p k + Fintype.card (Coordinate p)*added b k := by
    unfold condCost KeyNet.roundCost rows
    have := Nat.mul_le_mul_left (Fintype.card (Coordinate p)) c
    rw [Nat.mul_add] at this
    omega
  have u (n : ℕ) : digitCostAll p b k n + 1 ≤ oneCost p k n + 1 + added b k := by
    unfold digitCostAll oneCost
    have := a (stepWidth p k n)
    omega
  have g : transcriptCost p b k ≤ stepsCost p k + p.n*p.tau*added b k := by
    unfold transcriptCost stepsCost
    have := Nat.mul_le_mul_left (p.n*p.tau) (u (transcriptWidth p k))
    rw [Nat.mul_add _ (_+1)] at this
    exact this
  unfold columnFee columnCost perturbFee perturbCost
  rw [Nat.add_mul]
  omega

include H k w in
theorem columns :
    PolyCost (fun i => columnFee (P i) (D i) (K i)) (3*d) := by
  have a : PolyCost (fun i => columnCost (P i) (K i)) (3*d) := column H k
  have b := bounded H (fun p _ => Fintype.card (Coordinate p)+p.n*p.tau)
  exact ((a.add (b.mul (extra w k))).weaken (by simp)).mono fun i => column_le _ _ _

end Size
end ExpLUTSaved.Uniform.Portable
